#!/usr/bin/env python3
"""Build Leaf0 odd/even affine matrices and optimize cut weights under fixed-sign Gershgorin rows."""
from pathlib import Path
import re,json,math,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
DATA=ROOT/'samar_lean/Erdos36LowerBound/Certs/Leaf0Data.lean'
Q2=0x10000000000000000000
KB=0x10000000000
BASE_SLOT=0x100000000000000000000000

def norm(line):
    line=line.strip().rstrip(',')
    return re.sub(r'\((-?\d+)\s*:\s*Int\)',lambda m:m.group(1),line)

def parse_orbit(line):
    line=norm(line)
    if line.startswith('.hyp'):
        m=re.match(r'\.hyp\s+(true|false)\s+(-?\d+)\s+(-?\d+)\s+\[(.*?)\]\s+(\d+)$',line)
        if not m:raise ValueError(line)
        return {'kind':'hyp','self':m.group(1)=='true','sb':int(m.group(2)),'bw':int(m.group(3)),'terms':[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(-?\d+)\)',m.group(4))],'wq':int(m.group(5))}
    if line.startswith('.bnd'):
        m=re.match(r'\.bnd\s+(true|false)\s+(\d+)\s+(\d+)\s+(-?\d+)\s+(\d+)$',line)
        if not m:raise ValueError(line)
        return {'kind':'bnd','self':m.group(1)=='true','a':int(m.group(2)),'b':int(m.group(3)),'sgn':int(m.group(4)),'wq':int(m.group(5))}
    if line.startswith('.dbnd'):
        m=re.match(r'\.dbnd\s+(true|false)\s+(\d+)\s+(\d+)\s+(-?\d+)\s+(-?\d+)\s+(\d+)$',line)
        if not m:raise ValueError(line)
        return {'kind':'dbnd','self':m.group(1)=='true','typ':int(m.group(2)),'i':int(m.group(3)),'sa':int(m.group(4)),'sb':int(m.group(5)),'wq':int(m.group(6))}
    raise ValueError(line)

def parse_data():
    text=DATA.read_text(encoding='utf-8')
    sp={k:int(v) for k,v in re.findall(r'\b(n|hLoNum|hLoDen|hHiNum|hHiDen|alpNat|g0Nat|g2Nat|thetaNat)\s*:=\s*(\d+)',text)}
    sp['betInt']=int(re.search(r'betInt\s*:=\s*\(?\s*(-?\d+)',text).group(1));sp['s1Int']=int(re.search(r's1Int\s*:=\s*\(?\s*(-?\d+)',text).group(1))
    sp['cutCost6']=int(re.search(r'def cutCost6\s*:\s*Nat\s*:=\s*(\d+)',text).group(1))
    sp['xLags']=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(\d+)\)',re.search(r'xLags\s*:=\s*\[(.*?)\]',text,re.S).group(1))]
    for name,key,size in [('muC','mu',2*sp['n']+1),('lamC','lam',sp['n']//2+1),('nuC','nu',sp['n']//2+1),('tC','t',sp['n']//2)]:
        arr=[]
        for m in re.finditer(rf'def {name}_(\d+)\s*:\s*List (?:Int|Nat)\s*:=?\s*\[(.*?)\]',text,re.S):arr.extend(int(x) for x in re.findall(r'-?\d+',m.group(2)))
        assert len(arr)==size;(sp.__setitem__(key,arr))
    orbits={}
    for m in re.finditer(r'def (orb_\d+_\d+)\s*:\s*List CutOrbit\s*:=\s*\[(.*?)\n\]',text,re.S):
        orbits[m.group(1)]=[parse_orbit(line) for line in m.group(2).splitlines() if line.strip() and not line.strip().startswith('--')]
    groups=[]
    for i in range(32):
        m=re.search(rf'def orbGrp_{i}\s*:\s*List \(List CutOrbit\)\s*:=\s*\[(.*?)\]',text,re.S);assert m
        names=re.findall(r'orb_\d+_\d+',m.group(1));groups.append([orbits[name] for name in names])
    def natlist(name):
        m=re.search(rf'def {name}\s*:\s*List Nat\s*:=\s*\[(.*?)\]',text,re.S);assert m,name
        return [int(x,0) for x in re.findall(r'0x[0-9a-fA-F]+|\d+',m.group(1))]
    meta={}
    for parity in ('o','e'):
        pf=[];pr=[];us=[]
        for g in range(16):
            pf.append(natlist(f'pF16_{parity}_{g}'));pr.append(natlist(f'pR16_{parity}_{g}'));us.append(natlist(f'uS16_{parity}_{g}'))
        meta[parity]={'pf':pf,'pr':pr,'us':us,'dim':int(re.search(rf'def dim_{parity}\s*:\s*Nat\s*:=\s*(\d+)',text).group(1)),'dKB2':int(re.search(rf'def dKB2_{parity}\s*:\s*Nat\s*:=\s*(\d+)',text).group(1)),'shiftMid':int(re.search(rf'def shiftMid_{parity}\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+|\d+)',text).group(1),0)}
    meta['S']=int(re.search(r'def S_nat\s*:\s*Nat\s*:=\s*(\d+)',text).group(1))
    return sp,groups,meta

def odd_sign(n,h,a):
    if a==h:return 0,0
    if a<h:return 1+a,1
    return 1+(n-a),-1

def even_row(n,a):return 1+(a if a<=n-a else n-a)

def orbit_coeff(orb,isEven,n,dim):
    h=n//2;n4=n**4;out={}
    def add(r,c,v):
        if v and 0<=r<dim and 0<=c<dim:out[(r,c)]=out.get((r,c),0)+v
    def sym(r,c,v):add(r,c,v);add(c,r,v)
    def zpair(a,b,delta):
        if isEven:sym(even_row(n,a),even_row(n,b),-delta)
        else:
            ra,sa=odd_sign(n,h,a);rb,sb=odd_sign(n,h,b)
            if sa and sb:sym(ra,rb,-(sa*sb*delta))
    def row0(a,delta):
        if isEven:return
        r,s=odd_sign(n,h,a)
        if s:sym(0,r,-(s*delta))
    def row1(a,delta):
        if not isEven:return
        sym(0,even_row(n,a),-delta)
    def hyp_instance(sb,bw,terms,hw):
        for vp,cp in terms:
            rp,sp=(even_row(n,vp),1) if isEven else odd_sign(n,h,vp)
            if not sp:continue
            for vq,cq in terms:
                if vq==vp:continue
                rq,sq=(even_row(n,vq),1) if isEven else odd_sign(n,h,vq)
                if sq:add(rp,rq,-(sp*sq*cp*cq*hw))
        active=(sb!=0 and sb!=( -1 if isEven else 1))
        if active:
            for v,c in terms:
                if isEven:sym(1,even_row(n,v),-(2*bw*c*hw))
                else:
                    r,s=odd_sign(n,h,v)
                    if s:sym(1,r,-(2*s*bw*c*hw))
    k=orb['kind'];w=orb['wq'];hw=24*n4
    if k=='hyp':
        hyp_instance(orb['sb'],orb['bw'],orb['terms'],hw)
        if not orb['self']:
            rev=[(n-v,c) for v,c in reversed(orb['terms'])]
            hyp_instance(orb['sb'],orb['sb']*orb['bw'] if orb['sb'] else 0,rev,hw)
    elif k=='bnd':
        a,b,sgn=orb['a'],orb['b'],orb['sgn']
        if a==0 and b==n and orb['self']:zpair(0,n,sgn*hw)
        else:zpair(0,b,sgn*hw);zpair(n-b,n,sgn*hw)
    else:
        typ,i,sa,sb=orb['typ'],orb['i'],orb['sa'],orb['sb'];qw=12*n4
        if typ==1:
            row0(0,sa*hw);row0(i,sb*qw);row1(i,-(sb*hw));zpair(0,i,sa*sb*hw)
            row0(n,-sa*hw);row0(n-i,-sb*qw);row1(n-i,-sb*hw);zpair(n,n-i,sa*sb*hw)
        elif typ==3 and orb['self']:
            row0(0,sa*qw);row0(n,sb*qw);row1(0,sa*hw);row1(n,-(sb*hw));zpair(0,n,sa*sb*hw)
        else:
            zpair(0,n,hw);zpair(0,n,hw)
    return out

def cost_coeff(orb,n):
    k=orb['kind'];w=orb['wq']
    if k=='hyp':
        sq=(orb['bw']**2 if orb['sb'] else 0)+sum(c*c for _,c in orb['terms'])
        return (1 if orb['self'] else 2)*3*(sq-1)
    if k=='bnd':
        if orb['a']==0 and orb['b']==n and orb['self']:return 1
        if orb['a']==0 and 1<=orb['b']<n and not orb['self']:return 6
        return 0
    if orb['typ']==1 and 1<=orb['i']<n and not orb['self']:return 6
    if orb['typ']==3 and orb['i']==0 and orb['self'] and orb['sb']==-orb['sa']:return 1
    if orb['typ']==3 and orb['i']==0 and not orb['self'] and orb['sa']==1 and orb['sb']==1:return 2
    return 0

def base_entry(sp,isEven,r,c):
    n=sp['n'];h=n//2;n2=n*n;n3=n2*n;n4=n2*n2;alp=sp['alpNat']
    gm=lambda i:sp['mu'][i] if 0<=i<len(sp['mu']) else 0
    gl=lambda i:sp['lam'][i] if 0<=i<len(sp['lam']) else 0
    gn=lambda i:sp['nu'][i] if 0<=i<len(sp['nu']) else 0
    gt=lambda i:sp['t'][i] if 0<=i<len(sp['t']) else 0
    smu=lambda d:gm(n+d)+gm(n-d)
    dmu=lambda d:gm(n+d)-gm(n-d)
    if not isEven:
        if r==0 and c==0:return 48*n4*sp['g0Nat']
        if r==0:return 48*n3*gt(c-1)+96*n2*sp['betInt']*(2*(c-1)-n)
        if c==0:return 48*n3*gt(r-1)+96*n2*sp['betInt']*(2*(r-1)-n)
        i,j=r-1,c-1;core=768*alp*(2*i-n)*(2*j-n)-96*n3*(smu(abs(i-j))-smu(n-i-j))
        return core+(96*n4*gl(i)+(0 if i==0 else 64*n*alp) if i==j else 0)
    if r==0 and c==0:return 48*n4*sp['g2Nat']
    if r==0:
        j=c-1
        return 96*n3*dmu(h)+48*n4*sp['s1Int'] if j==h else 96*n3*(dmu(n-j)+dmu(j))+96*n4*sp['s1Int']
    if c==0:
        i=r-1
        return 96*n3*dmu(h)+48*n4*sp['s1Int'] if i==h else 96*n3*(dmu(n-i)+dmu(i))+96*n4*sp['s1Int']
    i,j=r-1,c-1
    if i==h and j==h:return 48*n4*(gn(h)+gl(h))-48*n3*smu(0)+32*n*alp
    if i==h:return 48*n4*(gn(j)+gn(h))-96*n3*smu(h-j)
    if j==h:return 48*n4*(gn(i)+gn(h))-96*n3*smu(h-i)
    core=96*n4*(gn(i)+gn(j))-96*n3*(smu(abs(i-j))+smu(n-i-j))
    return core+(96*n4*gl(i)+(128 if i==0 else 64)*n*alp if i==j else 0)

def build():
    sp,groups,meta=parse_data();n=sp['n'];vars=[];coeff_cost=[]
    for gi,grp in enumerate(groups):
        for si,sub in enumerate(grp):
            for oi,orb in enumerate(sub):
                vars.append((gi,si,oi,orb));coeff_cost.append(cost_coeff(orb,n))
    mats={}
    for parity,isEven in [('o',False),('e',True)]:
        dim=meta[parity]['dim'];coeff=[{} for _ in range(dim*dim)]
        for vi,(_,_,_,orb) in enumerate(vars):
            for (r,c),v in orbit_coeff(orb,isEven,n,dim).items():coeff[r*dim+c][vi]=coeff[r*dim+c].get(vi,0)+Q2*v
        base=np.zeros((dim,dim),dtype=object);const=np.zeros((dim,dim),dtype=object)
        pf=meta[parity]['pf'];pr=meta[parity]['pr'];us=meta[parity]['us'];S=meta['S'];dKB2=meta[parity]['dKB2'];shift=meta[parity]['shiftMid']
        for i in range(dim):
            pFi=pf[i//16][i%16];uSi=us[i//16][i%16]
            for j in range(dim):
                base[i,j]=base_entry(sp,isEven,i,j)
                pRj=pr[j//16][j%16];uSj=us[j//16][j%16]
                dot=(pFi*pRj//shift)%BASE_SLOT
                const[i,j]=Q2*base[i,j]+S*KB*(uSi+uSj)-S*(dot+dKB2)
        mats[parity]=(dim,coeff,const)
    return sp,groups,meta,vars,np.array(coeff_cost,dtype=float),mats

if __name__=='__main__':
    t=time.time();sp,groups,meta,vars,cost,mats=build();print('built',len(vars),'variables',sum(m[0] for m in mats.values()),'rows','seconds',time.time()-t)
    print('current_cost',sum(cost[i]*vars[i][3]['wq'] for i in range(len(vars))),sp['cutCost6'])
    for parity,(dim,coeff,const) in mats.items():
        cur=np.array([const[i,j]+sum(v*x[3]['wq'] for v,x in zip(coeff[i*dim+j].values(),[vars[k] for k in coeff[i*dim+j]])) for i in range(dim) for j in range(dim)],dtype=object).reshape(dim,dim)
        slacks=[]
        for i in range(dim):slacks.append(int(cur[i,i]-sum(abs(int(cur[i,j])) for j in range(dim) if j!=i)))
        print(parity,'min_slack',min(slacks),'negative',sum(x<=0 for x in slacks))
