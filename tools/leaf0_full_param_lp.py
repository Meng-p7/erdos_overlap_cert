#!/usr/bin/env python3
"""Full affine Leaf0 parameter LP under Gershgorin diagonal dominance."""
from pathlib import Path
import importlib.util,time,json,os
import numpy as np
import cvxpy as cp
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)

def scalar_B(sp,cutcost,p,q):
    n=sp['n'];h=n//2;mu=sp['mu'];lam=sp['lam'];gm=lambda i:mu[i] if 0<=i<len(mu) else 0;gl=lambda i:lam[i] if 0<=i<len(lam) else 0;smu=lambda d:gm(n+d)+gm(n-d)
    tr=(6*n-2)*2*gm(n)+2*(gm(2*n)+gm(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1));n2=n*n
    base=2*n*tr-12*n2*sp['g0Nat']-n2*sp['g2Nat']-8*n2*gl(0)-12*n2*(2*sum(gl(k+1) for k in range(h-1))+gl(h))-8*sp['alpNat']-2*n2*cutcost
    threeEth=2*max(0,sp['thetaNat']-gl(0))+6*sum(max(0,sp['thetaNat']-gl(k+1)) for k in range(h-1))+3*max(0,sp['thetaNat']-gl(h))
    return base*q*q-12*n2*sp['alpNat']*p*p+12*n2*sp['betInt']*p*q-4*n2*q*q*threeEth

def param_layout(sp):
    names=['g0Nat','g2Nat','alpNat','betInt','s1Int'];idx={};vals=[];k=0
    for name in names:idx[name]=k;vals.append(int(sp[name]));k+=1
    for name in ['mu','lam','nu','t']:
        idx[name]=k
        vals.extend(int(x) for x in sp[name]);k+=len(sp[name])
    return names,idx,np.array(vals,dtype=object)

def base_coeffs(sp,isEven,dim,idx):
    n=sp['n'];h=n//2;n2=n*n;n3=n2*n;n4=n2*n2;out=[{} for _ in range(dim*dim)]
    def add(r,c,k,v):
        if v:out[r*dim+c][k]=out[r*dim+c].get(k,0)+int(v)
    def smu_add(r,c,d,v):
        add(r,c,idx['mu']+n+d,v);add(r,c,idx['mu']+n-d,v)
    def dmu_add(r,c,d,v):
        add(r,c,idx['mu']+n+d,v);add(r,c,idx['mu']+n-d,-v)
    if not isEven:
        add(0,0,idx['g0Nat'],48*n4)
        for c in range(1,dim):
            add(0,c,idx['t']+c-1,48*n3);add(0,c,idx['betInt'],96*n2*(2*(c-1)-n))
            add(c,0,idx['t']+c-1,48*n3);add(c,0,idx['betInt'],96*n2*(2*(c-1)-n))
        for i in range(h):
            for j in range(h):
                r,c=i+1,j+1;add(r,c,idx['alpNat'],768*(2*i-n)*(2*j-n)+(64*n if i==j and i>0 else 0))
                if i==j:add(r,c,idx['lam']+i,96*n4)
                smu_add(r,c,abs(i-j),-96*n3);smu_add(r,c,n-i-j,96*n3)
    else:
        add(0,0,idx['g2Nat'],48*n4)
        for c in range(1,dim):
            j=c-1
            if j==h:dmu_add(0,c,h,96*n3);add(0,c,idx['s1Int'],48*n4)
            else:dmu_add(0,c,n-j,96*n3);dmu_add(0,c,j,96*n3);add(0,c,idx['s1Int'],96*n4)
            add(c,0,idx['s1Int'],48*n4 if j==h else 96*n4)
            if j==h:dmu_add(c,0,h,96*n3)
            else:dmu_add(c,0,n-j,96*n3);dmu_add(c,0,j,96*n3)
        for i in range(h+1):
            for j in range(h+1):
                r,c=i+1,j+1
                if i==h and j==h:
                    add(r,c,idx['nu']+h,48*n4);add(r,c,idx['lam']+h,48*n4);add(r,c,idx['alpNat'],32*n);smu_add(r,c,0,-48*n3)
                elif i==h:
                    add(r,c,idx['nu']+j,48*n4);add(r,c,idx['nu']+h,48*n4);smu_add(r,c,h-j,-96*n3)
                elif j==h:
                    add(r,c,idx['nu']+i,48*n4);add(r,c,idx['nu']+h,48*n4);smu_add(r,c,h-i,-96*n3)
                else:
                    add(r,c,idx['nu']+i,96*n4);add(r,c,idx['nu']+j,96*n4);smu_add(r,c,abs(i-j),-96*n3);smu_add(r,c,n-i-j,-96*n3)
                    if i==j:add(r,c,idx['lam']+i,96*n4);add(r,c,idx['alpNat'],(128 if i==0 else 64)*n)
    return out

def self_test_coeffs(sp,idx):
    for isEven,dim in [(False,sp['n']//2+1),(True,sp['n']//2+2)]:
        co=base_coeffs(sp,isEven,dim,idx)
        for r,c in [(0,0),(0,1),(1,1),(1,2),(17,23),(dim-1,dim-1)]:
            for name in ['g0Nat','g2Nat','alpNat','betInt','s1Int']:
                sp2=dict(sp);sp2[name]=int(sp[name])+1;expect=lm.base_entry(sp2,isEven,r,c)-lm.base_entry(sp,isEven,r,c);got=co[r*dim+c].get(idx[name],0)
                assert expect==got,(isEven,r,c,name,expect,got)
    print('COEFF_SELF_TEST True',flush=True)

def main():
    if os.getenv('ORIGINAL_META'):lm.DATA=Path('C:/Users/rain/AppData/Local/Temp/Leaf0Data.before_full_param.lean')
    t=time.time();sp,groups,meta,vars,cost,mats=lm.build();names,idx,pvals=param_layout(sp);nparams=len(pvals);self_test_coeffs(sp,idx)
    xcur=np.array([v[3]['wq'] for v in vars],dtype=object);gcost=np.zeros(32)
    for i,v in enumerate(vars):gcost[v[0]]+=int(cost[i])*int(xcur[i])
    pscale=np.array([max(abs(int(v)),1) for v in pvals],dtype=float);nv0=nparams+32
    # Sparse affine matrices and exact current values.
    gmats={}
    for parity,(dim,coeff,const) in mats.items():
        gc=[{} for _ in range(dim*dim)]
        for e,d in enumerate(coeff):
            for k,v in d.items():gc[e][vars[k][0]]=gc[e].get(vars[k][0],0)+int(v)*int(xcur[k])
        pc=base_coeffs(sp,parity=='e',dim,idx);rr=[];cc=[];vv=[]
        for e,d in enumerate(pc):
            for k,v in d.items():rr.append(e);cc.append(k);vv.append(float(v)*pscale[k])
        P=coo_matrix((vv,(rr,cc)),shape=(dim*dim,nparams)).tocsr();rr=[];cc=[];vv=[]
        for e,d in enumerate(gc):
            for k,v in d.items():rr.append(e);cc.append(k);vv.append(float(v))
        G=coo_matrix((vv,(rr,cc)),shape=(dim*dim,32)).tocsr()
        cur=np.array([int(const[i,j])+sum(gc[i*dim+j].values()) for i in range(dim) for j in range(dim)],dtype=object)
        gmats[parity]=(dim,P,G,np.array([float(v) for v in cur]))
    up=cp.Variable(nparams);ug=cp.Variable(32);uth=cp.Variable();ev=cp.Variable(sp['n']//2+1);theta_scale=max(abs(sp['thetaNat']),1);theta=sp['thetaNat']+theta_scale*uth;cons=[up>=-0.01,up<=0.01,ug>=-0.001,ug<=0.001,uth>=-0.01,uth<=0.01,ev>=0]
    for k,name in enumerate(names):
        if name in ('mu','lam','nu','t'):
            off=idx[name]
            for j,val in enumerate(sp[name]):
                if name=='lam':cons.append(up[off+j]==0)
                elif val>0:cons.append(up[off+j]>=-float(val)/pscale[off+j])
                elif val<0:cons.append(up[off+j]<=-float(val)/pscale[off+j])
                else:cons.append(up[off+j]==0)
    for k in range(sp['n']//2+1):cons.append(ev[k]>=theta-sp['lam'][k])
    # Exact t-chunk recurrence and lag feasibility, all affine in mu/t changes.
    n=sp['n'];h=n//2;imu=idx['mu'];it=idx['t']
    dmu=lambda d: pscale[imu+n+d]*up[imu+n+d]-pscale[imu+n-d]*up[imu+n-d]
    dt=lambda i: pscale[it+i]*up[it+i]
    cons.append(dt(0)==dmu(n)+2*sum(dmu(k+1) for k in range(n-1)))
    for i in range(h-1):cons.append(dt(i+1)-dt(i)+dmu(i+1)+dmu(i)+dmu(n-i)+dmu(n-i-1)==0)
    for j,xq in sp['xLags']:
        cons.append(pscale[imu+n+j]*up[imu+n+j]>=xq-sp['mu'][n+j])
        cons.append(pscale[imu+n-j]*up[imu+n-j]>=xq-sp['mu'][n-j])
    twoNpos_expr=sum((1 if k in (0,2*n) else 2)*(sp['mu'][k]+pscale[imu+k]*up[imu+k]) for k in range(2*n+1) if sp['mu'][k]>0)
    cons.append(twoNpos_expr-4*sum(x for j,x in sp['xLags'])>=1)
    mu0=sp['mu'][n];sum6jX=sum(6*j*x for j,x in sp['xLags'])
    if mu0<0:cons.append(n*theta-2*(mu0+pscale[imu+n]*up[imu+n])-2*sum6jX>=0)
    else:cons.append(n*theta-2*sum6jX>=0)
    for parity,(dim,P,G,cur) in gmats.items():
        C=cur.reshape(dim,dim);delta=P@up+G@ug
        for i in range(dim):
            off=np.array([j for j in range(dim) if j!=i]);scales=np.maximum(np.abs(C[i,off]),1.0);si=max(abs(C[i,i]),1.0);tv=cp.Variable(dim-1)
            cons.append(cp.abs(cp.multiply(1/scales,C[i,off]+delta[i*dim+off]))<=tv)
            margin=0.5*(C[i,i]-sum(abs(C[i,j]) for j in range(dim) if j!=i))
            cons.append((C[i,i]+delta[i*dim+i])/si-cp.sum(cp.multiply(scales/si,tv))>=margin/si)
    # Target margin constraints B - C_target*A >= m, for both endpoints.
    target=12555418894499731/32985348806070000+1e-8;m=cp.Variable();n=sp['n'];mu=sp['mu'];sumX=sum(x for j,x in sp['xLags']);twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,mu[k]) for k in range(2*n+1));twoDenom=twoNpos-4*sumX
    for p,q in [(sp['hLoNum'],sp['hLoDen']),(sp['hHiNum'],sp['hHiDen'])]:
        B0=scalar_B(sp,sp['cutCost6'],p,q);A0=24*n*n*q*q*twoDenom;bcoef=np.zeros(nparams);acoef=np.zeros(nparams)
        for k in range(nparams):
            if k<len(names):
                name=names[k];sp2=dict(sp);sp2[name]=int(sp[name])+1
            else:
                name=next(nm for nm in ['mu','lam','nu','t'] if idx[nm]<=k<idx[nm]+len(sp[nm]));j=k-idx[name];sp2=dict(sp);arr=list(sp[name]);arr[j]=int(arr[j])+1;sp2[name]=arr
            bcoef[k]=float(scalar_B(sp2,sp['cutCost6'],p,q)-B0)*pscale[k]
        for k,val in enumerate(mu):
            if val>0:acoef[idx['mu']+k]=24*n*n*q*q*(1 if k in (0,2*n) else 2)*pscale[idx['mu']+k]
        bcoef=np.r_[bcoef,[-2*n*n*q*q*float(gcost[g]) for g in range(32)]];acoef=np.r_[acoef,np.zeros(32)]
        scale=max(abs(B0),abs(A0*target),np.max(np.abs(bcoef)),1.0)
        threeEth0=2*max(0,sp['thetaNat']-sp['lam'][0])+6*sum(max(0,sp['thetaNat']-sp['lam'][k+1]) for k in range(h-1))+3*max(0,sp['thetaNat']-sp['lam'][h]);weighted_e=2*ev[0]+6*cp.sum(ev[1:h])+3*ev[h]
        cons.append((B0-target*A0+bcoef@cp.hstack([up,ug])-target*acoef@cp.hstack([up,ug])-4*n*n*q*q*(weighted_e-threeEth0))/scale>=m)
    prob=cp.Problem(cp.Maximize(m),cons);ts=time.time()
    try:prob.solve(solver='CLARABEL',max_iter=500,tol_gap_abs=1e-10,tol_gap_rel=1e-10,tol_feas=1e-10,verbose=False)
    except Exception as ex:print('SOLVE_EXC',ex,flush=True);return
    print('STATUS',prob.status,'margin',prob.value,'solve_s',time.time()-ts,'total_s',time.time()-t,flush=True)
    if up.value is None:return
    pv=pvals+np.array(up.value).ravel()*pscale;gv=np.array(ug.value).ravel()+1
    out={'status':prob.status,'margin':prob.value,'param_values':[int(round(v)) for v in pv],'group_scales':gv.tolist(),'names':names,'thetaNat':int(round(theta.value))}
    (ROOT/'state/leaf0_full_param_candidate.json').write_text(json.dumps(out,indent=2)+'\n');print('WROTE state/leaf0_full_param_candidate.json',flush=True)

if __name__=='__main__':main()
