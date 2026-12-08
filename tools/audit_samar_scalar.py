#!/usr/bin/env python3
"""Audit the exact scalar endpoint slack of Samar's 16 Lean SDP leaves."""
from pathlib import Path
from fractions import Fraction as F
import re,json,sys
ROOT=Path(sys.argv[1] if len(sys.argv)>1 else r'C:\Users\rain\AppData\Local\Temp\erdos36-lower-bound-lean4\Erdos36LowerBound\Certs')

def parse_list(text,name):
    m=re.search(rf'def {re.escape(name)}\s*:\s*List (?:Int|Nat)\s*:=?\s*\[(.*?)\]',text,re.S)
    if not m: raise ValueError(name)
    body=m.group(1)
    return [int(x) for x in re.findall(r'-?\d+',body)]

def parse_leaf(path):
    text=path.read_text(encoding='utf-8')
    spec={k:int(v) for k,v in re.findall(r'\b(n|hLoNum|hLoDen|hHiNum|hHiDen|alpNat|g0Nat|g2Nat|thetaNat)\s*:=\s*(\d+)',text)}
    spec['betInt']=int(re.search(r'betInt\s*:=\s*(-?\d+)',text).group(1))
    spec['cutCost6']=int(re.search(r'def cutCost6\s*:\s*Nat\s*:=\s*(\d+)',text).group(1))
    spec['xLags']=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(\d+)\)',re.search(r'xLags\s*:=\s*\[(.*?)\]',text,re.S).group(1))]
    mu=[];lam=[];nu=[];t=[]
    for name,arr in [('muC',mu),('lamC',lam),('nuC',nu),('tC',t)]:
        for m in re.finditer(rf'def {name}_(\d+)\s*:\s*List (?:Int|Nat)\s*:=?\s*\[(.*?)\]',text,re.S):
            arr.extend(int(x) for x in re.findall(r'-?\d+',m.group(2)))
    spec.update(mu=mu,lam=lam,nu=nu,t=t)
    return spec

def scalar_metrics(sp):
    n=sp['n'];h=n//2;mu=sp['mu'];lam=sp['lam']
    getmu=lambda i: mu[i] if 0<=i<len(mu) else 0
    getlam=lambda i: lam[i] if 0<=i<len(lam) else 0
    smu=lambda d:getmu(n+d)+getmu(n-d)
    dmu=lambda d:getmu(n+d)-getmu(n-d)
    sumX=sum(x for j,x in sp['xLags']); sum6jX=sum(6*j*x for j,x in sp['xLags'])
    twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,getmu(k)) for k in range(2*n+1))
    twoDenom=twoNpos-4*sumX
    lam0=getlam(0);lamMid=getlam(h);inner=sum(getlam(k+1) for k in range(h-1));sumLamInner=2*inner+lamMid
    tr=(6*n-2)*2*getmu(n)+2*(getmu(2*n)+getmu(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1))
    n2=n*n
    base=2*n*tr-12*n2*sp['g0Nat']-n2*sp['g2Nat']-8*n2*lam0-12*n2*sumLamInner-8*sp['alpNat']-2*n2*sp['cutCost6']
    e0=max(0,sp['thetaNat']-lam0);eMid=max(0,sp['thetaNat']-lamMid);ePairs=sum(max(0,sp['thetaNat']-getlam(k+1)) for k in range(h-1));threeEth=2*e0+6*ePairs+3*eMid
    vals=[]
    for tag,p,q in [('lo',sp['hLoNum'],sp['hLoDen']),('hi',sp['hHiNum'],sp['hHiDen'])]:
        q2=q*q;end=base*q2-12*n2*sp['alpNat']*p*p+12*n2*sp['betInt']*p*q
        A=24*n2*q2*twoDenom;B=end-4*n2*q2*threeEth
        vals.append((tag,F(B,A),F(p,q),A,B))
    return min(vals,key=lambda x:x[1]),vals,dict(twoDenom=twoDenom,base=base,threeEth=threeEth,sumX=sumX,sum6jX=sum6jX)

rows=[]
for i in range(16):
    sp=parse_leaf(ROOT/f'Leaf{i}Data.lean'); bind,ends,extra=scalar_metrics(sp)
    rows.append({'leaf':i,'n':sp['n'],'interval':[str(F(sp['hLoNum'],sp['hLoDen'])),str(F(sp['hHiNum'],sp['hHiDen']))],'max_scalar_target':str(bind[1]),'max_scalar_float':float(bind[1]),'binding_endpoint':bind[0],'current_slack':float(bind[1]-F(38063623,100000000)),'ends':[(a,str(b),float(b)) for a,b,_,_,_ in ends]})
print(json.dumps(rows,indent=2))
print('GLOBAL_SCALAR_CEILING',min(r['max_scalar_float'] for r in rows))
