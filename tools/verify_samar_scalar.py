#!/usr/bin/env python3
"""Exact independent check of the scalar layer for the raised Samar target."""
from pathlib import Path
from fractions import Fraction as F
import re,sys,json
ROOT=Path(__file__).resolve().parent.parent
CERTS=ROOT/'samar_lean/Erdos36LowerBound/Certs'
TARGET=F(12555418894499731,32985348806070000)

def parse_leaf(path):
    text=path.read_text(encoding='utf-8')
    sp={k:int(v) for k,v in re.findall(r'\b(n|hLoNum|hLoDen|hHiNum|hHiDen|alpNat|g0Nat|g2Nat|thetaNat)\s*:=\s*(\d+)',text)}
    sp['betInt']=int(re.search(r'betInt\s*:=\s*(-?\d+)',text).group(1))
    sp['cutCost6']=int(re.search(r'def cutCost6\s*:\s*Nat\s*:=\s*(\d+)',text).group(1))
    sp['xLags']=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(\d+)\)',re.search(r'xLags\s*:=\s*\[(.*?)\]',text,re.S).group(1))]
    for name,key,size in [('muC','mu',2*sp['n']+1),('lamC','lam',sp['n']//2+1),('nuC','nu',sp['n']//2+1),('tC','t',sp['n']//2)]:
        arr=[]
        for m in re.finditer(rf'def {name}_(\d+)\s*:\s*List (?:Int|Nat)\s*:=?\s*\[(.*?)\]',text,re.S):
            arr.extend(int(x) for x in re.findall(r'-?\d+',m.group(2)))
        assert len(arr)==size,(path,name,len(arr),size)
        sp[key]=arr
    return sp

def check_leaf(sp):
    n=sp['n'];h=n//2;mu=sp['mu'];lam=sp['lam'];t=sp['t']
    assert 2<=n<=500 and n%2==0 and sp['hLoDen']>0 and sp['hHiDen']>0
    assert sp['hLoNum']*sp['hHiDen']<sp['hHiNum']*sp['hLoDen']
    gm=lambda i:mu[i] if 0<=i<len(mu) else 0
    gl=lambda i:lam[i] if 0<=i<len(lam) else 0
    gt=lambda i:t[i] if 0<=i<len(t) else 0
    smu=lambda d:gm(n+d)+gm(n-d)
    dmu=lambda d:gm(n+d)-gm(n-d)
    t0=dmu(n)+2*sum(dmu(k+1) for k in range(n-1))
    assert gt(0)==t0
    for i in range(h-1):
        assert gt(i+1)==gt(i)-(dmu(i+1)+dmu(i)+dmu(n-i)+dmu(n-i-1))
    prev=0;sumX=0;sum6jX=0
    for j,xq in sp['xLags']:
        assert prev<j and j<n and xq>0 and xq<=gm(n+j) and xq<=gm(n-j)
        sumX+=xq;sum6jX+=6*j*xq;prev=j
    mu0=gm(n);negMu0=max(0,-mu0)
    assert 2*sum6jX<=n*sp['thetaNat']+2*negMu0
    twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,gm(k)) for k in range(2*n+1))
    assert 4*sumX<twoNpos
    twoDenom=twoNpos-4*sumX
    lam0=gl(0);lamMid=gl(h);sumLamInner=2*sum(gl(k+1) for k in range(h-1))+lamMid
    tr=(6*n-2)*2*gm(n)+2*(gm(2*n)+gm(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1))
    n2=n*n
    base=2*n*tr-12*n2*sp['g0Nat']-n2*sp['g2Nat']-8*n2*lam0-12*n2*sumLamInner-8*sp['alpNat']-2*n2*sp['cutCost6']
    threeEth=2*max(0,sp['thetaNat']-lam0)+6*sum(max(0,sp['thetaNat']-gl(k+1)) for k in range(h-1))+3*max(0,sp['thetaNat']-lamMid)
    ceilings=[]
    for p,q in [(sp['hLoNum'],sp['hLoDen']),(sp['hHiNum'],sp['hHiDen'])]:
        q2=q*q;end=base*q2-12*n2*sp['alpNat']*p*p+12*n2*sp['betInt']*p*q
        A=24*n2*q2*twoDenom;B=end-4*n2*q2*threeEth
        assert TARGET.numerator*A<=TARGET.denominator*B,(n,p,q)
        ceilings.append(F(B,A))
    return min(ceilings)

rows=[]
for i in range(16):
    sp=parse_leaf(CERTS/f'Leaf{i}Data.lean');ceil=check_leaf(sp);rows.append((i,ceil))
best=min(ceil for i,ceil in rows)
assert best>=TARGET
print('TARGET',TARGET)
print('GLOBAL_SCALAR_CEILING',best)
print('BINDING_LEAF',min(rows,key=lambda x:x[1])[0])
print('SCALAR_LAYER_PASS True')
