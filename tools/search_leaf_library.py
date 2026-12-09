#!/usr/bin/env python3
"""Search interval covers using the 16 existing Pure-h PSD certificate libraries."""
from pathlib import Path
from fractions import Fraction as F
import re,math,json
ROOT=Path(__file__).resolve().parent.parent
CERTS=ROOT/'samar_lean/Erdos36LowerBound/Certs'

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
        assert len(arr)==size
        sp[key]=arr
    return sp

def coeffs(sp):
    n=sp['n'];h=n//2;mu=sp['mu'];lam=sp['lam']
    gm=lambda i:mu[i] if 0<=i<len(mu) else 0
    gl=lambda i:lam[i] if 0<=i<len(lam) else 0
    smu=lambda d:gm(n+d)+gm(n-d)
    sumX=sum(x for j,x in sp['xLags'])
    twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,gm(k)) for k in range(2*n+1))
    twoDenom=twoNpos-4*sumX
    lam0=gl(0);lamMid=gl(h);sumLamInner=2*sum(gl(k+1) for k in range(h-1))+lamMid
    tr=(6*n-2)*2*gm(n)+2*(gm(2*n)+gm(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1))
    n2=n*n
    base=2*n*tr-12*n2*sp['g0Nat']-n2*sp['g2Nat']-8*n2*lam0-12*n2*sumLamInner-8*sp['alpNat']-2*n2*sp['cutCost6']
    threeEth=2*max(0,sp['thetaNat']-lam0)+6*sum(max(0,sp['thetaNat']-gl(k+1)) for k in range(h-1))+3*max(0,sp['thetaNat']-lamMid)
    c0=F(base-4*n2*threeEth,24*n2*twoDenom)
    c1=F(sp['betInt'],2*twoDenom)
    c2=-F(sp['alpNat'],2*twoDenom)
    return c0,c1,c2

def val(c,H): return c[0]+c[1]*H+c[2]*H*H

def roots(c,T):
    # c2 H^2 + c1 H + c0 - T = 0, c2 < 0
    a=float(c[2]);b=float(c[1]);d=float(c[0]-T)
    disc=b*b-4*a*d
    if disc<0:return None
    r=math.sqrt(disc)
    return ((-b-r)/(2*a),(-b+r)/(2*a))

def cover(T,certs):
    intervals=[]
    for i,c in enumerate(certs):
        r=roots(c,T)
        if r:
            lo=max(0.0,r[0]);hi=min(0.5,r[1])
            if lo<=hi: intervals.append((lo,hi,i))
    intervals.sort()
    x=0.0;chosen=[]
    while x<0.5-1e-15:
        candidates=[z for z in intervals if z[0]<=x+1e-12 and z[1]>x+1e-12]
        if not candidates:return None
        z=max(candidates,key=lambda z:z[1]);chosen.append(z);x=z[1]
    return chosen

if __name__=='__main__':
    certs=[coeffs(parse_leaf(CERTS/f'Leaf{i}Data.lean')) for i in range(16)]
    for i,c in enumerate(certs):
        print('CERT',i,'C0',float(val(c,F(0))),'C_mid',float(val(c,F(3,16000))),'C_end',float(val(c,F(3,8000))))
    lo=0.38063623;hi=0.38065
    for _ in range(80):
        mid=(lo+hi)/2
        if cover(mid,certs):lo=mid
        else:hi=mid
    print('BEST_FLOAT',lo)
    ch=cover(lo,certs)
    print('COVER',ch)
    if ch:
        x=F(0);rows=[]
        for loF,hiF,i in ch:
            y=F(3,8000) if hiF>=0.5-1e-12 else F(hiF).limit_denominator(10**12)
            if y<=x:y=x+F(1,10**12)
            rows.append({'cert':i,'lo':str(x),'hi':str(y),'ceil_lo':str(val(certs[i],x)),'ceil_hi':str(val(certs[i],y))})
            x=y
        print(json.dumps(rows,indent=2))
