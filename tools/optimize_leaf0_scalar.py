#!/usr/bin/env python3
"""Optimize Leaf0 scalar-only parameters thetaNat and xLags; PSD data unchanged."""
from pathlib import Path
from fractions import Fraction as F
import importlib.util,json
spec=importlib.util.spec_from_file_location('sl',Path(__file__).resolve().parent.parent/'tools/search_leaf_library.py')
sl=importlib.util.module_from_spec(spec);spec.loader.exec_module(sl)
sp=sl.parse_leaf(sl.CERTS/'Leaf0Data.lean');n=sp['n'];h=n//2;mu=sp['mu'];lam=sp['lam']
gm=lambda i:mu[i] if 0<=i<len(mu) else 0
gl=lambda i:lam[i] if 0<=i<len(lam) else 0
smu=lambda d:gm(n+d)+gm(n-d)
negMu0=max(0,-gm(n))
twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,gm(k)) for k in range(2*n+1))
lam0=gl(0);lamMid=gl(h)
tr=(6*n-2)*2*gm(n)+2*(gm(2*n)+gm(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1))
n2=n*n
base_no_cut=2*n*tr-12*n2*sp['g0Nat']-n2*sp['g2Nat']-8*n2*lam0-12*n2*(2*sum(gl(k+1) for k in range(h-1))+lamMid)-8*sp['alpNat']-2*n2*sp['cutCost6']
js=list(range(1,10));caps={j:min(gm(n+j),gm(n-j)) for j in js}

def allocate(theta):
    budget=(n*theta+2*negMu0)//2
    x={j:1 for j in js};used=sum(6*j for j in js)
    for j in js:
        add=min(caps[j]-1,(budget-used)//(6*j))
        x[j]+=add;used+=6*j*add
    return x,used,budget

def ceiling(theta,x):
    sumX=sum(x.values());twoDenom=twoNpos-4*sumX
    threeEth=2*max(0,theta-lam0)+6*sum(max(0,theta-gl(k+1)) for k in range(h-1))+3*max(0,theta-lamMid)
    c0=F(base_no_cut-4*n2*threeEth,24*n2*twoDenom)
    c1=F(sp['betInt'],2*twoDenom);c2=-F(sp['alpNat'],2*twoDenom)
    return min(sl.val((c0,c1,c2),F(0)),sl.val((c0,c1,c2),F(3,8000))),twoDenom,threeEth,sumX

best=None
for theta in range(250000,500001):
    x,used,budget=allocate(theta)
    if used>budget or 4*sum(x.values())>=twoNpos: continue
    c,td,te,sx=ceiling(theta,x)
    if best is None or c>best[0]:best=(c,theta,x,td,te,sx,used,budget)
print('BEST',best[0],float(best[0]))
print('THETA',best[1]);print('X',best[2]);print('TWO_DENOM',best[3]);print('THREE_ETH',best[4]);print('SUM_X',best[5]);print('USED',best[6],'BUDGET',best[7])
print('CURRENT',ceiling(sp['thetaNat'],{j:x for j,x in sp['xLags']})[:3])
