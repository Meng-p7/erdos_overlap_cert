#!/usr/bin/env python3
"""Explore convex combinations of the two n=500 Pure-h certificates Leaf0 and Leaf2."""
from pathlib import Path
import importlib.util,math,json,bisect
spec=importlib.util.spec_from_file_location('sl',Path(__file__).resolve().parent.parent/'tools/search_leaf_library.py')
sl=importlib.util.module_from_spec(spec);spec.loader.exec_module(sl)
A=sl.parse_leaf(sl.CERTS/'Leaf0Data.lean');B=sl.parse_leaf(sl.CERTS/'Leaf2Data.lean')
assert A['n']==B['n']==500
n=A['n'];h=n//2;n2=n*n

def mix(a,b,alpha): return alpha*a+(1-alpha)*b

def optimize(alpha):
    mu=[mix(x,y,alpha) for x,y in zip(A['mu'],B['mu'])]
    lam=[mix(x,y,alpha) for x,y in zip(A['lam'],B['lam'])]
    gm=lambda i:mu[i] if 0<=i<len(mu) else 0
    gl=lambda i:lam[i] if 0<=i<len(lam) else 0
    smu=lambda d:gm(n+d)+gm(n-d)
    negMu0=max(0,-gm(n));twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,gm(k)) for k in range(2*n+1))
    lam0=gl(0);lamMid=gl(h)
    tr=(6*n-2)*2*gm(n)+2*(gm(2*n)+gm(0))+sum(12*(n-(k+1))*smu(k+1) for k in range(n-1))
    g0=mix(A['g0Nat'],B['g0Nat'],alpha);g2=mix(A['g2Nat'],B['g2Nat'],alpha);alp=mix(A['alpNat'],B['alpNat'],alpha);bet=mix(A['betInt'],B['betInt'],alpha);cut=mix(A['cutCost6'],B['cutCost6'],alpha)
    base=2*n*tr-12*n2*g0-n2*g2-8*n2*lam0-12*n2*(2*sum(gl(k+1) for k in range(h-1))+lamMid)-8*alp-2*n2*cut
    js=list(range(1,13));caps={j:max(1,min(gm(n+j),gm(n-j))) for j in js}
    sorted_lam=sorted(lam[1:h]); prefix=[0]
    for v in sorted_lam: prefix.append(prefix[-1]+v)
    def sum_pos(theta):
        idx=bisect.bisect_left(sorted_lam,theta)
        return theta*idx-prefix[idx]
    best=None
    for theta in range(300000,420001):
        budget=(n*theta+2*negMu0)//2
        x={j:1 for j in js};used=sum(6*j for j in js)
        if used>budget:continue
        for j in js:
            add=min(caps[j]-1,(budget-used)//(6*j));x[j]+=add;used+=6*j*add
        sumX=sum(x.values());twoDenom=twoNpos-4*sumX
        if twoDenom<=0:continue
        threeEth=2*max(0,theta-lam0)+6*sum_pos(theta)+3*max(0,theta-lamMid)
        c0=(base-4*n2*threeEth)/(24*n2*twoDenom);c1=bet/(2*twoDenom);c2=-alp/(2*twoDenom)
        c=min(c0,c0+c1*3/8000+c2*(3/8000)**2)
        if best is None or c>best[0]:best=(c,theta,x,twoDenom,threeEth,sumX)
    return best

best=None
for i in range(41):
    alpha=i/40
    r=optimize(alpha)
    if r and (best is None or r[0]>best[0]):best=(r[0],alpha,r)
    if i%10==0:print('ALPHA',alpha,'CEIL',r[0] if r else None,flush=True)
print('BEST',best)
print('IMPROVEMENT',best[0]-0.38063623241689865)
