#!/usr/bin/env python3
"""Trusted kernel: exact rational/fixed-point interval checks only; no solver imports."""
if not __debug__: raise SystemExit("run without -O/-OO")
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import sys

def need(x, msg="check failed"):
    if not x: raise SystemExit(msg)

def lower_bound(path):
    lines=[[int(x) for x in s.split()] for s in open(path,encoding="utf-8") if s.strip()]
    need(len(lines)==114,"expected 19 six-line certificate cells")
    cells=[lines[i:i+6] for i in range(0,len(lines),6)]
    W=[F(x,4) for x in [4,22,23,32,33,44,45,57,58,72,74,82,84,108,132,138,140,160]]
    C=10**8; S=10**60; N=4096; params=[]; rects=[]
    for g,sc,q,a,b,d in cells:
        need(len(g)==4 and len(sc)==7 and all(len(v)==18 for v in (q,a,b,d)),"bad cell shape")
        need(sc[1]>=0 and sc[2]>=0 and min(q)>0,"bad coefficient sign")
        need(0<=g[0]<g[1]<=32 and 0<=g[2]<g[3]<=32,"bad rectangle")
        rects.append((F(g[0],32),F(g[1],32),F(g[2],128),F(g[3],128)))
        params.append([[F(x,C) for x in v] for v in (sc,q,a,b,d)])
    def cover(rs):
        xs=sorted({x for a,b,c,d in rs for x in (a,b)}); ys=sorted({y for a,b,c,d in rs for y in (c,d)})
        need((xs[0],xs[-1],ys[0],ys[-1])==(0,1,0,F(1,4)),"cover boundary")
        for yl,yh in zip(ys,ys[1:]):
            y=(yl+yh)/2; end=F(0)
            for a,b in sorted((a,b) for a,b,c,d in rs if c<y<d): need(a==end,"cover gap/overlap"); end=b
            need(end==1,"cover endpoint")
        need(sum((b-a)*(d-c) for a,b,c,d in rs)==F(1,4),"cover area")
    cover(rects)
    def ceil(n,d): return -((-n)//d)
    def exact(x):
        x=F(x)*S; return x.numerator//x.denominator,ceil(x.numerator,x.denominator)
    def add(x,y): return x[0]+y[0],x[1]+y[1]
    def neg(x): return -x[1],-x[0]
    def scale(x,r):
        r=F(r); a,b=x if r>=0 else (x[1],x[0]); return a*r.numerator//r.denominator,ceil(b*r.numerator,r.denominator)
    def mul(x,y):
        p=[a*b for a in x for b in y]; return min(p)//S,ceil(max(p),S)
    def mag(x): return max(abs(x[0]),abs(x[1]))
    def down(x,d):
        x=F(x); return F(x.numerator*10**d//x.denominator,10**d)
    def up(x,d): return -down(-F(x),d)
    def chordplus(x,y):
        if x>=0 and y>=0: return F(x+y,2)
        if x<=0 and y<=0: return F(0)
        return F(max(x,y)**2,2*abs(x-y))
    CS=[]
    for w in W:
        x=w/N; need(0<=x<=F(5,512),"trig range"); cs=[]
        for odd in (0,1):
            v=sum((-1)**k*x**(2*k+odd)/factorial(2*k+odd) for k in range(17)); e=x**(34+odd)/factorial(34+odd)
            cs.append((exact(v-e)[0],exact(v+e)[1]))
        dc,ds=cs; c,s=(S,S),(0,0); grid=[(c,s)]
        for k in range(2*N): c,s=add(mul(c,dc),neg(mul(s,ds))),add(mul(s,dc),mul(c,ds)); grid.append((c,s))
        CS.append(grid)
    enc=[]
    for i,(sc,q,a,b,d) in enumerate(params):
        A,B,D,E,theta,kappa,mu=sc; za,zb,_,_=rects[i]; sj=[scale(CS[j][N][1],1/W[j]) for j in range(18)]
        H=exact(A-2*B/3+16*D/15)
        for qq,sn in zip(q,sj): H=add(H,scale(mul(sn,sn),-qq))
        bs=[add(exact(bb),scale(sn,dd)) for bb,sn,dd in zip(b,sj,d)]
        MP=2*B+48*D+sum((qq+abs(dd))*w*w for qq,dd,w in zip(q,d,W))
        MR=2*abs(mu)+2*sum((abs(aa)+F(mag(bb),S))*w*w for aa,bb,w in zip(a,bs,W))
        psum=0; plower=F(0); previous=None; qsum=[0,0]
        for k in range(N+1):
            u=F(k,N); t=2*u; pe=exact(A-B*t*t+D*t**4); po=exact(E*t)
            re=exact(-theta-mu*u*u); ro=exact(-2*kappa*u)
            for j in range(18):
                ct,st=CS[j][2*k]; cu,su=CS[j][k]
                pe=add(pe,scale(ct,-q[j])); po=add(po,scale(st,d[j]))
                re=add(re,scale(cu,2*a[j])); ro=add(ro,mul(scale(su,2),bs[j]))
            pp,pm=add(pe,po),add(pe,neg(po)); weight=1 if k in (0,N) else 2
            psum+=weight*(max(pp[1],0)+max(pm[1],0))
            if previous is not None: plower+=chordplus(previous[0][0],pp[0])+chordplus(previous[1][0],pm[0])
            previous=pp,pm
            for j,z in enumerate((za,zb)):
                oz=add(ro,exact(4*D*z*u**3)); qsum[j]+=weight*max(mag(re),mag(oz))
        PU=F(psum,N*S)+4*MP/(3*N*N); PL=2*plower/(N*S)-4*MP/(3*N*N)
        need(PL>=F(999,1000),"positive-part lower enclosure failed")
        QU=[F(qsum[j],2*N*S)+(MR+24*D*abs(z))/(12*N*N) for j,z in enumerate((za,zb))]
        enc.append([up(PU,9),down(F(H[0],S),9),up(sum((aa*aa+bb*bb)/qq for aa,bb,qq in zip(a,b,q)),9)]+[up(x,9) for x in QU])
    def ratio(i,z,v,Q):
        A,B,D,E,theta,kappa,mu=params[i][0]; PU,H,T=enc[i][:3]
        return (H-T-Q-B*z*z/2-6*D*v*v+(E+kappa)*z+mu*v)/PU
    vals=[ratio(i,z,v,Q) for i in range(19) for z,Q in zip((rects[i][0],rects[i][1]),enc[i][3:]) for v in (rects[i][2],rects[i][3])]
    return min(vals)

def step_sup(values):
    a=[F(x) for x in values]; n=len(a); need(n>0 and all(0<=x<=1 for x in a),"step values outside [0,1]")
    need(sum(a)==F(n,2),"step mass is not exactly 1")
    h=F(2,n)
    return max(h*sum(a[i]*(1-a[i+k]) for i in range(n) if 0<=i+k<n) for k in range(-n+1,n))

if __name__=="__main__":
    need(len(sys.argv)==3,"usage: trusted_kernel.py lower DATA | upper VALUES.json")
    mode,path=sys.argv[1:]
    if mode=="lower":
        b=lower_bound(path); need(b>F(151,400),"baseline lower bound failed")
        print("BASELINE_EXACT",b); print("BASELINE_FLOAT",float(b)); print("CERTIFIED True")
    elif mode=="upper":
        import json
        v=json.load(open(path,encoding="utf-8"))["values"]; s=step_sup(v)
        print("STEP_SUP_EXACT",s); print("STEP_SUP_FLOAT",float(s)); print("CERTIFIED True")
    else: raise SystemExit("unknown mode")
