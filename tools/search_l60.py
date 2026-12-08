#!/usr/bin/env python3
"""Fast numerical surrogate for the L60 row-9 certificate; never certifying."""
from pathlib import Path
import json, math, time
import numpy as np
from scipy.optimize import minimize
ROOT=Path(__file__).resolve().parent.parent
W=np.array([4,22,23,32,33,44,45,57,58,72,74,82,84,108,132,138,140,160],dtype=float)/4
S=np.sin(W)/W
lines=[[int(x) for x in s.split()] for s in (ROOT/'certificates/l60_baseline.dat').read_text().splitlines() if s.strip()]
cells=[lines[i:i+6] for i in range(0,len(lines),6)]
raw=cells[9]
sc0=np.array(raw[1],dtype=float)/1e8
q0=np.array(raw[2],dtype=float)/1e8
a0=np.array(raw[3],dtype=float)/1e8
b0=np.array(raw[4],dtype=float)/1e8
d0=np.array(raw[5],dtype=float)/1e8
x0=np.r_[sc0,q0,a0,b0,d0]
TG=np.linspace(-2,2,8193); UG=np.linspace(-1,1,8193)
COS=np.cos(np.outer(TG,W)); SIN=np.sin(np.outer(TG,W))
COSU=np.cos(np.outer(UG,W)); SINU=np.sin(np.outer(UG,W))

def unpack(x): return x[:7],x[7:25],x[25:43],x[43:61],x[61:79]
def metrics(x):
    sc,q,a,b,d=unpack(x); A,B,D,E,theta,kappa,mu=sc
    psi=A-B*TG**2+D*TG**4+E*TG-COS@q+SIN@d
    U=np.trapezoid(np.maximum(psi,0),TG)
    H=A-2*B/3+16*D/15-np.dot(q,S*S)
    T=np.sum((a*a+b*b)/q)
    def Q(z):
        r=4*D*z*UG**3+2*(COSU@a+SINU@(b+d*S))-theta-2*kappa*UG-mu*UG**2
        return 0.5*np.trapezoid(np.abs(r),UG)
    beta=np.sum(np.floor(1e12*b*b/q)/1e12)
    return float(U),float(H),float(T),float(Q(0.0)),float(Q(1/32)),float(beta),Q

def ratios(x,zd=1/1800):
    U,H,T,Q0,Q1,beta,Q=metrics(x); sc,q,a,b,d=unpack(x); A,B,D,E,theta,kappa,mu=sc
    loss=890721/50000000000; kc=116187/1e12; sch=1486353/1e12; b43=16238132272123/42667759958016
    v0=21/128; v1=11/64; rr=3/128; Z=1/32; qe=Q(zd)
    def num(z,v,qq,even=False,credit=0): return H-T+credit-qq-B*z*z/2-6*D*v*v+((0 if even else E+kappa)*z)+mu*v
    left=[num(z,v,Q0 if z==0 else qe,True,beta)/(U-loss) for z in (0,zd) for v in (v0,v1)]
    qline=lambda z: Q0+(Q1-Q0)*z/Z
    middle=[(num(z,v,qe if z==zd else qline(z))+kc-sch*b43)/(U-loss-sch) for z in (zd,rr) for v in (v0,v1)]
    return min(left+middle),left,middle,(U,H,T,Q0,Q1,beta)


PAIRS=[(12,29,35259,35910),(12,30,7162,7294),(13,20,52742,53605),(13,27,75966,76861),(13,28,62460,63614),(14,19,7027,7257),(14,21,40149,40912),(14,22,100118,102102),(14,24,162261,165285),(14,26,25849,25711),(14,27,12796,13545),(15,19,105205,107130),(15,20,1539,1103),(15,25,138664,141243),(15,26,88314,90571),(16,16,43654,44457),(16,19,81410,83325),(16,22,33625,34561),(16,23,115981,117547),(17,20,189976,193420),(17,21,43064,43436),(17,23,68972,70860),(18,18,70191,71309),(18,21,144401,147533),(19,22,72995,73943),(20,20,1662,2051)]
def correction_margin(x):
    sc,q,a,b,d=unpack(x); A,B,D,E,theta,kappa,mu=sc
    h=1/2000; Hlim=31/1000; c=np.zeros(16); c[0]=A; c[1]=E; c[2]=-B; c[4]=D
    for j in range(16):
        if j%2==0: c[j]-=np.sum(q*((-1)**(j//2))*W**j/math.factorial(j))
        else: c[j]+=np.sum(d*((-1)**((j-1)//2))*W**j/math.factorial(j))
    err=np.sum((q+np.abs(d))*(W*Hlim)**16/math.factorial(16))
    de=np.sum((q+np.abs(d))*W*(W*Hlim)**15/math.factorial(15))
    add={}; rem={}
    for e in PAIRS:
        kk,ll=e[:2]; gamma=e[2]/1e8
        for j in (kk,ll): add[j]=add.get(j,0.0)+gamma
        for j in (kk+ll,kk+ll+1): rem[j]=rem.get(j,0.0)+gamma/2
    val=lambda t: sum(c[j]*t**j for j in range(16))
    margins=[]
    for j in set(add)|set(rem):
        derivative=2*c[2]*j*h-abs(c[1])-de-sum(n*abs(c[n])*((j+1)*h)**(n-1) for n in range(3,16))
        margins.append(derivative)
    for j,g in add.items(): margins.append(-max(val((j+1)*h),val(-(j+1)*h))-err-g)
    for j,g in rem.items(): margins.append(min(val(j*h),val(-j*h))-err-g)
    return float(min(margins))

if __name__=='__main__':
    t=time.time(); val,left,middle,m=ratios(x0)
    print('surrogate',val,'left',left,'middle',middle,'metrics',m[:6],'seconds',time.time()-t)
    print('exact_target',3945957506942881/10368080969891328)
