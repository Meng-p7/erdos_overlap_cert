#!/usr/bin/env python3
"""One bounded surrogate optimization round; output is never a certificate."""
from pathlib import Path
import argparse,json,time
import numpy as np
from scipy.optimize import minimize
from search_l60 import x0,ratios,metrics,correction_margin
ROOT=Path(__file__).resolve().parent.parent
ap=argparse.ArgumentParser(); ap.add_argument('--init'); ap.add_argument('--out',required=True); ap.add_argument('--strategy',type=int,default=0); ap.add_argument('--seed',type=int,default=0)
a=ap.parse_args()
if a.init: base=np.array(json.loads(Path(a.init).read_text())['x'],dtype=float)
else: base=np.r_[x0,1/1800]
if a.seed:
    rng=np.random.default_rng(a.seed); amp=[2e-5,1e-4,3e-4][a.strategy%3]
    base[:79]+=rng.normal(0,amp,79); base[79]*=1+rng.normal(0,0.02)
    base[7:25]=np.maximum(base[7:25],1e-6); base[1:3]=np.maximum(base[1:3],0.0)
scale=np.maximum(np.abs(base),1e-4); scale[-1]=max(abs(base[-1]),1/1800)
def obj(y):
    x=base+scale*y; zd=x[-1]
    if np.any(x[7:25]<=0) or x[1]<0 or x[2]<0 or zd<0 or zd>0.02: return 1e3
    U=metrics(x[:-1])[0]; cm=correction_margin(x[:-1])
    penalty=1e5*max(0.0,0.9998-U)**2+1e4*max(0.0,1e-5-cm)**2
    return -ratios(x[:-1],zd)[0]+penalty
bounds=[]
for i,v in enumerate(base):
    delta=max(2e-6,0.005*abs(v)) if i<79 else max(1e-6,0.05*abs(v))
    lo,hi=v-delta,v+delta
    if 7<=i<25: lo=max(lo,1e-10)
    elif i in (1,2): lo=max(lo,0.0)
    elif i==79: lo=max(lo,0.0); hi=min(hi,0.02)
    bounds.append(((lo-v)/scale[i],(hi-v)/scale[i]))
t=time.time(); res=minimize(obj,np.zeros_like(base),method='SLSQP',bounds=bounds,options={'maxiter':100,'ftol':1e-13,'disp':False})
x=base+scale*res.x; zd=x[-1]; val,left,middle,m=ratios(x[:-1],zd)
out={'success':bool(res.success),'message':str(res.message),'surrogate_lower':val,'zd':zd,'left':left,'middle':middle,'metrics':m[:6],'correction_margin':correction_margin(x[:-1]),'x':x.tolist(),'strategy':a.strategy,'seed':a.seed,'elapsed_s':time.time()-t}
Path(a.out).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='x'}))
