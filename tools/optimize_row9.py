#!/usr/bin/env python3
"""Local surrogate optimization of the binding L60 row-9 certificate."""
from pathlib import Path
import json,time
import numpy as np
from scipy.optimize import minimize
from search_l60 import x0,ratios,metrics,correction_margin
ROOT=Path(__file__).resolve().parent.parent
# variables are row-9 coefficients plus zd; scale finite differences by coefficient magnitude
base=np.r_[x0,1/1800]
scale=np.r_[np.maximum(np.abs(x0),1e-4),1/1800]
def obj(y):
    x=base+scale*y; zd=x[-1]
    if np.any(x[7:25]<=0) or x[1]<0 or x[2]<0 or zd<0 or zd>0.02: return 1e3+np.sum(np.minimum(x[7:25],0)**2)
    try:
        U=metrics(x[:-1])[0]
        penalty=1e5*max(0.0,0.9998-U)**2
        cm=correction_margin(x[:-1])
        penalty+=1e4*max(0.0,1e-5-cm)**2
        return -ratios(x[:-1],zd)[0]+penalty
    except Exception: return 1e3
bounds=[]
for i,v in enumerate(base):
    if 7<=i<25: bounds.append(((1e-10-v)/scale[i],None))
    elif i in (1,2): bounds.append(((0-v)/scale[i],None))
    elif i==79: bounds.append(((0-v)/scale[i],(0.02-v)/scale[i]))
    else: bounds.append(((-max(10*abs(v),1e-3)-v)/scale[i],(max(10*abs(v),1e-3)-v)/scale[i]))
start=time.time(); res=minimize(obj,np.zeros_like(base),method='SLSQP',bounds=bounds,options={'maxiter':120,'ftol':1e-13,'disp':True})
x=base+scale*res.x; zd=x[-1]; val,left,middle,m=ratios(x[:-1],zd)
out={'success':bool(res.success),'message':str(res.message),'surrogate_lower':val,'zd':zd,'left':left,'middle':middle,'metrics':m[:6],'x':x.tolist(),'elapsed_s':time.time()-start}
(ROOT/'state'/'row9_candidate.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='x'},indent=2))
