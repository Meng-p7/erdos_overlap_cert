#!/usr/bin/env python3
"""Resynthesize Leaf0 uS Gershgorin metadata for a new exact matrix."""
from pathlib import Path
import importlib.util,json,time
import numpy as np
import cvxpy as cp
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('fp',ROOT/'tools/leaf0_full_param_lp.py');fp=importlib.util.module_from_spec(spec);spec.loader.exec_module(fp)

def build_new(sp,meta,vars,cost,mats,cand):
    names,idx,pvals=fp.param_layout(sp);vals=cand['param_values'];spn=dict(sp);spn['thetaNat']=int(cand.get('thetaNat',sp['thetaNat']))
    for name in names[:5]:spn[name]=vals[idx[name]]
    for name in ['mu','lam','nu','t']:spn[name]=vals[idx[name]:idx[name]+len(sp[name])]
    n=spn['n'];h=n//2;mu=spn['mu'];gm=lambda i:mu[i] if 0<=i<len(mu) else 0;dmu=lambda d:gm(n+d)-gm(n-d);t=[dmu(n)+2*sum(dmu(k+1) for k in range(n-1))]
    for i in range(h-1):t.append(t[-1]-(dmu(i+1)+dmu(i)+dmu(n-i)+dmu(n-i-1)))
    spn['t']=t;vals[idx['t']:idx['t']+len(t)]=t;newwq=cand['new_wq'];newcost=sum(int(cost[i])*newwq[i] for i in range(len(vars)))
    Ms={}
    for parity,(dim,coeff,const) in mats.items():
        M=[]
        for i in range(dim):
            row=[]
            for j in range(dim):
                val=lm.base_entry(spn,parity=='e',i,j)+sum(int(v)*newwq[k] for k,v in coeff[i*dim+j].items())//lm.Q2
                row.append(val)
            M.append(row)
        Ms[parity]=M
    return spn,vals,newwq,newcost,Ms

def main():
    import os
    if os.getenv('ORIGINAL_META'):lm.DATA=Path('C:/Users/rain/AppData/Local/Temp/Leaf0Data.before_full_param.lean')
    sp,groups,meta,vars,cost,mats=lm.build();cand=json.loads((ROOT/'state/leaf0_integer_candidate.json').read_text());spn,vals,newwq,newcost,Ms=build_new(sp,meta,vars,cost,mats,cand);print('BUILT_NEW_MATRICES',flush=True)
    old_u=np.array([v for p in ('o','e') for g in range(16) for v in meta[p]['us'][g]],dtype=object);scale=np.array([max(abs(int(v)),1) for v in old_u],dtype=float);du=cp.Variable(len(old_u));cons=[du>=-0.5,du<=5.0]
    offs={'o':0,'e':sum(len(x) for x in meta['o']['us'])};S=meta['S'];KB=lm.KB;Q2=lm.Q2
    for parity,M in Ms.items():
        dim=len(M);pf=meta[parity]['pf'];pr=meta[parity]['pr'];us=meta[parity]['us'];dKB2=meta[parity]['dKB2'];shift=meta[parity]['shiftMid'];base=offs[parity]
        U=np.zeros((dim,dim),dtype=object)
        for i in range(dim):
            for j in range(dim):U[i,j]=(pf[i//16][i%16]*pr[j//16][j%16]//shift)%lm.BASE_SLOT
        E0=np.zeros((dim,dim),dtype=object)
        for i in range(dim):
            for j in range(dim):E0[i,j]=Q2*M[i][j]+S*KB*(us[i//16][i%16]+us[j//16][j%16])-S*(U[i,j]+dKB2)
        rr=[];cc=[];vv=[]
        for i in range(dim):
            for j in range(dim):
                rr.append(i*dim+j);cc.append(base+i);vv.append(float(S*KB*scale[base+i]))
                rr.append(i*dim+j);cc.append(base+j);vv.append(float(S*KB*scale[base+j]))
        Adu=coo_matrix((vv,(rr,cc)),shape=(dim*dim,len(old_u))).tocsr();delta=Adu@du;E0v=np.array([float(E0[i,j]) for i in range(dim) for j in range(dim)])
        for i in range(dim):
            off=np.array([j for j in range(dim) if j!=i]);sc=np.array([max(abs(float(E0[i,j])),float(S*KB*(scale[base+i]+scale[base+j])),1.0) for j in off]);si=max(abs(float(E0[i,i])),float(2*S*KB*scale[base+i]),float(np.sum(sc)),1.0);tv=cp.Variable(dim-1)
            cons.append(cp.abs(cp.multiply(1/sc,E0v[i*dim+off]+delta[i*dim+off]))<=tv)
            margin=1e40/si
            cons.append((E0v[i*dim+i]+delta[i*dim+i])/si-cp.sum(cp.multiply(sc/si,tv))>=margin)
    prob=cp.Problem(cp.Minimize(cp.sum_squares(du)),cons);ts=time.time()
    try:prob.solve(solver='CLARABEL',max_iter=500,tol_gap_abs=1e-9,tol_gap_rel=1e-9,tol_feas=1e-9,verbose=False)
    except Exception as ex:print('SOLVE_EXC',ex,flush=True);return
    print('STATUS',prob.status,'obj',prob.value,'solve_s',time.time()-ts,flush=True)
    if du.value is None:return
    delta=np.rint(np.array(du.value).ravel()*scale).astype(object);newu=old_u+delta;out={'status':prob.status,'old_u':[int(x) for x in old_u],'new_u':[int(x) for x in newu],'delta':[int(x) for x in delta]}
    (ROOT/'state/leaf0_us_candidate.json').write_text(json.dumps(out,indent=2)+'\n');print('WROTE state/leaf0_us_candidate.json',flush=True)

if __name__=='__main__':main()
