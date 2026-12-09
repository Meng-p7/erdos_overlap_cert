#!/usr/bin/env python3
"""Full Leaf0 affine LP with eigenvalue cutting planes for PSD certification."""
from pathlib import Path
import importlib.util,time,json
import numpy as np
import cvxpy as cp
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('fp',ROOT/'tools/leaf0_full_param_lp.py');fp=importlib.util.module_from_spec(spec);spec.loader.exec_module(fp)

def main():
    lm.DATA=Path('C:/Users/rain/AppData/Local/Temp/Leaf0Data.before_full_param.lean');sp,groups,meta,vars,cost,mats=lm.build();names,idx,pvals=fp.param_layout(sp);nparams=len(pvals);fp.self_test_coeffs(sp,idx);xcur=np.array([v[3]['wq'] for v in vars],dtype=object);gcost=np.zeros(32)
    for i,v in enumerate(vars):gcost[v[0]]+=int(cost[i])*int(xcur[i])
    pscale=np.array([max(abs(int(v)),1) for v in pvals],dtype=float);gmats={}
    for parity,(dim,coeff,const) in mats.items():
        gc=[{} for _ in range(dim*dim)]
        for e,d in enumerate(coeff):
            for k,v in d.items():gc[e][vars[k][0]]=gc[e].get(vars[k][0],0)+int(v)*int(xcur[k])
        pc=fp.base_coeffs(sp,parity=='e',dim,idx);rr=[];cc=[];vv=[]
        for e,d in enumerate(pc):
            for k,v in d.items():rr.append(e);cc.append(k);vv.append(float(v)*pscale[k])
        P=coo_matrix((vv,(rr,cc)),shape=(dim*dim,nparams)).tocsr();rr=[];cc=[];vv=[]
        for e,d in enumerate(gc):
            for k,v in d.items():rr.append(e);cc.append(k);vv.append(float(v)/lm.Q2)
        G=coo_matrix((vv,(rr,cc)),shape=(dim*dim,32)).tocsr();M0=np.array([float(lm.base_entry(sp,parity=='e',i,j)) for i in range(dim) for j in range(dim)]);gmats[parity]=(dim,P,G,M0)
    up=cp.Variable(nparams);ug=cp.Variable(32);uth=cp.Variable();ev=cp.Variable(sp['n']//2+1);theta_scale=max(abs(sp['thetaNat']),1);theta=sp['thetaNat']+theta_scale*uth;cons=[up>=-0.01,up<=0.01,ug>=-0.001,ug<=0.001,uth>=-0.01,uth<=0.01,ev>=0]
    for k,name in enumerate(names):
        if name in ('mu','lam','nu','t'):
            off=idx[name]
            for j,val in enumerate(sp[name]):
                if name=='lam':cons.append(up[off+j]==0)
                elif val>0:cons.append(up[off+j]>=-float(val)/pscale[off+j])
                elif val<0:cons.append(up[off+j]<=-float(val)/pscale[off+j])
                else:cons.append(up[off+j]==0)
    n=sp['n'];h=n//2;imu=idx['mu'];it=idx['t'];dmu=lambda d:pscale[imu+n+d]*up[imu+n+d]-pscale[imu+n-d]*up[imu+n-d];dt=lambda i:pscale[it+i]*up[it+i]
    cons.append(dt(0)==dmu(n)+2*sum(dmu(k+1) for k in range(n-1)))
    for i in range(h-1):cons.append(dt(i+1)-dt(i)+dmu(i+1)+dmu(i)+dmu(n-i)+dmu(n-i-1)==0)
    for j,xq in sp['xLags']:
        cons.append(pscale[imu+n+j]*up[imu+n+j]>=xq-sp['mu'][n+j]);cons.append(pscale[imu+n-j]*up[imu+n-j]>=xq-sp['mu'][n-j])
    twoNpos_expr=sum((1 if k in (0,2*n) else 2)*(sp['mu'][k]+pscale[imu+k]*up[imu+k]) for k in range(2*n+1) if sp['mu'][k]>0);cons.append(twoNpos_expr-4*sum(x for j,x in sp['xLags'])>=1)
    for k in range(h+1):cons.append(ev[k]>=theta-sp['lam'][k])
    mu0=sp['mu'][n];sum6jX=sum(6*j*x for j,x in sp['xLags'])
    if mu0<0:cons.append(n*theta-2*(mu0+pscale[imu+n]*up[imu+n])-2*sum6jX>=0)
    else:cons.append(n*theta-2*sum6jX>=0)
    target=6508745688474703242451/17099604697630464000000;m=cp.Variable();mu=sp['mu'];sumX=sum(x for j,x in sp['xLags']);twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,mu[k]) for k in range(2*n+1));twoDenom=twoNpos-4*sumX
    for p,q in [(sp['hLoNum'],sp['hLoDen']),(sp['hHiNum'],sp['hHiDen'])]:
        B0=fp.scalar_B(sp,sp['cutCost6'],p,q);A0=24*n*n*q*q*twoDenom;bcoef=np.zeros(nparams);acoef=np.zeros(nparams)
        for k in range(nparams):
            if k<len(names):name=names[k];sp2=dict(sp);sp2[name]=int(sp[name])+1
            else:
                name=next(nm for nm in ['mu','lam','nu','t'] if idx[nm]<=k<idx[nm]+len(sp[nm]));j=k-idx[name];sp2=dict(sp);arr=list(sp[name]);arr[j]=int(arr[j])+1;sp2[name]=arr
            bcoef[k]=float(fp.scalar_B(sp2,sp['cutCost6'],p,q)-B0)*pscale[k]
        for k,val in enumerate(mu):
            if val>0:acoef[idx['mu']+k]=24*n*n*q*q*(1 if k in (0,2*n) else 2)*pscale[idx['mu']+k]
        bcoef=np.r_[bcoef,[-2*n*n*q*q*float(gcost[g]) for g in range(32)]];acoef=np.r_[acoef,np.zeros(32)];scale=max(abs(B0),abs(A0*target),np.max(np.abs(bcoef)),1.0);threeEth0=2*max(0,sp['thetaNat']-sp['lam'][0])+6*sum(max(0,sp['thetaNat']-sp['lam'][k+1]) for k in range(h-1))+3*max(0,sp['thetaNat']-sp['lam'][h]);weighted_e=2*ev[0]+6*cp.sum(ev[1:h])+3*ev[h]
        cons.append((B0-target*A0+bcoef@cp.hstack([up,ug])-target*acoef@cp.hstack([up,ug])-4*n*n*q*q*(weighted_e-threeEth0))/scale>=m)
    cuts=[];eigmargin=1e10
    for outer in range(80):
        prob=cp.Problem(cp.Maximize(m),cons+cuts);ts=time.time()
        try:prob.solve(solver='HIGHS',verbose=False)
        except Exception as ex:print('SOLVE_EXC',ex,flush=True);return
        print('ITER',outer,'status',prob.status,'margin',prob.value,'cuts',len(cuts),'solve_s',time.time()-ts,flush=True)
        if up.value is None:return
        worst=1e300;added=0
        for p,(dim,P,G,M0) in gmats.items():
            M=(M0+P@up.value+G@ug.value).reshape(dim,dim);evl,evec=np.linalg.eigh(M);worst=min(worst,float(evl[0]))
            for k in np.where(evl<eigmargin)[0][:12]:
                v=evec[:,k];const=float(v@M0.reshape(dim,dim)@v);coef=np.r_[np.array([float(v@P[:,j].reshape(dim,dim)@v) for j in range(nparams)]),np.array([float(v@G[:,j].reshape(dim,dim)@v) for j in range(32)])];sc=max(abs(const),float(np.max(np.abs(coef))),1.0);cuts.append((coef@cp.hstack([up,ug])+const-eigmargin)/sc>=0);added+=1
        print('WORST_EIG',worst,'ADDED',added,flush=True)
        if worst>=eigmargin*0.999:
            pv=pvals+np.array(up.value).ravel()*pscale;gv=np.array(ug.value).ravel()+1;out={'status':prob.status,'margin':prob.value,'param_values':[int(round(v)) for v in pv],'group_scales':gv.tolist(),'thetaNat':int(round(theta.value)),'worst_eig':worst};(ROOT/'state/leaf0_full_eigcut_candidate.json').write_text(json.dumps(out,indent=2)+'\n');print('WROTE',flush=True);return
        if added==0:print('NO_CUTS');return
    print('FAILED')

if __name__=='__main__':main()
