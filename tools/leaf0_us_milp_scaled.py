#!/usr/bin/env python3
"""Scaled integer row-generation MILP for Leaf0 uS metadata."""
from pathlib import Path
import importlib.util,json,time
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('rs',ROOT/'tools/leaf0_resynthesize_us.py');rs=importlib.util.module_from_spec(spec);spec.loader.exec_module(rs)

def main():
    lm.DATA=Path('C:/Users/rain/AppData/Local/Temp/Leaf0Data.before_full_param.lean');sp,groups,meta,vars,cost,mats=lm.build();cand=json.loads((ROOT/'state/leaf0_integer_candidate.json').read_text());spn,vals,newwq,newcost,Ms=rs.build_new(sp,meta,vars,cost,mats,cand);old_u=np.array([v for p in ('o','e') for g in range(16) for v in meta[p]['us'][g]],dtype=object);offs={'o':0,'e':sum(len(x) for x in meta['o']['us'])};S=meta['S'];KB=lm.KB;Q2=lm.Q2;nu=len(old_u);limbCap=0x20000000000;dims=[meta['o']['dim'] if k<offs['e'] else meta['e']['dim'] for k in range(nu)];UNIT=10**6
    data={};allrows=[]
    for p,M in Ms.items():
        dim=len(M);pf=meta[p]['pf'];pr=meta[p]['pr'];us=meta[p]['us'];dKB2=meta[p]['dKB2'];shift=meta[p]['shiftMid'];base=offs[p];E0=np.zeros((dim,dim))
        for i in range(dim):
            for j in range(dim):
                U=(pf[i//16][i%16]*pr[j//16][j%16]//shift)%lm.BASE_SLOT;E0[i,j]=float(Q2*M[i][j]+S*KB*(us[i//16][i%16]+us[j//16][j%16])-S*(U+dKB2))
        data[p]=(dim,base,E0)
        for i in range(dim):allrows.append((float(E0[i,i]-sum(abs(E0[i,j]) for j in range(dim) if j!=i)),p,i))
    allrows.sort();included={(p,i) for _,p,i in allrows[:10]};cstep=float(S*KB*UNIT)
    for it in range(60):
        row_list=sorted(included);nt=sum(data[p][0]-1 for p,i in row_list);nv=nu+nt;rr=[];cc=[];vv=[];ub=[];r=0;ti=nu
        def add(d,b):
            nonlocal r
            sc=max([abs(b)]+[abs(v) for v in d.values()]+[1.0])
            for k,v in d.items():
                if v:rr.append(r);cc.append(k);vv.append(v/sc)
            ub.append(b/sc);r+=1
        for p,i in row_list:
            dim,base,E0=data[p];off=[j for j in range(dim) if j!=i];scales=[max(abs(float(E0[i,j])),cstep*1000,1.0) for j in off];si=max(abs(float(E0[i,i])),2*cstep*1000,float(sum(scales)),1.0);tmap={}
            for j,sc in zip(off,scales):tmap[j]=(ti,sc);ti+=1
            for j,sc in zip(off,scales):
                d={base+i:cstep/sc,base+j:cstep/sc,tmap[j][0]:-1};add(d,-float(E0[i,j])/sc)
                d={base+i:-cstep/sc,base+j:-cstep/sc,tmap[j][0]:-1};add(d,float(E0[i,j])/sc)
            d={base+i:-2*cstep/si}
            for j,(t,sc) in tmap.items():d[t]=sc/si
            margin=1e30;add(d,(float(E0[i,i])-margin)/si)
        A=coo_matrix((vv,(rr,cc)),shape=(r,nv)).tocsr();obj=np.zeros(nv);integrality=np.zeros(nv);lb=np.r_[np.ceil(-np.array(old_u,dtype=float)/UNIT),np.zeros(nt)];upper=np.r_[np.floor(np.array([dims[k]*limbCap-old_u[k] for k in range(nu)],dtype=float)/UNIT),np.full(nt,np.inf)];ts=time.time();res=milp(obj,integrality=integrality,bounds=Bounds(lb,upper),constraints=LinearConstraint(A,-np.inf,np.array(ub)),options={'time_limit':240,'disp':False})
        print('ITER',it,'rows',len(row_list),'success',res.success,'msg',res.message,'solve_s',time.time()-ts,flush=True)
        if res.x is None:return
        delta=np.rint(res.x[:nu]).astype(object)*UNIT;u=old_u+delta;sl=[]
        for p,(dim,base,E0) in data.items():
            for i in range(dim):
                e=[E0[i,j]+float(S*KB)*(delta[base+i]+delta[base+j]) for j in range(dim)];sl.append((e[i]-sum(abs(e[j]) for j in range(dim) if j!=i),p,i))
        sl.sort();viol=[q for q in sl if q[0]<-1e-6];print('VIOL',len(viol),'worst',sl[:3],flush=True)
        if not viol:
            out={'old_u':[int(x) for x in old_u],'new_u':[int(x) for x in u],'delta':[int(x) for x in delta]};(ROOT/'state/leaf0_us_candidate.json').write_text(json.dumps(out,indent=2)+'\n');print('WROTE',flush=True);return
        old=len(included);newviol=[q for q in viol if (q[1],q[2]) not in included];included|={(p,int(i)) for _,p,i in newviol[:20]}
        if len(included)==old:print('NO_NEW');return
    print('FAILED')

if __name__=='__main__':main()
