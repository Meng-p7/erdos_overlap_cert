#!/usr/bin/env python3
"""Row-generation LP to resynthesize Leaf0 uS metadata for the exact new matrix."""
from pathlib import Path
import importlib.util,json,time,os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('rs',ROOT/'tools/leaf0_resynthesize_us.py');rs=importlib.util.module_from_spec(spec);spec.loader.exec_module(rs)

def main():
    if os.getenv('ORIGINAL_META'):lm.DATA=Path('C:/Users/rain/AppData/Local/Temp/Leaf0Data.before_full_param.lean')
    sp,groups,meta,vars,cost,mats=lm.build();cand=json.loads((ROOT/'state/leaf0_integer_candidate.json').read_text());spn,vals,newwq,newcost,Ms=rs.build_new(sp,meta,vars,cost,mats,cand)
    old_u=np.array([v for p in ('o','e') for g in range(16) for v in meta[p]['us'][g]],dtype=object);scale=np.array([max(abs(int(v)),1) for v in old_u],dtype=float);offs={'o':0,'e':sum(len(x) for x in meta['o']['us'])};S=meta['S'];KB=lm.KB;Q2=lm.Q2
    data={}
    for p,M in Ms.items():
        dim=len(M);pf=meta[p]['pf'];pr=meta[p]['pr'];us=meta[p]['us'];dKB2=meta[p]['dKB2'];shift=meta[p]['shiftMid'];base=offs[p];E0=np.zeros((dim,dim))
        for i in range(dim):
            for j in range(dim):
                U=(pf[i//16][i%16]*pr[j//16][j%16]//shift)%lm.BASE_SLOT
                E0[i,j]=float(Q2*M[i][j]+S*KB*(us[i//16][i%16]+us[j//16][j%16])-S*(U+dKB2))
        data[p]=(dim,base,E0)
    allrows=[]
    for p,(dim,base,E0) in data.items():
        for i in range(dim):allrows.append((float(E0[i,i]-sum(abs(E0[i,j]) for j in range(dim) if j!=i)),p,i))
    allrows.sort();included={(p,i) for _,p,i in allrows[:10]};nu=len(old_u)
    for it in range(80):
        row_list=sorted(included);nt=sum(data[p][0]-1 for p,i in row_list);nv=nu+nt;rr=[];cc=[];vv=[];rhs=[];r=0;ti=nu;t0=[]
        def add(d,b):
            nonlocal r
            sc=max([abs(b)]+[abs(v) for v in d.values()]+[1.0])
            for k,v in d.items():
                if v:rr.append(r);cc.append(k);vv.append(v/sc)
            rhs.append(b/sc);r+=1
        for p,i in row_list:
            dim,base,E0=data[p];off=np.array([j for j in range(dim) if j!=i]);scales=np.array([max(abs(float(E0[i,j])),float(S*KB*(scale[base+i]+scale[base+j])),1.0) for j in off]);si=max(abs(float(E0[i,i])),float(2*S*KB*scale[base+i]),float(np.sum(scales)),1.0);tmap={}
            for j in off:
                tmap[j]=(ti,scales[list(off).index(j)]);ti+=1;t0.append(abs(E0[i,j])/scales[list(off).index(j)])
            for k,j in enumerate(off):
                ui=base+i;uj=base+j;coef_i=float(S*KB*scale[ui])/scales[k];coef_j=float(S*KB*scale[uj])/scales[k]
                d={ui:coef_i,uj:coef_j,tmap[j][0]:-1};add(d,-E0[i,j]/scales[k])
                d={ui:-coef_i,uj:-coef_j,tmap[j][0]:-1};add(d,E0[i,j]/scales[k])
            d={base+i:-float(2*S*KB*scale[base+i])/si}
            for j,(t,sc) in tmap.items():d[t]=sc/si
            add(d,-E0[i,i]/si-1e40/si)
        A=coo_matrix((vv,(rr,cc)),shape=(r,nv)).tocsr();b=np.array(rhs);obj=np.zeros(nv);limbCap=0x20000000000;dims=[meta['o']['dim'] if k<offs['e'] else meta['e']['dim'] for k in range(nu)];bounds=[(-float(old_u[k])/scale[k],max(0.0,(dims[k]*limbCap-float(old_u[k]))/scale[k])) for k in range(nu)]+[(0,None)]*nt
        ts=time.time();res=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method='highs-ds',options={'time_limit':240,'disp':False,'primal_feasibility_tolerance':1e-12,'dual_feasibility_tolerance':1e-12})
        print('ITER',it,'rows',len(row_list),'success',res.success,'msg',res.message,'solve_s',time.time()-ts,flush=True)
        if not res.success:break
        du=res.x[:nu]
        (ROOT/'state/leaf0_us_raw.json').write_text(json.dumps({'du':du.tolist()},indent=2)+'\n')
        print('LP_MAX_VIOL',float(np.max(A@res.x-b)),flush=True);sl=[]
        for p,(dim,base,E0) in data.items():
            for i in range(dim):
                e=[E0[i,j]+S*KB*(scale[base+i]*du[base+i]+scale[base+j]*du[base+j]) for j in range(dim)]
                sl.append((e[i]-sum(abs(e[j]) for j in range(dim) if j!=i),p,i))
        sl.sort();viol=[q for q in sl if q[0]<-1e-6];print('VIOL',len(viol),'worst',sl[:3],flush=True)
        if viol and (viol[0][1],viol[0][2]) in included:
            pp=viol[0][1];ii=int(viol[0][2]);dim,base,E0=data[pp]
            k=row_list.index((pp,ii))
            start=sum(2*(data[p][0]-1)+1 for p,i in row_list[:k])
            toff=nu+sum(data[p][0]-1 for p,i in row_list[:k])
            tv=res.x[toff:toff+dim-1]
            off=np.array([j for j in range(dim) if j!=ii])
            scales=np.array([max(abs(float(E0[ii,j])),float(S*KB*(scale[base+ii]+scale[base+j])),1.0) for j in off]);si=max(abs(float(E0[ii,ii])),float(2*S*KB*scale[base+ii]),float(np.sum(scales)),1.0)
            ee=[float(E0[ii,j])+float(S*KB)*(float(scale[base+ii])*float(du[base+ii])+float(scale[base+j])*float(du[base+j])) for j in range(dim)]
            print('DEBUG',pp,ii,'slack',ee[ii]-sum(abs(ee[j]) for j in range(dim) if j!=ii),'t_viol',float(np.max(np.abs(np.array(ee)[off]/scales-tv))),'gersh_lhs',ee[ii]/si-np.sum(scales/si*tv),'rhs',-float(E0[ii,ii])/si-1e40/si,'lp_viol',float(np.max(A[start:start+2*(dim-1)+1]@res.x-b[start:start+2*(dim-1)+1])),flush=True)
            print('DEBUG_FIRST','A_t',float(A[start,toff]),'t0',float(res.x[toff]),'manual0',float(ee[off[0]]/scales[0]),'A_ui',float(A[start,base+ii]),'dui',float(du[base+ii]),'A_uj',float(A[start,base+int(off[0])]),'duj',float(du[base+int(off[0])]),'b',float(b[start]),flush=True)
        if not viol:
            delta=np.rint(du*scale).astype(object);newu=old_u+delta;out={'old_u':[int(x) for x in old_u],'new_u':[int(x) for x in newu],'delta':[int(x) for x in delta]};(ROOT/'state/leaf0_us_candidate.json').write_text(json.dumps(out,indent=2)+'\n');print('WROTE',flush=True);return
        old=len(included);newviol=[q for q in viol if (q[1],q[2]) not in included];included|={(p,i) for _,p,i in newviol[:20]}
        if len(included)==old:print('NO_NEW');break
    print('FAILED')

if __name__=='__main__':main()
