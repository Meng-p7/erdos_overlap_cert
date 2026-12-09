#!/usr/bin/env python3
"""Exact rational audit of a Leaf0 full-parameter LP candidate."""
from pathlib import Path
import importlib.util,json
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('fp',ROOT/'tools/leaf0_full_param_lp.py');fp=importlib.util.module_from_spec(spec);spec.loader.exec_module(fp)

def main():
    sp,groups,meta,vars,cost,mats=lm.build();cand=json.loads((ROOT/'state/leaf0_full_param_candidate.json').read_text());names,idx,pvals=fp.param_layout(sp);vals=cand['param_values'];spn=dict(sp)
    for name in names[:5]:spn[name]=vals[idx[name]]
    for name in ['mu','lam','nu','t']:spn[name]=vals[idx[name]:idx[name]+len(sp[name])]
    n=spn['n'];h=n//2;mu=spn['mu'];gm=lambda i:mu[i] if 0<=i<len(mu) else 0;dmu=lambda d:gm(n+d)-gm(n-d)
    t=[dmu(n)+2*sum(dmu(k+1) for k in range(n-1))]
    for i in range(h-1):t.append(t[-1]-(dmu(i+1)+dmu(i)+dmu(n-i)+dmu(n-i-1)))
    spn['t']=t;vals[idx['t']:idx['t']+len(t)]=t
    D=10**9;gn=[int(round((x-1)*D))+D for x in cand['group_scales']];newcost=F(sum(int(cost[i])*int(v[3]['wq'])*gn[v[0]] for i,v in enumerate(vars)),D)
    report={'old_cost':sp['cutCost6'],'new_cost':str(newcost),'cost_reduction':str(sp['cutCost6']-newcost),'param_deltas':{k:spn[k]-sp[k] for k in names[:5]},'t_recurrence':True,'lag_feasible':all(x<=gm(n+j) and x<=gm(n-j) for j,x in spn['xLags']),'psd':{}}
    for parity,(dim,coeff,const) in mats.items():
        pc=fp.base_coeffs(spn,parity=='e',dim,idx);pc0=fp.base_coeffs(sp,parity=='e',dim,idx);cur=[]
        for i in range(dim):
            row=[]
            for j in range(dim):
                base_delta=sum((pc[i*dim+j].get(k,0)-pc0[i*dim+j].get(k,0))*vals[k] for k in range(len(vals)))
                val=(int(const[i,j])+lm.Q2*base_delta)*D+sum(int(v)*int(vars[k][3]['wq'])*gn[vars[k][0]] for k,v in coeff[i*dim+j].items());row.append(val)
            cur.append(row)
        sl=[cur[i][i]-sum(abs(cur[i][j]) for j in range(dim) if j!=i) for i in range(dim)]
        report['psd'][parity]={'min_slack':str(F(min(sl),D)),'min_slack_float':float(F(min(sl),D)),'negative_rows':sum(x<=0 for x in sl),'worst_rows':sorted(enumerate(sl),key=lambda z:z[1])[:5]}
    sumX=sum(x for j,x in spn['xLags']);twoNpos=sum((1 if k in (0,2*n) else 2)*max(0,mu[k]) for k in range(2*n+1));twoDenom=twoNpos-4*sumX;ceil=[]
    for p,q in [(spn['hLoNum'],spn['hLoDen']),(spn['hHiNum'],spn['hHiDen'])]:
        B=fp.scalar_B(spn,newcost,p,q);A=24*n*n*q*q*twoDenom;ceil.append(F(B,A))
    report['ceilings']=[str(x) for x in ceil];report['best_ceiling']=str(min(ceil));report['best_ceiling_float']=float(min(ceil));report['improvement']=str(min(ceil)-F(12555418894499731,32985348806070000));report['improvement_float']=float(min(ceil)-F(12555418894499731,32985348806070000))
    (ROOT/'state/leaf0_full_param_audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

if __name__=='__main__':main()
