#!/usr/bin/env python3
"""Persistent adaptive branch-and-bound/dual-search driver for unattended runs."""
from pathlib import Path
from fractions import Fraction as F
import argparse,json,pickle,subprocess,sys,time,traceback,os
ROOT=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(); ap.add_argument('--iterations',type=int,default=12); ap.add_argument('--max-seconds',type=int,default=1800); ap.add_argument('--seed',type=int,default=20261208); a=ap.parse_args()
TARGET=F('0.38058706508965855'); STATE=ROOT/'state/bnb_state.pkl'; LOG=ROOT/'run_log.jsonl'; FAIL=ROOT/'failure_ledger.jsonl'
def atomic_json(path,obj):
    tmp=path.with_suffix(path.suffix+'.tmp'); tmp.write_text(json.dumps(obj,indent=2)+'\n'); os.replace(tmp,path)
def append(path,obj):
    with path.open('a',encoding='utf-8') as f: f.write(json.dumps(obj,ensure_ascii=False)+'\n'); f.flush()
def run(cmd,timeout=280):
    t=time.time(); p=subprocess.run(cmd,cwd=ROOT,text=True,capture_output=True,timeout=timeout); return p,time.time()-t
if STATE.exists():
    st=pickle.loads(STATE.read_bytes())
else:
    best=json.loads((ROOT/'best_certificate.json').read_text()); st={'best_exact':best['exact_lower'],'best_candidate':'state/best_candidate.json','best_data':'certificates/best_l60.dat','iteration':0,'stagnation':{},'history':[]}
atomic_json(ROOT/'state/bnb_state.json',st)
start=time.time()
while st['iteration']<a.iterations and time.time()-start<a.max_seconds:
    it=st['iteration']; strategy=it%3; stag=st['stagnation'].get(str(strategy),0); seed=a.seed+it
    work=ROOT/'work'/f'round_{it:04d}'; work.mkdir(parents=True,exist_ok=True)
    rec={'iteration':it,'strategy':strategy,'seed':seed,'started':time.time()}; append(LOG,rec)
    try:
        cand=work/'candidate.json'; p,dt=run([sys.executable,'tools/optimize_round.py','--init',st['best_candidate'],'--out',str(cand),'--strategy',str(strategy),'--seed',str(seed)])
        (work/'optimizer.stdout').write_text(p.stdout); (work/'optimizer.stderr').write_text(p.stderr)
        if p.returncode!=0: raise RuntimeError('optimizer failed')
        data=work/'candidate.dat'; ver=work/'verify.py'
        p,dt2=run([sys.executable,'tools/build_candidate_verifier.py',str(cand),'--data',str(data),'--verifier',str(ver)])
        if p.returncode!=0: raise RuntimeError('materialization failed')
        p,dt3=run([sys.executable,str(ver)],timeout=280); (work/'verifier.stdout').write_text(p.stdout); (work/'verifier.stderr').write_text(p.stderr)
        if p.returncode!=0: raise RuntimeError('exact verifier rejected candidate')
        exact=None
        for line in p.stdout.splitlines():
            if line.startswith('L60 '): exact=line.split(' ',1)[1]
        if exact is None: raise RuntimeError('missing exact L60')
        val=F(exact); best=F(st['best_exact']); improved=val>best
        rec.update({'exact':exact,'decimal':float(val),'improved':improved,'optimizer_s':dt,'verifier_s':dt3,'finished':time.time()}); append(LOG,rec)
        if improved:
            st['best_exact']=exact; st['best_candidate']=str(cand.relative_to(ROOT)); st['best_data']=str(data.relative_to(ROOT)); st['stagnation'][str(strategy)]=0
            atomic_json(ROOT/'best_certificate.json',{'certificate_id':f'l60-row9-round-{it}','format':'l60-exact-rational-v1','data_file':st['best_data'],'exact_lower':exact,'decimal_lower':float(val),'target':str(TARGET),'verifier':str(ver.relative_to(ROOT)),'verdict':'PASS','novel':True})
        else:
            st['stagnation'][str(strategy)]=stag+1
            if st['stagnation'][str(strategy)]>=3:
                append(FAIL,{'timestamp':time.strftime('%Y-%m-%dT%H:%M:%S'),'stage':'overnight-search','direction':f'strategy-{strategy}','claim':'strategy improves certified lower bound','status':'saturated','counterexample':f'three consecutive non-improvements; best={st["best_exact"]}','root_cause':'local surrogate optimum or exact error erosion','next_action':'switch strategy and perturb basin'})
                st['stagnation'][str(strategy)]=0
        st['iteration']=it+1; st['history'].append(rec); STATE.write_bytes(pickle.dumps(st)); atomic_json(ROOT/'state/bnb_state.json',st)
    except Exception as e:
        rec.update({'error':repr(e),'traceback':traceback.format_exc(),'finished':time.time()}); append(LOG,rec)
        append(FAIL,{'timestamp':time.strftime('%Y-%m-%dT%H:%M:%S'),'stage':'overnight-search','direction':f'strategy-{strategy}','claim':'round completes','status':'blocked','counterexample':repr(e),'root_cause':'runtime or verifier rejection','next_action':'inspect round artifacts and resume'})
        st['iteration']=it+1; st['history'].append(rec); STATE.write_bytes(pickle.dumps(st)); atomic_json(ROOT/'state/bnb_state.json',st)
print(json.dumps({'iterations':st['iteration'],'best_exact':st['best_exact'],'best_decimal':float(F(st['best_exact'])),'elapsed_s':time.time()-start}))
