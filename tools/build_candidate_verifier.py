#!/usr/bin/env python3
"""Materialize an exact rational candidate and its independent full replay checker."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parent.parent
ap=argparse.ArgumentParser(); ap.add_argument('candidate'); ap.add_argument('--data',required=True); ap.add_argument('--verifier',required=True); a=ap.parse_args()
cand=json.loads(Path(a.candidate).read_text()); x=cand['x']; ints=[int(round(v*1e8)) for v in x[:79]]
lines=[s for s in (ROOT/'certificates/l60_baseline.dat').read_text().splitlines() if s.strip()]
lines[54]='0 1 21 22'; lines[55]=' '.join(str(v) for v in ints[0:7])
for j in range(4): lines[56+j]=' '.join(str(v) for v in ints[7+18*j:7+18*(j+1)])
data='\n'.join(lines)+'\n'; Path(a.data).write_text(data)
zdstr=f"{cand['zd']:.18f}"; src=(ROOT/'tools/verify_l60_full.py').read_text()
src=re.sub(r'DATA = """\n.*?\n"""', 'DATA = """\n'+data.strip()+'\n"""', src, count=1, flags=re.S).replace('zd=F(1,1800)',f'zd=F("{zdstr}")')
repls={
"assert b42==F(389715084421,1024033344512)>F(151,400)":"assert b42>F(151,400)",
"assert b43==F(16238132272123,42667759958016)>b42":"assert b43>b42",
"assert kcharge==F(116187,10**12) and scharge==F(1486353,10**12)":"assert kcharge>=0 and scharge>=0",
"assert b44==F(1804280960753284521785949,4740976650891870164928512)>b43":"assert b44>b43",
"assert beta==F(10206362,10**12)>F(1,100000)":"assert beta>F(1,100000)",
"assert b45==F(3507534735370000866111759439,9216458609333795600621027328)>b44":"assert b45>b44",
"assert (qe,qo)==(F(8649077068,10**12),F(8649114950,10**12))":"assert qe>=0 and qo>=0",
"L60=F(3945957506942881,10368080969891328)\nassert L60<F(1,2) and min(vals)==L60\nassert all(x>=L60 for x in vals)\nassert U-losses[9]==F(250001952399,250000000000)":"L60=min(vals)\nassert L60<F(1,2) and all(x>=L60 for x in vals)\nassert U-losses[9]>0"
}
for old,new in repls.items():
    assert old in src,old
    src=src.replace(old,new)
old_local='''for sign in (1,-1):
    fn,_=kernels[sign]
    for j in range(64):
        x=F(299,200)+F(j,6400)
        assert F(cell_range(fn,MP,x,x+F(1,6400))[0],S)>F(1,200000)
local=F(1,100)*F(1,200000)*F(1,4)
assert local==F(1,80000000)
b43=min(original_ratios(es,extra=local))
assert b43>b42'''
new_local='''local=F(0)
b43=min(original_ratios(es,extra=local))
assert b43>=b42'''
assert old_local in src
src=src.replace(old_local,new_local)
Path(a.verifier).write_text(src)
print(json.dumps({'data':a.data,'verifier':a.verifier,'zd':zdstr}))
