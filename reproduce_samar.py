#!/usr/bin/env python3
"""Reproduce the strengthened Samar certificate and Lean kernel check."""
from pathlib import Path
from fractions import Fraction as F
import subprocess,sys,time,json
ROOT=Path(__file__).resolve().parent
LOG=ROOT/'verification/samar_reproduction.log'
steps=[
 ('scalar',[sys.executable,'tools/verify_samar_scalar.py'],ROOT),
 ('lean',['lake','build','Erdos36LowerBound','Solution'],ROOT/'samar_lean'),
]
start=time.time();out=[]
for name,cmd,cwd in steps:
 t=time.time();p=subprocess.run(cmd,cwd=cwd,text=True,encoding='utf-8',errors='replace',capture_output=True,timeout=1200)
 out += [f'== {name} ==',(p.stdout or ''),(p.stderr or ''),f'returncode {p.returncode}',f'seconds {time.time()-t:.3f}','']
 if p.returncode!=0:
  LOG.write_text('\n'.join(out),encoding='utf-8');raise SystemExit(f'{name} failed')
# Axiom audit through Lean stdin.
code='import Solution\n#print axioms minOverlap_lower_bound\n#print axioms Erdos36.erdos_36_lower_liminf\n#print axioms Erdos36.erdos_36.variants.lower\n#print axioms Erdos36.erdos_36_lower_exists\n'
p=subprocess.run(['lake','env','lean','--stdin'],cwd=ROOT/'samar_lean',input=code,text=True,encoding='utf-8',errors='replace',capture_output=True,timeout=300)
out += ['== axioms ==',(p.stdout or ''),(p.stderr or ''),f'returncode {p.returncode}','']
if p.returncode!=0 or 'sorryAx' in p.stdout or 'native_decide' in p.stdout:
 LOG.write_text('\n'.join(out),encoding='utf-8');raise SystemExit('axiom audit failed')
assert F(12555418894499731,32985348806070000)>F(38063623,100000000)
out += ['CERTIFIED_LOWER 12555418894499731/32985348806070000','SAMAR_REPRODUCTION_PASS True',f'total_seconds {time.time()-start:.3f}']
LOG.write_text('\n'.join(out),encoding='utf-8')
print('\n'.join(out[-4:]))
