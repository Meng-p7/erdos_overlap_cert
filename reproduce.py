#!/usr/bin/env python3
"""One-command reproduction of the certified result and Lean build."""
from pathlib import Path
from fractions import Fraction as F
import json,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
LOG=ROOT/'verification/reproduction.log'
steps=[
    ('final_exact_replay',[sys.executable,'tools/verify_l60_candidate.py'],ROOT),
    ('g0_self_test',[sys.executable,'self_test.py'],ROOT),
    ('lean_build',['lake','build'],ROOT/'lean_proof'),
]
start=time.time(); lines=[]
for name,cmd,cwd in steps:
    t=time.time(); p=subprocess.run(cmd,cwd=cwd,text=True,capture_output=True,timeout=280)
    lines += [f'== {name} ==',p.stdout,p.stderr,f'returncode {p.returncode}',f'seconds {time.time()-t:.3f}','']
    if p.returncode!=0:
        LOG.write_text('\n'.join(lines),encoding='utf-8'); raise SystemExit(f'{name} failed')
d=json.loads((ROOT/'final_certificate.json').read_text(encoding='utf-8'))
assert F(d['exact_lower'])>F('0.38058706508965855')
lines += [f"certified_lower {d['exact_lower']}",'REPRODUCTION_PASS True',f'total_seconds {time.time()-start:.3f}']
LOG.write_text('\n'.join(lines),encoding='utf-8')
print('\n'.join(lines[-4:]))
