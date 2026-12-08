#!/usr/bin/env python3
"""Bidirectional and adversarial self-test for the trusted kernel."""
from fractions import Fraction as F
from pathlib import Path
import hashlib, json, subprocess, sys, tempfile, time
ROOT=Path(__file__).resolve().parent
K=ROOT/"trusted_kernel.py"

def run(*args, ok=True):
    t=time.monotonic(); p=subprocess.run([sys.executable,str(K),*map(str,args)],cwd=ROOT,text=True,capture_output=True,timeout=280)
    dt=time.monotonic()-t
    if ok and p.returncode!=0: raise SystemExit(f"unexpected rejection: {p.stdout}{p.stderr}")
    if not ok and p.returncode==0: raise SystemExit("unexpected acceptance of negative test")
    return p,dt

def field(stdout,key):
    for line in stdout.splitlines():
        if line.startswith(key+" "): return line.split(" ",1)[1]
    raise SystemExit(f"missing {key}")

def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()

print("== trusted kernel bidirectional self-test ==")
print("kernel_lines",len(K.read_text(encoding="utf-8").splitlines()))
print("kernel_sha256",sha(K))
print("baseline_sha256",sha(ROOT/"certificates/l60_baseline.dat"))
p,dt=run("lower",ROOT/"certificates/l60_baseline.dat")
b=F(field(p.stdout,"BASELINE_EXACT")); print("baseline_exact",b); print("baseline_float",field(p.stdout,"BASELINE_FLOAT")); print("baseline_seconds",f"{dt:.3f}")
assert b>F(3,8)
results=[]
for name in ("constant_half","haugland_51_exact"):
    path=ROOT/"fixtures"/f"{name}.json"; p,dt=run("upper",path); s=F(field(p.stdout,"STEP_SUP_EXACT"))
    print(f"{name}_exact",s); print(f"{name}_float",field(p.stdout,"STEP_SUP_FLOAT")); print(f"{name}_seconds",f"{dt:.3f}")
    assert b<s, "lower operator estimate is not strictly below the constructed supremum"
    results.append((name,s))
assert results[0][1]==F(1,2)
assert F(3809,10000)<results[1][1]<F(38093,100000)
print("direction_checks PASS constant_half PASS haugland_51_exact PASS")
with tempfile.TemporaryDirectory() as td:
    td=Path(td); bad=td/"bad_mass.json"; bad.write_text(json.dumps({"values":["1/4","1/4"]}))
    p,_=run("upper",bad,ok=False); print("negative_bad_mass REJECTED",p.returncode)
    raw=(ROOT/"certificates/l60_baseline.dat").read_text(encoding="utf-8").splitlines()
    raw[1]=raw[1].replace("401635816","-401635816",1); tam=td/"tampered.dat"; tam.write_text("\n".join(raw)+"\n")
    p,_=run("lower",tam,ok=False); print("negative_tampered_certificate REJECTED",p.returncode)
print("ALL_SELF_TESTS_PASS True")
