#!/usr/bin/env python3
"""Select the exact Samar scalar ceiling as the strengthened target."""
from pathlib import Path
from fractions import Fraction as F
import subprocess,sys
ROOT=Path(__file__).resolve().parent.parent
p=subprocess.run([sys.executable,str(ROOT/'tools/verify_samar_scalar.py')],capture_output=True,text=True,check=True)
ceil=None
for line in p.stdout.splitlines():
    if line.startswith('GLOBAL_SCALAR_CEILING '): ceil=F(line.split(' ',1)[1])
assert ceil is not None
previous=F(38063623,100000000)
assert ceil>previous
print('PREVIOUS_TARGET',previous)
print('SCALAR_CEILING',ceil)
print('SELECTED_TARGET',ceil)
print('SELECTED_DECIMAL',float(ceil))
print('STRICT_IMPROVEMENT',ceil-previous)
print('IMPROVEMENT_DECIMAL',float(ceil-previous))
