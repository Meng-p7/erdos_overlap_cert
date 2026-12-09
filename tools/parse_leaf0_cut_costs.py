#!/usr/bin/env python3
"""Parse Leaf0 cut orbits and compute their exact checkSingleOrbit costs."""
from pathlib import Path
import re,json
text=Path('samar_lean/Erdos36LowerBound/Certs/Leaf0Data.lean').read_text(encoding='utf-8')

def parse_orbit(line):
    line=line.strip().rstrip(',')
    line=re.sub(r'\((-?\d+)\s*:\s*Int\)',lambda m:m.group(1),line)
    if line.startswith('.hyp'):
        m=re.match(r'\.hyp\s+(true|false)\s+(-?\d+)\s+(-?\d+)\s+\[(.*?)\]\s+(\d+)$',line)
        if not m: raise ValueError(line)
        self_=m.group(1)=='true';sb=int(m.group(2));bw=int(m.group(3));terms=[(int(a),int(b)) for a,b in re.findall(r'\((\d+),\s*(-?\d+)\)',m.group(4))];wq=int(m.group(5))
        tot=(bw if sb!=0 else 0)+sum(c for _,c in terms);sq=(bw*bw if sb!=0 else 0)+sum(c*c for _,c in terms)
        cost=(1 if self_ else 2)*3*(sq-1)*wq
        return cost,wq,('hyp',self_,sb,bw,terms)
    if line.startswith('.bnd'):
        m=re.match(r'\.bnd\s+(true|false)\s+(\d+)\s+(\d+)\s+(-?\d+)\s+(\d+)$',line)
        if not m: raise ValueError(line)
        self_=m.group(1)=='true';a=int(m.group(2));b=int(m.group(3));sgn=int(m.group(4));wq=int(m.group(5));n=500
        cost=wq if a==0 and b==n and self_ else 6*wq if a==0 and 1<=b<n and not self_ else 0
        return cost,wq,('bnd',self_,a,b,sgn)
    if line.startswith('.dbnd'):
        m=re.match(r'\.dbnd\s+(true|false)\s+(\d+)\s+(\d+)\s+(-?\d+)\s+(-?\d+)\s+(\d+)$',line)
        if not m: raise ValueError(line)
        self_=m.group(1)=='true';typ=int(m.group(2));i=int(m.group(3));sa=int(m.group(4));sb=int(m.group(5));wq=int(m.group(6));n=500
        cost=6*wq if typ==1 and 1<=i<n and not self_ else wq if typ==3 and i==0 and self_ and sb==-sa else 2*wq if typ==3 and i==0 and not self_ and sa==1 and sb==1 else 0
        return cost,wq,('dbnd',self_,typ,i,sa,sb)
    raise ValueError(line)

rows=[]
for m in re.finditer(r'def (orb_\d+_\d+)\s*:\s*List CutOrbit\s*:=\s*\[(.*?)\n\]',text,re.S):
    name=m.group(1);body=m.group(2);cost=0;wqs=0;count=0
    for line in body.splitlines():
        line=line.strip()
        if not line or line.startswith('--'):continue
        c,w,_=parse_orbit(line);cost+=c;wqs+=w;count+=1
    rows.append((name,cost,wqs,count))
print('orbits',len(rows),'total_cost',sum(r[1] for r in rows),'total_wq',sum(r[2] for r in rows))
for r in sorted(rows,key=lambda x:x[1])[:40]:print(r)
print('largest')
for r in sorted(rows,key=lambda x:x[1],reverse=True)[:20]:print(r)
