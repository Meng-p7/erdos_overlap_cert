#!/usr/bin/env python3
"""Apply the audited Leaf0 full-parameter candidate to the Lean data file."""
from pathlib import Path
import importlib.util,json,re,sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parent.parent
spec=importlib.util.spec_from_file_location('lm',ROOT/'tools/leaf0_matrix.py');lm=importlib.util.module_from_spec(spec);spec.loader.exec_module(lm)
spec=importlib.util.spec_from_file_location('rs',ROOT/'tools/leaf0_resynthesize_us.py');rs=importlib.util.module_from_spec(spec);spec.loader.exec_module(rs)
DATA=ROOT/'samar_lean/Erdos36LowerBound/Certs/Leaf0Data.lean'
B=lm.BASE_SLOT

def pack_words(limbs):
    return [sum(limbs[i+k]*(B**k) for k in range(min(16,len(limbs)-i))) for i in range(0,len(limbs),16)]
def fmt_nat(x):return hex(x)
def replace_list_def(text,name,values,typ='Nat',hexval=False):
    body=', '.join(fmt_nat(x) if hexval else str(x) for x in values)
    pat=rf'def {re.escape(name)}\s*:\s*List {typ}\s*:=\s*\[.*?\]'
    rep=f'def {name} : List {typ} := [{body}]'
    out,n=re.subn(pat,rep,text,count=1,flags=re.S);assert n==1,name;return out

def main():
    sp,groups,meta,vars,cost,mats=lm.build();cand=json.loads((ROOT/'state/leaf0_integer_candidate.json').read_text());spn,vals,newwq,newcost,Ms=rs.build_new(sp,meta,vars,cost,mats,cand);uc=json.loads((ROOT/'state/leaf0_us_candidate.json').read_text());newu=uc['new_u'];offs={'o':0,'e':sum(len(x) for x in meta['o']['us'])}
    text=DATA.read_text(encoding='utf-8')
    # Scalar spec fields.
    for name in ['alpNat','betInt','g0Nat','g2Nat','s1Int','thetaNat']:
        val=spn[name]
        pat=rf'({re.escape(name)}\s*:=\s*)(?:\(-?\d+\s*:\s*Int\)|-?\d+)'
        rep=(f'({val} : Int)' if name=='s1Int' or (name=='betInt' and val<0) else str(val))
        text,n=re.subn(pat,lambda m:m.group(1)+rep,text,count=1);assert n==1,name
    text,n=re.subn(r'(def cutCost6\s*:\s*Nat\s*:=\s*)\d+',lambda m:m.group(1)+str(newcost),text,count=1);assert n==1
    # Parameter chunks, preserving original chunk sizes.
    for prefix,key,typ in [('muC','mu','Int'),('lamC','lam','Nat'),('nuC','nu','Int'),('tC','t','Int')]:
        matches=list(re.finditer(rf'def {prefix}_(\d+)\s*:\s*List {typ}\s*:=\s*\[(.*?)\]',text,re.S));assert matches
        pos=0;repls=[]
        for m in matches:
            old=re.findall(r'-?\d+',m.group(2));chunk=spn[key][pos:pos+len(old)];assert len(chunk)==len(old);pos+=len(chunk)
            body=', '.join((f'({x} : Int)' if typ=='Int' and x<0 else str(x)) for x in chunk)
            repls.append((m.start(),m.end(),f'def {prefix}_{m.group(1)} : List {typ} := [{body}]'))
        assert pos==len(spn[key]),(prefix,pos,len(spn[key]))
        for a,b,rep in reversed(repls):text=text[:a]+rep+text[b:]
    # Orbit weights in exact variable order.
    counter=0
    def repl_orbit_line(m):
        nonlocal counter
        w=newwq[counter];counter+=1
        return m.group(1)+str(w)+m.group(3)
    text=re.sub(r'^(\s*\.(?:hyp|bnd|dbnd).*?)(\d+)(,?)\s*$',repl_orbit_line,text,flags=re.M)
    assert counter==len(vars),(counter,len(vars))
    # Adjusted metadata: decode old limbs, change the last limb by the audited uS delta.
    for p in ('o','e'):
        dim=meta[p]['dim'];base=offs[p];pf_groups=[[] for _ in range(16)];pr_groups=[[] for _ in range(16)];us_groups=[[] for _ in range(16)];bs_groups=[[] for _ in range(16)]
        for i in range(dim):
            pf=meta[p]['pf'][i//16][i%16];limbs=[(pf//(B**k))%B for k in range(dim)];delta=newu[base+i]-meta[p]['us'][i//16][i%16];limbs[-1]+=delta
            assert 0<=limbs[-1]<0x20000000000
            pf2=sum(v*(B**k) for k,v in enumerate(limbs));pr2=sum(v*(B**k) for k,v in enumerate(limbs[::-1]));us2=sum(limbs);words=pack_words(limbs)
            pf_groups[i//16].append(pf2);pr_groups[i//16].append(pr2);us_groups[i//16].append(us2);bs_groups[i//16].append(words)
        for g in range(16):
            text=replace_list_def(text,f'pF16_{p}_{g}',pf_groups[g],'Nat',True);text=replace_list_def(text,f'pR16_{p}_{g}',pr_groups[g],'Nat',True);text=replace_list_def(text,f'uS16_{p}_{g}',us_groups[g],'Nat',False)
            # Nested list definition for bSub.
            body='['+', '.join('['+', '.join(hex(x) for x in row)+']' for row in bs_groups[g])+']'
            pat=rf'def bSub_{p}_{g}\s*:\s*List \(List Nat\)\s*:=\s*\[.*?\]'
            # Non-greedy stops at the first ] and is unsafe for nested lists; use line-based replacement.
            lines=text.splitlines();found=False
            for k,line in enumerate(lines):
                if line.startswith(f'def bSub_{p}_{g} '):lines[k]=f'def bSub_{p}_{g} : List (List Nat) := {body}';found=True;break
            assert found,f'bSub_{p}_{g}';text='\n'.join(lines)+'\n'
    DATA.write_text(text,encoding='utf-8');print('APPLIED',DATA,'new_cost',newcost,'orbits',counter)

if __name__=='__main__':main()
