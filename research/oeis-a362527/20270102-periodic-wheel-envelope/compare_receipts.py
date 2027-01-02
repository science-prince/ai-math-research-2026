#!/usr/bin/env python3
import json
from fractions import Fraction
from pathlib import Path
import sys

def parse(p):
    idx=Path(p).read_text().splitlines()
    assert idx[-1]=="ACTUAL_EXIT=0"
    return {d["W"]:d for d in map(json.loads,(line for line in idx if line.startswith("{")))}

def main():
    a,b=map(parse,sys.argv[1:])
    assert set(a)==set(b)=={2,6,30,210,2310,30030,510510,9699690}
    rows=[]
    for W,x in sorted(a.items()):
        y=b[W]
        assert all(x[k]==v for k,v in y.items())
        q=x["blocks"];e=x["entry"];z=q[e:]
        assert all(q[j-1][1]==q[j][0] for j in range(1,len(q))) and q[-1][1]==q[e][0]
        assert len({r[0] for r in q})==len(q)
        assert len(z)*W==x["period"] and sum(u[2] for u in z)==x["cycleLoss"]
        assert Fraction(x["cycleLoss"],x["period"])==Fraction(*x["slope"])
        rows.append((W,x["period"],x["slope"],x["worstTerm"]))
    assert a[9699690]["slope"]==[3,1] and a[9699690]["worstTerm"]==[25,1]
    print(json.dumps({"both_exact_matching_orbits":rows,"largest_wheel":9699690}))
if __name__=="__main__":main()
