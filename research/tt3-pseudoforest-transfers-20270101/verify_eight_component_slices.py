#!/usr/bin/env python3
"""Audit the contiguous size-eight strong-component slices and class counts."""
import json
from pathlib import Path

known = [1,1,1,2,4,12,56,456,6880,191536]
strong = [0]
for n in range(1,10):
    strong.append(known[n]-sum(strong[k]*known[n-k] for k in range(1,n)))
assert strong == [0,1,0,1,1,6,35,353,6008,178133]
def bounded(m):
    seq = [1]
    for n in range(1,10):
        seq.append(sum(strong[k]*seq[n-k] for k in range(1,min(n,m)+1)))
    return seq[9]
assert bounded(7)==1387 and bounded(8)==13403
# A new size-eight component has a singleton before or after it. Reversal
# exchanges these placements, so there are exactly strong[8] new reps.
assert bounded(8)-bounded(7)==2*strong[8]
f=Path(__file__).with_name("RUNS_BOUNDED_SCC8.txt")
data=[json.loads(l) for l in f.read_text().splitlines() if l.startswith("{")]
assert len(data)==14
oldEnd=geo=visits=0
allHashes=[]
for a,b in zip(data[::2],data[1::2]):
    assert a["mode"]=="scc8only"
    assert a["classes"]==bounded(8) and a["representatives"]==strong[8]
    start,end=a["range"]
    assert start==oldEnd and end>start
    assert b["tested"]==b["passed"]==end-start
    assert len(b["sha256"])==64
    assert 0<=int(b["sha256"],16)<2**256
    geo+=b["totalGeometry"]
    visits+=b["totalCyclesSearched"]
    oldEnd=end
    allHashes.append(b["sha256"])
assert oldEnd==strong[8]
assert len(set(allHashes))==7
print(json.dumps({"classesSCC7":bounded(7),"classesSCC8":bounded(8),"new_reversal_representatives":oldEnd,"checked_rectangular_gadgets":geo,"cycle_visits":visits}))
