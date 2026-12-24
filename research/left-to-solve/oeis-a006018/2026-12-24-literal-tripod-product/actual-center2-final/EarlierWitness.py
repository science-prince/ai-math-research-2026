
"""Exact earlier-row synthetic obstruction with the fixed genuine center2 rows 0..8."""
from pathlib import Path
from math import lcm
import runpy
M=runpy.run_path(str(Path(__file__).with_name("ProofFence-prior.py")))
extra=[
 (5,-5),
 (6,6,6,6,6,6,-6,-6,-6,-6,-6,-6),
 (7,5,7,5,7,5,-5,-7,-5,-7,-5,-7),
 (-6,-6,-6,-6,8,8,8,8,8,8,8,8,-8,-8,-8,-8,-8,-8,-8,-8,6,6,6,6,
  8,8,-6,-6,-6,-6,6,6,-8,-8,6,6,-6,-6,8,8,-6,-6,6,6,6,6,-8,-8),
]
r=M["mask_certificate"](2,8)
C,U=M["direct_certificate"](2,r)
true=[]
for i,(a,q,p,e,t) in enumerate(r):
    x=(a+p-1)//p*p
    true.append(tuple(C[i][x:x+p]))
words=true+extra
b=lcm(*map(len,true))
for x in range(b):
    assert {w[x%len(w)] for w in true}==set(range(-4,5))
phases=0
for i,w in enumerate(words):
    p=lcm(*map(len,words[:i+1]))
    for x in range(p):
        d=w[x%len(w)]
        assert w[(x+d)%len(w)]==-d
        before={u[x%len(u)] for u in words[:i]}
        assert len(before)==i and d not in before
        for z in range(-max(w),d):
            if z not in before:
                assert z+w[(x+z)%len(w)]<0
        phases+=1
    if i>=3:
        assert sum(y+w[y%len(w)]>=0 for y in range(-max(w),0))%2==0
assert max(words[11])==7  # Fifth exterior row is NOT confined to m+2=6.
assert max(words[12])==8  # Sixth exterior row already leaves target H=7.
print("Certified earlier spill through real rows 0–8:",phases,"complete row phases;",
      "row11 max",max(words[11]),"row12 max",max(words[12]))
