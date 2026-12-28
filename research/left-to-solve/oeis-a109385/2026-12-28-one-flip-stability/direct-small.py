from collections import Counter
from itertools import product,permutations
from math import comb
import json
for n in range(1,5):
    v=1<<n
    pc=int.bit_count
    cubes={}
    for hi in range(v):
        for lo in range(v):
            if lo&hi!=lo: continue
            m=sum(1<<x for x in range(v) if lo&x==lo and x&hi==x)
            cubes[lo,hi]=m
    tests=[(m,[cubes[lo^(1<<i),hi] if lo>>i&1 else cubes[lo,hi|(1<<i)]
               for i in range(n) if (lo>>i&1) or not(hi>>i&1)]) for (lo,hi),m in cubes.items()]
    def P(f):
        return sum(f&m==m and not any(f&r==r for r in a) for m,a in tests)
    mx=-1; eq=[]
    for f in range(1<<v):
        p=P(f)
        if p>mx:mx,eq=p,[f]
        elif p==mx:eq.append(f)
    powers=[[x for x in range(v) if x.bit_count()==w] for w in range(n+1)]
    sym=[]
    for ws in range(1<<(n+1)):
        f=sum(1<<x for w in range(n+1) if ws>>w&1 for x in powers[w])
        if P(f)==mx:sym.append((ws,f))
    covered=set()
    # Changing signs of variables is enough for orbit of a symmetric function.
    for _,f in sym:
        for a in range(v):
            covered.add(sum(((f>>x)&1)<<(x^a) for x in range(v)))
    print(n,mx,len(eq),[(d,hex(f)) for d,f in sym],len(covered),[hex(f) for f in eq if f not in covered])
