"""Produce rational LP duals. All exported numbers are checked exactly."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

E=list(combinations(range(13),2)); idx={x:i for i,x in enumerate(E)}
bits={int(x.split()[1]):x.split()[-1] for x in Path('hard-initial.txt').read_text().splitlines()}
D=[]
for i,row in sorted(bits.items()):
    A=np.zeros((195,78)); Ts=[]
    def arc(a,b):return row[idx[tuple(sorted((a,b)))]]==('1' if a<b else '0')
    for t in combinations(range(13),3):
        a,b,c=t
        if arc(a,b)==arc(b,c)==arc(c,a):continue
        for e in combinations(t,2):A[len(Ts),idx[e]]=1
        Ts.append(t)
    sol=linprog(np.ones(78),A_ub=-A,b_ub=-np.ones(195),bounds=(0,None),method='highs')
    assert sol.success
    W=[F(float(x)).limit_denominator(50000) for x in sol.x]
    assert all(w>=0 for w in W)
    assert all(sum(W[idx[e]] for e in combinations(t,2))>=1 for t in Ts)
    bound=sum(W)
    if bound<26:
        assert bound==(24 if i==1489381 else 25)
        d=lcm(*(w.denominator for w in W))
        D.append(f'{i} {row} {bound} {d} '+','.join(str(int(d*w)) for w in W))
    print(i,'bound',bound,'weight_denominators',sorted({w.denominator for w in W}),flush=True)

assert len(D)==10
Path('exact-duals.tsv').write_text('\n'.join(D)+'\n')
print('EXIT0 exact dual conditions verified')
