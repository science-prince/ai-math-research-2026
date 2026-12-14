"""Arithmetic audit independent of Lean. Never used as a proof oracle."""
from fractions import Fraction as Q
from math import comb
import csv
from pathlib import Path

def base(n, j):
    return comb(2*n,n-j)*2**((n-j)*(n+j))

def factor(n):
    return Q(sum(base(n,j) for j in range(1,4)),base(n,0)//2)

for k,scale in ((27,9000),(28,15000)):
    assert scale*(k+6)*5**k <= 8**k
    assert 5*(k+7) <= 8*(k+6)  # slope; inequality remains valid as k increases
for n,d,cap in ((30,4500,Q(25,52)),(31,7500,Q(1201,2500))):
    f = factor(n)
    assert f == Q(n,n+1)*(1+Q(n-1,8*(n+2))*(1+Q(n-2,32*(n+3))))
    val = 1/(1+f*Q(d-1,d))
    assert val < cap
    print('n ≥',n,'weighted unbalanced ratio before loss',f,'P upper',val,float(val),'rounded',cap)
W=sum(base(30,j) for j in range(1,31))
A=Q(7499*base(30,0),15000)
lower=A/(A+W)
assert Q(1201,2500) < lower
assert 15000*1201*W < 1299*(7499*base(30,0))
print('P(30) lower',float(lower),'gap above 1201/2500',float(lower-Q(1201,2500)))
table=Path(__file__).resolve().parents[4]/'lts-research/work/mo-116884/recovery55/exact.csv'
if table.is_file():
    row=next(r for r in csv.DictReader(table.open()) if r['n']=='30')
    val=Q(int(row['balanced']),int(row['bipartite']))
    assert lower <= val < Q(25,52)
    print('Prior independent enumeration check only, not used by Lean:',float(val))
print('PASS')
