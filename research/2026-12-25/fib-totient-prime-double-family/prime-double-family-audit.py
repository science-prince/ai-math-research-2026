import hashlib,json
from fractions import Fraction
from math import gcd,isqrt
R=range(2251,15753)
s=bytearray(b'\1'*15753);s[:2]=bytes(2)
for p in range(2,isqrt(15752)+1):
    if s[p]:s[p*p::p]=bytes((15752-p*p)//p+1)
P=[p for p in R if s[p]]
assert P==[p for p in R if all(p%d for d in range(2,isqrt(p)+1))]
prior=[[2*q-1,q,'previous'] for q in P if 4501<=2*q-1<=31504]
following=[[2*q,q,'following'] for q in P if q%3==1 and 4501<=2*q<=31504]
rows=sorted(prior+following)
assert len({r[0] for r in rows})==len(rows)==2248
assert len(prior)==1503 and len(following)==745
F=[0,1]
while len(F)<=102:F.append(F[-1]+F[-2])
assert all(F[i]<=2**((7*i)//10) for i in range(1,101))
assert F[102]==927372692193078999176 and F[102]<2**70
assert all(F[r]%p==0 for r,p in [(3,2),(4,3),(5,5)])
assert all(gcd(2*q,r) in (1,2) for q in P for r in [3,4,5])
assert Fraction(F[6],F[5])==Fraction(8,5)
assert 1+Fraction(8,13)>=Fraction(8,5) and 1+Fraction(5,8)==Fraction(13,8)
assert 91*20*(2*13-1)==7*13*500 and 91*20*2>7*500
assert 1-Fraction(91,500)==Fraction(409,500)
assert Fraction(409,500)-Fraction(13,16)==Fraction(11,2000)
assert Fraction(409,500)-Fraction(5,8)==Fraction(193,1000)
table=json.dumps(rows,separators=(',',':')).encode()
record=dict(total=len(rows),prev=len(prior),next=len(following),q_range=[min(P),max(P)],
    sha256=hashlib.sha256(table).hexdigest(),growth_limit_102=F[102],growth_gate_2_to_70=2**70)
print(json.dumps(record,sort_keys=True))
