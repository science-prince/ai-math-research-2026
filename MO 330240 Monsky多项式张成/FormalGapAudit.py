"""Independent spot audits; the accompanying proofs are exact for all arguments."""
import json
from random import Random
rng=Random(330240)
def column(d,j):
    top=d+2*j+2
    bot=3*j+2
    return top&bot==bot
p=1<<18
dstar=(-2*pow(3,-1,p))%p
for j in range(40000):
    assert not column(dstar,j)
for _ in range(10040):
    h,m,j=rng.randrange(1<<24),rng.randrange(1,11),rng.randrange(1<<19)
    q=4**m
    r=2*(q-1)//3
    d=h*q+r
    assert column(d,j)==(j%q==r and column(h,(j-r)//q)),(h,m,j)

# Lifted phase transform in GF(16), polynomial u^4+u+1.
def mul(a,b):
    s=0
    while b:
        if b&1:s^=a
        a<<=1
        if a&16:a^=19
        b>>=1
    return s
def cube(a):return mul(mul(a,a),a)
mu=[a for a in range(1,16) if cube(a)==1]
assert len(mu)==3
F4=[0,*mu]
seen=set()
for a in range(1,16):
    for b in range(1,16):
        s,y=cube(a),cube(b)
        base_edge=cube(s^y)==mul(s,y)
        lifted_edge=(s^y)==mul(a,b)
        if lifted_edge:assert base_edge;sq=a,b;seen.add(sq)
        if base_edge:
            assert sum((s^y)==mul(a,mul(z,b)) for z in mu)==1
def trace(e):return e^mul(e,e)
assert {tuple(trace(mul(t,e)) for t in mu) for e in F4}=={(0,0,0),(0,1,1),(1,0,1),(1,1,0)}
print(json.dumps({"2adic_offset_checks":40000,"digit_lift_vectors":10040,
                  "ordered_lift_pairs_checked":225,"lifted_edges":len(seen)},separators=(",",":")))
