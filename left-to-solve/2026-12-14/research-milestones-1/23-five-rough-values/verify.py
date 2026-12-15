"""Exact finite checks for Proof.md and Lean seed, using only Python stdlib."""
from math import gcd,factorial,isqrt
from fractions import Fraction as F
def prime(p):
    return p>1 and all(p%a for a in range(2,isqrt(p)+1))
def P(n,m):
    return (n*pow(2*n,n,m)-1)%m
def v(n,p):
    if n%p: return 0
    return 1+v(n//p,p)
assert all(P(4+6*t,3)==0 for t in range(100))
seed=10054805
M=16*27*25*49
assert seed-5==19*M==19*529200
for d in range(6,11):
    k=seed+d-6
    assert (k+1)%d==0
    assert all(gcd((k+1)//d,m)==1 and P(k,m) for m in range(2,46))
    for p in (2,3,5,7):
        assert M%p==M%(p-1)==0 and v(d,p)<v(M,p) and P(d-1,p)
print("Seed: all five values coprime to every integer 2..45; all five quotients checked.")
table=[]
for p in range(11,2000):
    if prime(p):
        cnt=5+sum(sum(pow(x,d,p)==2 for x in range(1,p)) for d in range(6,11))
        assert cnt<p and cnt<=45
        if p<=45: table.append(cnt)
print("Padded residue counts, primes 11..43:",table)
assert table==[7,6,11,6,13,6,17,6,9,8]
# log(2)<.7 since exp(.7)>2, and exp(7.2)<exp(8)<3^8 (loose);
# use exp(7.2)=exp(.9)^8 with exp(.9)<5/2 by Taylor and geometric tail.
assert sum(F(7,10)**k/factorial(k) for k in range(8))>2
assert sum(F(9,10)**k/factorial(k) for k in range(6)) + F(9,10)**6/factorial(6)/(1-F(9,70)) < F(5,2)
ratio=F(5,2)**8 * F(7**25,factorial(25)) /(1-F(49,26*27))
print("Rational Bonferroni error upper bound:", ratio,"=",float(ratio))
assert ratio<F(1,2)
assert 2*(25*2+2*2)==108<110
print("Transfer exponent: 108/110 strictly below one.")
