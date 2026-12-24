import bisect
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product

def stage_fraction(s):
    return {z for x in s for y in s
            for z in (x+y,abs(x-y),x*y,x/y if y else F(0))}

def reduce(a,b):
    g=gcd(a,b)
    return a//g,b//g

def stage_pairs(s):
    out=set()
    for a,b in s:
        for c,d in s:
            out.add(reduce(a*d+b*c,b*d))
            out.add(reduce(abs(a*d-b*c),b*d))
            out.add(reduce(a*c,b*d))
            if c: out.add(reduce(a*d,b*c))
    return out

def oddpart(x):
    return x//(x & -x) if x else 0

def num(x): return x.numerator
def den(x): return x.denominator

def expected_num(q):
    return {F(q),F(3*q//4),F(9*q//16),F(q//2),F(q//2+1,isqrt(q)//2)}

def expected_den(q):
    r={F(2,q),F(8,3*q),F(4,q),F(12,q)}
    if q%32==0: r.add(F(32,9*q))
    return r

s={F(1)}
pairs={(1,1)}
ds=3
for n in range(6):
    assert {(num(x),den(x)) for x in s}==pairs
    print('round',n,'count',len(s))
    if n>=3:
        q=2**(2**(n-1))
        sn={x for x in s if 2*num(x)>=q}
        sd={x for x in s if 4*den(x)>=q}
        assert sn==expected_num(q)
        assert sd==expected_den(q)
        assert max(num(x) for x in s)==q
        assert max(den(x) for x in s)==q//2
        assert max(num(x)+den(x) for x in s if den(x)>1)==q//2+isqrt(q)//2+1
        assert max(oddpart(num(x)) for x in s)==q//2+1
        assert max(oddpart(den(x)) for x in s)==ds
        assert any(den(x)==ds and num(x)==(num(x)&-num(x)) for x in s)
        low=min(x for x in s if num(x)>1)
        high=max(x for x in s if den(x)>1)
        if n>=4: assert low==F(12,q)
        if n>=5: assert high==F(q,12)
        print('frontier',n,'Q',q,'shells',len(sn),len(sd),'odd-den',ds,
              'smallest nonunit',low,'largest noninteger',high)
        ds*=q//2+1
    if n<5:
        s=stage_fraction(s)
        pairs=stage_pairs(pairs)

# On layer six do not store all the ordinary interior values. We check
# every pair that could reach one of the requested boundaries, using
# necessary conditions for the raw numerator/denominator or value.
Q=q*q
highN=[x for x in s if 2*num(x)>=q]
highD=[x for x in s if 4*den(x)>=q]
topD=[x for x in s if 2*den(x)>=q]
num6=set()
den6=set()
checks=0
for x in highN:
    for y in s:
        # Raw numerators of sum, difference <= (num(x)+num(y))*q/2.
        # In either order, at least one input num is >=q/2.
        for z in (x+y,abs(x-y)):
            checks+=1
            if 2*num(z)>=Q:num6.add(z)
for x,y in product(highN, repeat=2):
    z=x*y
    checks+=1
    if 2*num(z)>=Q:num6.add(z)
for x,y in product(highN,topD):
    z=x/y
    checks+=1
    if 2*num(z)>=Q:num6.add(z)
for x,y in product(topD,repeat=2):
    for z in (x+y,abs(x-y),x*y):
        checks+=1
        if 4*den(z)>=Q:den6.add(z)
for x,y in product(highD,highN):
    z=x/y
    checks+=1
    if 4*den(z)>=Q:den6.add(z)
assert num6==expected_num(Q)
assert den6==expected_den(Q)
print('round-six high shell candidates checked',checks,'shells',len(num6),len(den6))

small=F(12,Q)
large=F(Q,12)
pos=sorted(s-{F(0)})
fewMin=set()
fewMax=set()
mnCount=mxCount=0
for i,x in enumerate(pos):
    # Sum is at least the smallest positive layer-five value.
    assert pos[0]>small
    for j in range(i+1,bisect.bisect_right(pos,x+small)):
        z=pos[j]-x
        mnCount+=1
        if num(z)>1:fewMin.add(z)
    for y in pos[:bisect.bisect_right(pos,small/x)]:
        z=x*y
        mnCount+=1
        if num(z)>1:fewMin.add(z)
    for y in pos[bisect.bisect_left(pos,x/small):]:
        z=x/y
        mnCount+=1
        if num(z)>1:fewMin.add(z)
    assert 2*pos[-1]<large
    for y in pos[bisect.bisect_left(pos,large/x):]:
        z=x*y
        mxCount+=1
        if den(z)>1:fewMax.add(z)
    for y in pos[:bisect.bisect_right(pos,x/large)]:
        z=x/y
        mxCount+=1
        if den(z)>1:fewMax.add(z)
assert fewMin=={small}
assert fewMax=={large}
print('round-six exact numerical fringe',small,large,'pair operations',mnCount,mxCount)
X=max((x for x in s if den(x)==3483 and num(x)==(num(x)&-num(x))),key=num)
Y=F(q//2+1,isqrt(q)//2)
W=X/Y
assert Y in s and den(W)==ds and oddpart(den(W))==ds
print('round-six odd denominator witness',W,'odd cap',ds)
print('Maximum denominators in recent frontier:',q//2,Q//2)
print('All exact replays passed.')
