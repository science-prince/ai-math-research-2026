#!/usr/bin/env python3
"""Integer-only necessary conditions for prime-order automorphisms of S(6,9,45)."""
from math import comb
def C(n,k): return comb(n,k) if 0<=k<=n else 0
L=[C(45-i,6-i)//C(9-i,6-i) for i in range(7)]
assert L==[96965,19393,3526,574,82,10,1]
def quot(v,d):
    return v//d if v>=0 and v%d==0 else None
def layouts(p,f):
    r=(45-f)//p
    if p==2:
        for o in range(C(r,3)//4+1):
            c=C(r,3)-4*o
            b=quot(C(r,2)*C(f,2)-9*c,10)
            if b is None:continue
            a=quot(r*C(f,4)-10*b,35)
            if a is None:continue
            z=quot(C(f,6)-7*a,84)
            if z is None:continue
            yield (z,a,b,c,o)
    elif p==3:
        for c in range(C(r,2)//3+1):
            b=C(r,2)-3*c
            a=quot(r*C(f,3)-2*b,20)
            if a is None:continue
            z=quot(C(f,6)-a,84)
            if z is None:continue
            yield (z,a,b,c)
    else:raise ValueError(p)
def feasible_integer_aggregate(p,f,b):
    r=(45-f)//p
    if any(x>C(r,j)*C(f,9-p*j) for j,x in enumerate(b)):return False
    for j in range(6//p+1):
        for a in range(7-p*j):
            t=p*j+a
            lhs=sum(C(i,j)*C(9-p*i,a)*x for i,x in enumerate(b))
            rhs=C(r,j)*C(f,a)*L[t]
            if ((lhs-rhs) if t==6 else (lhs-rhs)%p):return False
    return True
def residual(p,f,b):
    # Noninvariant blocks meet their image in every fixed point they include,
    # so at most 5 such points. Invert the binomial moments for these blocks.
    d={}
    for a in range(5,-1,-1):
        d[a]=C(f,a)*L[a]-sum(C(9-i*p,a)*v for i,v in enumerate(b))-sum(C(i,a)*x for i,x in d.items())
    return d
primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43]
for p in [2,3]:
    before={};after={}
    for f in range(45-p,-1,-p):
        for r in layouts(p,f):
            if not feasible_integer_aggregate(p,f,r):continue
            before.setdefault(f,[]).append(r)
            d=residual(p,f,r)
            if all(v>=0 and v%p==0 for v in d.values()):
                after.setdefault(f,[]).append(r)
    print('p=',p,'invariant then actual fixed-count moment survivors', sorted(before),sorted(after))
    assert sorted(after)==([1,3,5,7] if p==2 else [0,3])
    for f in sorted(after):print('  f=', f, 'fixed block type counts',after[f])
    if p==2:
        assert C(5,2)%C(3,2)!=0 # uncovered moving-pair STS(5) argument
        assert C(7-2,4-2)%C(5-2,4-2)!=0 # S(4,5,7) argument
for p in primes[2:]:
    bad=[];remain=[]
    for r in range(1,45//p+1):
        f=45-p*r
        if f>=6 and (f<9 or any(C(f-i,6-i)%C(9-i,6-i) for i in range(6))):
            bad.append(f);continue
        if p==5 and f%4:
            bad.append(f);continue
        if p>=11 and f<6 and any(L[i]%p for i in range(f+1)):
            bad.append(f);continue
        if p==7 and f==3:
            assert r==6 and 3*(L[2]%7)>r
            bad.append(f);continue
        remain.append(f)
    expected={5:[0],11:[1],41:[4],43:[2]}
    assert remain==expected.get(p,[])
    print('p=',p,'f before cyclic completion audit',remain)
assert tuple(i for i in range(1,25) if 24%i==0 and 43*i%11==1)==()
assert 45*44*43*42//7==510840
assert 510840//43==11880
print('all prime/moment/group order integer checks passed')

