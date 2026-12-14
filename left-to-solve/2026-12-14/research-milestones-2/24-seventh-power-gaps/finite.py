"""All exceptional primes in the fixed-gap theorem; integers only."""
from itertools import product, combinations
from classify import primes, failures
assert __debug__
a=sorted({i*j for i,j in product((1,-27,64),repeat=2)})
assert len(a)==6
for x,y in combinations(a,2):
    d=y-x
    for p in (2,3,5,7,13,19,31,37):
        while d%p==0:d//=p
    assert d==1
print('PASS all products of critical-value denominators remain distinct in characteristic >37')
ct=cu=cn=0
for p in primes(441):
    if p in (2,3,7) or p%7==1:continue
    ct+=1
    def f(x):return ((x+1)**7-x**7)%p
    def df(x):return (7*((x+1)**6-x**6))%p
    fs={f(x) for x in range(p)}
    assert 0 not in fs
    tang={f(x) for x in range(p) if df(x)!=0}
    unit={v*pow(w,-1,p)%p for v in fs for w in tang}|{w*pow(v,-1,p)%p for v in fs for w in tang}
    assert all(pow(u,7,p) in unit for u in range(1,p))
    ks={pow(7*x**6,-1,p) for x in range(1,p)}
    affine={f*k%p for f in fs for k in ks}
    extra={7*k%p for k in ks}
    excluded=sorted(set(range(1,p))-affine)
    no_lift=sorted(set(range(1,p))-affine-extra)
    assert excluded==({13:[1,4,9,12],19:[2,3,14]}.get(p,[]))
    assert no_lift==({13:[4,9],19:[2,3,14]}.get(p,[]))
    if excluded:print(f'p={p}: missing at minimal scale {excluded}; forever {no_lift}')
    cu+=p-1;cn+=p-1
print('PASS finite primes',ct,'unit-ratio classes',cu,'unequal-valuation classes',cn)
for p in (2,3,7):
    for x,z in product(range(p),repeat=2):
        F=7*x**6+21*x**5*z+35*x**4*z**2+35*x**3*z**3+21*x*x*z**4+7*x*z**5+z**6
        assert F*z==(x+z)**7-x**7
        if z:assert F%p==1
        if p in (2,3) and not z and x:assert F%p==1
print('PASS characteristic 2,3,7 identities')
w=[(g,h) for g in range(1,129) for h in range(1,g) if not failures(g,h)]
assert w==[(43,1),(71,29),(86,2),(113,29),(113,71),(127,1),(127,43),(128,2),(128,86)]
print('PASS g≤128:',w)
