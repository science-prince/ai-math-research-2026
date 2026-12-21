from functools import lru_cache
from itertools import product
from math import isqrt
PRIMES=(5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101)
P2=(5,7,11,13,19)
P1=(31,43,59)
SQUARE={p:frozenset(i*i%p for i in range(p)) for p in PRIMES}
B=list(product(range(2),repeat=2))
C=list(product(range(3),repeat=2))
def get_values(a,b,d,e):
    base=[i*d+j*e for i,j in B]
    return tuple(a+t for t in base),tuple(b+t for t in base),tuple(a+b+i*d+j*e for i,j in C)
@lru_cache(None)
def options(p,d,e):
    Q=SQUARE[p]
    sb=sorted(a for a in Q if all((a+i*d+j*e)%p in Q for i,j in B))
    vals=[]
    for a,b in product(sb,repeat=2):
        if not (a or b or d or e): continue
        v=get_values(a,b,d,e)
        if all(t%p in Q for t in v[2]):
            vals.append((a,b,tuple(tuple(i for i,t in enumerate(row) if t%p==0) for row in v)))
    return vals

base=1
powers=[]
for p,k in [(q,2) for q in P2]+[(q,1) for q in P1]:
    base*=p**k
    powers.append([p**j for j in range(k+1)])
L=144**2*base
assert L==14747639427653932800

def check_normalized():
    for p in PRIMES:
        nr=next(i for i in range(1,p) if i not in SQUARE[p])
        cnt=[0,0,0,0]
        bare=[]
        for d,e in product((1,nr),range(p)):
            v=options(p,d,e)
            for a,b,z in v: cnt[2*(e!=0)+any(z)]+=1
            if e and any(all((c+i*d+j*e)%p in SQUARE[p] for i,j in C) for c in SQUARE[p]):
                bare.append((d,e))
        if p in P2: assert cnt[0]==cnt[2]==cnt[3]==0 and cnt[1]>0
        if p in P1: assert cnt[2]==cnt[3]==0 and cnt[0]>0
        if p in (43,59): assert bare
        if p==17:
            for d,e in product((1,nr),range(1,p)):
                for a,b,z in options(p,d,e):
                    assert (e==d and {2,4,6}<=set(z[2])) or (e==p-d and {0,4,8}<=set(z[2]))
        print('normalized',p,cnt,'bare unit-gap directions',len(bare))

def options2(p,d,e):
    m=p*p
    vb=[(-(i*d+j*e))%m for i,j in B]
    vc=[(-(i*d+j*e))%m for i,j in C]
    for a,b,z in options(p,d%p,e%p):
        z1,z2,z3=(set(ar[i] for i in js) for ar,js in zip((vb,vb,vc),z))
        if any(len(t)>1 for t in (z1,z2,z3)): continue
        if z1 and z2 and z3 and (next(iter(z1))+next(iter(z2)))%m!=next(iter(z3)): continue
        return True
    return False

def test_lim(lim):
    lim//=144
    pairs=set()
    for exponents in product(*powers):
        dop=1
        for x in exponents:dop*=x
        eop=base//dop
        if eop>lim or dop>lim: continue
        for d in range(dop,lim+1,dop):
            start=(d//eop+1)*eop
            for e in range(start,lim+1,eop):
                if e!=2*d:pairs.add((144*d,144*e))
    print('bound',144*lim,'candidate pairs',len(pairs))
    assert len(pairs)==901581
    expected=(39133,4783,324,25,1,0)
    ps=(17,23,29,37,41,47)
    for p,n in zip(ps,expected):
        pairs={t for t in pairs if options2(p,*t)}
        print('sieve',p,len(pairs))
        assert len(pairs)==n
        if not pairs:break
    if pairs:
        me=min(pairs,key=lambda p:p[::-1])
        ms=min(pairs,key=sum)
        print('least max-gap',me,'least sum-gap',ms,'primitive maximum-root lower bound',1+isqrt(1+2*sum(ms)))
    return pairs


def literal_gap(p,d,e):
    m=p*p
    Q={i*i%m for i in range(m)}
    bvals=[a for a in sorted(Q) if all((a+i*d+j*e)%m in Q for i,j in B)]
    for a,b in product(bvals,repeat=2):
        if not any(x%p for x in (a,b,d,e)):
            continue
        if all((a+b+i*d+j*e)%m in Q for i,j in C):
            return True
    return False

def cross_check():
    from random import Random
    rng=Random(122132)
    ct=0
    for p in PRIMES[:15]:
        mod=p*p
        seeds=[(0,0),(1,0),(0,1),(1,1),(1,p),(1,p*p),(p*p,1),(2,0),(0,2)]
        new=[(rng.randrange(mod),rng.randrange(mod)) for _ in range(24)]
        for d,e in seeds+new:
            assert literal_gap(p,d,e)==options2(p,d,e), (p,d,e)
            ct+=1
    print(ct, 'independent literal mod-p^2 checks')

if __name__=='__main__':
    check_normalized()
    cross_check()
    assert not test_lim(200_000_000_000)
