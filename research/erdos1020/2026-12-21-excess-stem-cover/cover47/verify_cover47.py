from itertools import combinations, product
from math import comb
from random import Random

def matching(cols, R, remove=0):
    cols = [a & ~remove for a in cols]
    hit = [-1]*R
    def aug(i, seen):
        bits=cols[i]
        while bits:
            b=bits & -bits
            bits^=b
            v=b.bit_length()-1
            if seen[v]:continue
            seen[v]=True
            if hit[v]<0 or aug(hit[v],seen):
                hit[v]=i
                return True
        return False
    return sum(aug(i,[False]*R) for i in range(len(cols)))

def literal_cover(cols,R):
    W=min(R,len(cols))
    for rows in range(1<<R):
        W=min(W,rows.bit_count()+sum(bool(s & ~rows) for s in cols))
    return W

def random_zeros(cols,draw,rng):
    cols=cols[:]
    points=[(j,v) for j,x in enumerate(cols) for v in range(x.bit_length()) if x>>v&1]
    for j,v in rng.sample(points,draw):
        cols[j]^=1<<v
    return cols

def masks(R,k):
    return [sum(1<<i for i in a) for a in combinations(range(R),k)]

from fractions import Fraction as Q
from math import comb as C
R,L,a=47,44,7
th,ph=Q(2,87),Q(2,5075)
dd=Q(934856,42775); A=308+dd
def pair(v):return C(v,2)*th
def trio(v):return C(v,3)*ph
def cross(h,v):return min((h-1)*C(v,2),h*C(v-2,2))*th
ss=[
 ("4empty lowE split",188+4*pair(47)+20*trio(47)),
 ("4empty highE thinSDR",228+4*(pair(44)+trio(44))),
 ("4empty two thin rank1",280+cross(4,46)),
 ("4empty three thin rank2",314+2*pair(45)),
 ("4empty three thin rank1",326+Q(4,3)*pair(46)),
 ("5empty none thin",235+cross(5,47)),
 ("5empty tinySDR",277+Q(5,2)*pair(45)),
 ("5empty tiny obstruction",327+Q(5,3)*pair(46)),
 ("6empty no thin",282+2*pair(47)),
 ("6empty one thin",323+2*pair(46)),
 ("7empty",329+Q(7,4)*pair(47)),
 ("t1 5special SDR",230+4*(pair(44)+trio(44))),
 ("t1 5special rank1",320+2*pair(45)),
 ("t1 6special",276+Q(5,2)*pair(45)),
 ("t1 7special",322+2*pair(46)),
 ("t2 6special",270+4*pair(44)),
 ("t2 7special",315+Q(5,2)*pair(45)),
 ("t3",308+4*pair(44))]
assert all(v>A for k,v in ss)
print("minimum",min((v-A,k) for k,v in ss))
for k,v in ss:print(k, v-A, float(v-A))
def sample_mask(R,k,rng,forbid=0):
    return sum(1<<j for j in rng.sample([i for i in range(R) if not (forbid>>i)&1],k))

def exact_checks():
    R=47; full=(1<<R)-1; rng=Random(102047)
    probes=0
    def reserve_test(cols,res,lim,goal=None):
        nonlocal probes
        if goal is None:goal=len(cols)
        for _ in range(5):
            gone=sample_mask(R,lim,rng,res)|res
            assert matching(cols,R,gone)==goal
            probes+=1
    for j in range(8):
        v,w,z=[1<<q for q in rng.sample(range(R),3)]
        norm=random_zeros([full]*40,5*j,rng)
        reserve_test(norm,0,2)
        reserve_test(norm[1:],0,6)
        for rank,t in [(3,[v,w,z]),(2,[v,w,v|w]),(1,[v,v,v])]:
            thin=t+random_zeros([full]*37,j%4,rng)
            assert matching(thin,R)==37+rank
            if rank==3:reserve_test(thin,0,0,40) # complete with held aliases present
            if rank==3:
                for _ in range(5):
                    gone=sample_mask(R,3,rng,v|w|z)
                    assert matching(thin,R,gone)==40
                    probes+=1
            else:
                reserve_test(thin[3:],v|w if rank==2 else v,4 if rank==2 else 6)
        norm=[v,v]+random_zeros([full]*38,j,rng)
        assert matching(norm,R)==39
        reserve_test(norm[2:],v,4)
        norm=[v,w]+random_zeros([full]*37,j,rng)
        for _ in range(5):
            assert matching(norm,R,sample_mask(R,4,rng,v|w))==39
            probes+=1
        reserve_test(norm[2:],v,6) # residual after two same-singleton columns
        norm=[v]+random_zeros([full]*37,j,rng)
        for _ in range(5):
            assert matching(norm,R,sample_mask(R,6,rng,v))==38
            probes+=1
        reserve_test([full]*37,0,8)
        # t=1: two thin supports with distinct outside-v representatives.
        norm=[v|w,v|z]+random_zeros([full]*37,j,rng)
        for _ in range(5):
            gone=v|sample_mask(R,3,rng,v|w|z)
            assert matching(norm,R,gone)==39
            probes+=1
        reserve_test(norm[2:],v|w,4)
        norm=[v|w]+random_zeros([full]*37,j,rng)
        for _ in range(5):
            gone=v|sample_mask(R,4,rng,v|w)
            assert matching(norm,R,gone)==38
            probes+=1
        reserve_test([full]*37,v,6)
        # t=2 after permanent v,w; preserve one thin effective support z.
        norm=[v|w|z]+random_zeros([full]*37,j,rng)
        for _ in range(5):
            gone=v|w|sample_mask(R,2,rng,v|w|z)
            assert matching(norm,R,gone)==38
            probes+=1
        reserve_test(random_zeros([full]*37,j,rng),v|w,4)
        reserve_test(random_zeros([full]*37,j,rng),v|w|z,2)

    triples=0
    pairs=0
    for n in range(6,11):
        A=masks(n,3)
        for k in range(20):
            S=set(rng.sample(A,rng.randrange(len(A)+1)))
            T={y for y in A if not any(x&y==0 for x in S)}
            assert not any(x&y==0 for x in S for y in T)
            assert len(S)+len(T)<=len(A)
            triples+=1
        A=masks(n,2)
        for k in range(20):
            S=set(rng.sample(A,rng.randrange(1,len(A)+1)))
            T={y for y in A if all(x&y for x in S)}
            if T:
                assert len(S)<=2*n-3 and len(T)<=2*n-3
            pairs+=1
    print("exact-size independent normal-matching probes:",probes)
    print("literal complementary/cross-family controls:",triples,pairs)

exact_checks()
