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

def small():
    n=0
    for R in (2,3,4):
        for L in range(1,5):
            for cols in product(range(1<<R),repeat=L):
                match=matching(cols,R)
                assert match==literal_cover(cols,R)
                if match>=1:
                    a=R-match
                    for rowset in range(1<<R):
                        t=rowset.bit_count()
                        c=sum(bool(s&~rowset) for s in cols)
                        if t+c==match:
                            D=R*L-sum(s.bit_count() for s in cols)
                            assert D-a*L>=(match-t)*(L-R+t)
                n+=1
    return n

def fixtures():
    R,m,L,a=45,41,44,5
    full=(1<<R)-1
    pairs=masks(R,2)
    r=Random(102045)
    counts=[0,0,0,0,0]
    for rep in range(12):
        v=r.randrange(R); keep=1<<v
        # Pure-row cases with zero to ten deleted active cells and any removed stem.
        active=full ^ r.choice(masks(R,a))
        cols=random_zeros([active]*L,rep%11,r)
        assert matching(cols,R)==m-1
        for j in (0,L//2,L-1):
            assert matching(cols[:j]+cols[j+1:],R)==m-1
        counts[0]+=1
        # One special support row and five special columns, t=1.
        normal=random_zeros([full]*(m-2),rep%11,r)
        assert matching([keep]*a+normal,R)==m-1
        for P in r.sample([P for P in pairs if not P&keep],70):
            assert matching(normal,R,P|keep)==m-2
        counts[1]+=1
        # Four empties; one very thin nonempty column plus up to six holes.
        thin=keep if rep%2==0 else keep | (1<<((v+1)%R))
        norm=[thin]+random_zeros([full]*(m-2),rep%7,r)
        assert matching([0]*(a-1)+norm,R)==m-1
        bad=0
        for P in pairs:
            expected=bool(thin & ~P)
            actual=matching(norm,R,P)==m-1
            assert actual==expected
            bad+=not actual
        assert len(pairs)-bad>=comb(R-1,2)
        counts[2]+=1
        # Five empties; robust matching after any sampled four-row deletion.
        norm=random_zeros([full]*(m-2),rep%6,r)
        assert matching([0]*a+norm,R)==m-2
        for P in r.sample(masks(R,4),60):
            assert matching(norm,R,P)==m-2
        counts[3]+=1
        # Pair-shadow bounds for the extreme shapes: one unrestricted
        # support family or a common star in all five support families.
        family=[P for P in pairs if P&keep]
        assert len(pairs)-len(family)>=comb(R-2,2)
        assert (a-1)*len(pairs)==3960
        counts[4]+=1
    return counts

if __name__=='__main__':
    print("Independent augmenting matching vs literal subset covers:",small())
    print("Benchmark Hall and pair-shadow fixtures:", fixtures())
