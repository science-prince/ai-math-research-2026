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

def exact_margins():
    R,L,a=46,44,6
    B=lambda n: comb(n,2)
    th=Q(4,175); ph=Q(3,7700)
    excess=L*sum(Q(comb(a,i)*comb(178,5-i),comb(178,4)) for i in range(2,6))
    assert excess==Q(2025768,131275)
    assert min((R-t)*(4+t) for t in range(3,40))==301
    for rows,low,cols,gap in [(44,3,40,126),(42,2,39,82),(43,2,39,84)]:
        assert min(q*(rows-q+1) for q in range(low,cols+1))==gap
    payments=[184+4*(B(R)*th+comb(R,3)*ph), 194+4*B(44)*th,
              274+2*B(45)*th,230+Q(5,2)*Q(42,46)*B(R)*th,
              276+2*B(R)*th,225+4*B(44)*th,
              270+Q(5,2)*B(45)*th,264+4*B(44)*th]
    margins=[p-264-excess for p in payments]
    assert min(margins)==Q(194802,183785)>0
    print("exact excess",excess,"case margins",margins)

def fixtures():
    R=46; full=(1<<R)-1; rng=Random(102046)
    pairs=masks(R,2)
    cnt=[0]*8
    for it in range(10):
        v,w=1<<rng.randrange(R),0
        while not w or w==v:w=1<<rng.randrange(R)
        def samples(k, forbid=0, n=12):
            return rng.sample([p for p in masks(R,k) if not p&forbid], n)
        def check(columns, k, exclude=0):
            for b in samples(k,exclude):
                assert matching(columns,R,b|exclude)==len(columns)
        for k in (2,3):check(random_zeros([full]*40,it,rng),k)
        cnt[0]+=1
        # Both thin support columns reserved; loss up to 90 zeros total.
        cols=[v,w]+random_zeros([full]*38,it%6,rng)
        for b in samples(2,v|w):assert matching(cols,R,b)==40
        cnt[1]+=1
        # Two columns sharing singleton v; reserve v for one, discard other.
        cols=[v,v]+random_zeros([full]*38,it%6,rng)
        assert matching(cols,R)==39
        check(cols[2:],4,v); cnt[2]+=1
        # A thin normal column in five-empty case: requiring its row
        # verifies the v-avoidance condition used in the averaging.
        cols=[v]+random_zeros([full]*38,it%5,rng)
        for u in samples(4,v):assert matching(cols,R,u)==39
        for u in samples(3,v):assert matching(cols,R,u|v)<39
        cnt[3]+=1
        # Restrict the sampled six-row deletion inventory without
        # enumerating all C(46,6) sets each time.
        cols=random_zeros([full]*38,it%4,rng)
        for j in range(12):
            U=sum(1<<q for q in rng.sample(range(R),6))
            assert matching(cols,R,U)==38
        cnt[4]+=1
        # t=1, exactly five special columns, one thin support outside v.
        cols=[v|w]+random_zeros([full]*38,it%9,rng)
        for u in samples(2,v|w):assert matching(cols,R,u|v)==39
        cnt[5]+=1
        check(random_zeros([full]*38,it,rng),4,v)
        cnt[6]+=1
        check(random_zeros([full]*38,it,rng),2,v|w)
        cnt[7]+=1
    print("designed exact-size branch fixtures:",cnt,"total",sum(cnt))
if __name__=='__main__':
    exact_margins()
    fixtures()
