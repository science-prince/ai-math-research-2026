from itertools import combinations
from collections import Counter, defaultdict

MATCH = [
[(1,2),(3,5),(6,9),(10,14),(11,16),(7,13),(8,15),(4,12)],
[(2,3),(13,15),(4,7),(8,12),(9,14),(5,11),(6,16),(1,10)],
[(3,4),(7,9),(11,14),(1,5),(8,13),(10,16),(2,12),(6,15)],
[(5,6),(9,11),(13,16),(4,8),(2,14),(1,12),(3,10),(7,15)],
[(4,5),(11,13),(1,15),(6,10),(2,7),(8,14),(9,16),(3,12)],
[(6,7),(1,3),(9,12),(11,15),(5,10),(2,13),(4,14),(8,16)],
[(7,8),(10,12),(2,5),(1,14),(4,16),(9,15),(6,13),(3,11)],
]
TRI = [
[(1,3,4),(1,11,13),(4,7,9),(2,4,11),(2,12,13),(3,9,13),(1,5,8),(1,7,15),(1,9,14),(1,10,12),(2,3,6),(2,5,14),(2,7,8),(3,10,11),(5,6,10),(5,9,11)],
[(1,3,15),(1,2,5),(1,12,13),(2,10,12),(2,8,11),(3,7,12),(1,6,8),(2,6,7),(2,9,13),(1,7,9),(1,4,14),(3,5,6),(3,9,10),(3,4,11),(4,6,10),(4,9,12)],
[(2,3,7),(1,2,8),(1,11,15),(4,11,12),(2,9,13),(6,9,10),(1,4,10),(1,6,14),(1,3,9),(1,12,13),(2,4,14),(2,5,10),(3,5,8),(3,10,12),(4,6,7),(5,9,11)],
[(1,13,14),(1,3,8),(3,5,11),(3,6,7),(2,3,9),(3,12,13),(1,2,7),(1,11,15),(1,5,10),(1,6,9),(2,5,13),(2,4,11),(2,8,12),(4,6,10),(4,7,9),(5,7,8)],
[(1,3,7),(1,2,6),(4,7,8),(1,5,13),(2,8,12),(1,10,12),(2,5,11),(2,4,9),(1,4,14),(1,9,11),(2,3,10),(2,13,14),(3,5,6),(3,8,11),(4,10,11),(5,8,10)],
[(1,2,14),(3,4,7),(3,8,11),(1,4,6),(1,8,10),(2,4,8),(2,7,11),(1,7,15),(1,5,11),(1,12,13),(2,3,12),(2,5,9),(3,5,6),(3,9,10),(4,9,11),(4,10,12)],
[(1,7,15),(1,3,12),(1,5,10),(1,4,8),(4,6,10),(3,8,10),(2,6,12),(1,6,9),(1,2,11),(2,4,7),(2,3,9),(2,13,14),(3,6,7),(3,5,13),(4,5,9),(5,6,8)],
]
p = 17
F = frozenset(range(15))
def shift(S,t): return tuple(sorted((x+t)%p for x in S))
def neg(S): return tuple(sorted(-x%p for x in S))
def flip(i): return 0 if i==0 else i+1 if i%2 else i-1
def de(S): return min(S[1]-S[0],p-S[1]+S[0])

def translate_colors(reps,r):
    out={}
    for S in reps:
        for a in range(p):
            T=shift(S,a)
            assert T not in out
            out[T]=a
    assert set(out)==set(combinations(range(p),r))
    return out

def verify():
    matchings = [[(a,p-a) for a in range(1,9)]]
    for R in MATCH: matchings.extend((R,list(map(neg,R))))
    for R in matchings:
        assert sorted(a for e in R for a in e)==list(range(1,p))
        assert sorted(map(de,R))==list(range(1,9))
    assert Counter(e for R in matchings for e in R)==Counter(combinations(range(1,p),2))
    assert all(set(matchings[flip(i)])==set(map(neg,R)) for i,R in enumerate(matchings))
    B={((),(a,)):a for a in range(p)}
    for i,R in enumerate(matchings):
        B.update({((i,),S):a for S,a in translate_colors(R,2).items()})
    fixed_triangles=[(0,a,p-a) for a in range(1,9)]
    for h,reps in enumerate(TRI):
        i,j=2*h+1,2*h+2
        R=fixed_triangles+reps+list(map(neg,reps))
        assert len(R)==40
        target=set(combinations(range(p),2))-set(matchings[i])-set(matchings[j])
        assert len(target)==120
        assert Counter(e for S in R for e in combinations(S,2))==Counter(target)
        B.update({((i,j),S):a for S,a in translate_colors(R,3).items()})
    assert len(B)==6817
    starcolors=defaultdict(set)
    def check(star,a):
        c=starcolors[star]
        assert a not in c,(star,a)
        c.add(a)
    for (holes,S),a in B.items():
        assert len(S)==len(holes)+1
        assert B[holes,shift(S,1)]==(a+1)%p
        assert B[tuple(sorted(map(flip,holes))),neg(S)]==(-a)%p
        for h in F-set(holes): check((tuple(sorted((*holes,h))),S),a)
        for u in range(len(S)): check((holes,S[:u]+S[u+1:]),a)
    count=Counter(map(len,starcolors.values()))
    assert count==Counter({17:1208,2:13328,1:61880}),count
    print(f'{len(matchings)} edge factors, {len(TRI)} exact triangle partitions')
    print(f'{len(B)} blocks; {len(starcolors)} touched stars; assigned-completion histogram {sorted(count.items())}')
    print(f'{len(B)*16} induced star assignments, translation and reflection equivariance pass')
if __name__ == '__main__': verify()
