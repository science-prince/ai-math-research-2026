"""Independent finite replay for the S(6,9,45) order-five symmetry stage."""
from itertools import combinations, permutations, product
from math import comb, prod

A = set(product(range(3), range(5)))
def reflected(x, s, swap):
    i, x = x
    if swap and i:
        i = 3-i
    return (i,(s-x)%5)
def shifted(x, s):
    return x[0], (x[1]+s)%5
def make(*p):
    return frozenset(p)

def replay_reflections():
    checked=0
    for swap,s,x in product((False,True),range(5),A):
        assert reflected(reflected(x,s,swap),s,swap)==x
        checked+=1
    for s, x, y, want in [
        (1, (0,0), (0,1), (0,3)), (3, (0,0), (0,3), (0,4))
    ]:
        assert reflected(x,s,True)==y and reflected(y,s,True)==x
        assert {q for q in A if reflected(q,s,True)==q}=={want}
    positions=tuple(range(5))
    triples=0
    for i in range(3):
        for x,y,z in permutations(positions,3):
            assert (reflected((i,z),(x+y)%5,False)!=(i,z) or
                    reflected((i,y),(x+z)%5,False)!=(i,y))
            triples+=1
    return checked, triples

def patterns():
    directions=[]
    for a in product(range(3),repeat=3):
        if any(i==a[i] or a[a[i]]==i for i in range(3)):
            continue
        directions.append(a)
    assert set(directions)=={(1,2,0),(2,0,1)}
    allpairs=set(map(frozenset,combinations(A,2)))
    verified={}
    for d1,d2 in product(directions, repeat=2):
        B=set()
        for d,r in ((1,d1),(2,d2)):
            for g,m in A:
                B.add(make((g,(m-d)%5),(g,(m+d)%5),(r[g],m)))
        assert len(B)==30
        B.update(make((0,m),(1,m),(2,m)) for m in range(5))
        assert len(B)==35 and all(len(C)==3 for C in B)
        seen=set()
        for T in B:
            for p in combinations(T,2):
                p=make(*p)
                assert p not in seen
                seen.add(p)
        assert seen==allpairs
        for s in range(5):
            assert {make(*(shifted(t,s) for t in C)) for C in B}==B
            assert {make(*(reflected(t,s,False) for t in C)) for C in B}==B
        verified[(d1,d2)]=B
    def perm(B,r):
        return {make(*((r[i],z) for i,z in C)) for C in B}
    reps=[]
    for pattern,B in verified.items():
        peers=[q for q,C in verified.items()
               if any(perm(B,r)==C for r in permutations(range(3)))]
        assert len(peers)==2 and len(set(a==b for a,b in peers))==1
        if pattern==min(peers):
            reps.append(pattern)
    assert sorted(a==b for a,b in reps)==[False,True]
    return len(verified),len(reps),sum(3*len(B) for B in verified.values())

def arithmetic():
    gl=lambda p,a:prod((p**a-p**i) for i in range(a))
    assert all(gl(p,a)%5 for p,lim in [(2,2),(3,3)] for a in range(1,lim+1))
    assert {a for a in range(1,9) if a*a%9==1}=={1,8}
    assert {f for f in (1,3) if (45-f)%4==0}=={1}
    assert {f for f in (1,3) if f%3==0}=={3}
    # Quotient 2-part can only be 1,2,4; 3-part only 1,3,9.
    cand={5*(2**i)*(3**j) for i in range(3) for j in range(3)}
    assert cand == {5,10,15,20,30,45,60,90,180}
    assert sorted(cand-{60,90,180}) == [5,10,15,20,30,45]
    # For regular order 45, each L quotient has 35 triples.
    assert comb(15,2)//3==35 and [s for s in [0,5] if (35-s)%3==0]==[5]
    assert comb(45,6)//comb(9,6)==96965
    assert [(96965-5-30*x)//45 for x in (1,4)]==[2154,2152]

if __name__=="__main__":
    arithmetic()
    print("verified linear group orders, involution profile arithmetic, and regular orbit counts")
    print("reflections on quotient elements, ordered same-shore arithmetic triples:",*replay_reflections())
    print("literal D30 quotient models, shore-equivalence classes, covered pairs:",*patterns())
