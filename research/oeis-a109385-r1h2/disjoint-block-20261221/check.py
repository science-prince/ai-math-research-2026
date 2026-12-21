#!/usr/bin/env python3
"""Exact independent checks for the A109385 H2 disjoint-block checkpoint."""
from itertools import product
from functools import cache

FREE = -1

@cache
def masks(n):
    out = {}
    for p in product((0, 1, FREE), repeat=n):
        out[p] = sum(1 << x for x in range(1 << n)
                     if all(b == FREE or (x >> i) & 1 == b for i, b in enumerate(p)))
    return out

@cache
def tested_faces(n):
    mot = masks(n)
    return [(p, mask, tuple(mot[p[:i] + (FREE,) + p[i+1:]]
                            for i,b in enumerate(p) if b != FREE))
            for p,mask in mot.items()]

@cache
def primes(n, truth):
    return frozenset(p for p,m,parents in tested_faces(n)
                     if truth & m == m and all(truth & pp != pp for pp in parents))

@cache
def choose_row(n):
    row=[1]
    for k in range(1,n+1):
        row.append(row[-1]*(n-k+1)//k)
    return tuple(row)

def face_weight(n, a, b):
    return choose_row(n)[a] * choose_row(n-a)[b-a]

@cache
def symmetric_opt(n):
    # dp[r] is the best score using ranks 0,...,r-1.
    dp = [0]*(n+2)
    for r in range(1,n+2):
        end = r-1
        dp[r] = max(dp[r-1],
                    max(dp[max(0,a-1)] + face_weight(n,a,end) for a in range(r)))
    return dp[-1]

def runs_score(n,ranks):
    score=0
    a=None
    for i in range(n+2):
        if (ranks >> i)&1:
            if a is None:
                a=i
        elif a is not None:
            score+=face_weight(n,a,i-1)
            a=None
    return score

def direct_symmetric_truth(n,ranks):
    return sum(1 << x for x in range(1<<n) if (ranks >> x.bit_count())&1)

def h_output_table(a,b,h,g):
    return sum(1 << (x | (y << a)) for y in range(1 << (b-1)) for x in range(1 << a)
               if (g >> (((h >> x) & 1) | (y << 1))) & 1)

def expected_composed(a,b,h,g):
    complement = ((1 << (1 << a)) - 1)^h
    inner = {0:primes(a,complement), 1:primes(a,h), FREE:{(FREE,)*a}}
    return frozenset(q+p[1:] for p in primes(b,g) for q in inner[p[0]])

def growth_test(a,b):
    # This integer comparison certifies that the telescoped insertion lower
    # bound S(a+b-1)/S(a) is at least S(b); a>=b.
    return (3**(b-1)*(a+1)*(a+2) -
            symmetric_opt(b)*(a+b)*(a+b+1))

def section_projection_check():
    cases=0
    for n in range(1,5):
        for t in range(1<<(1<<n)):
            a,b=(sum(1<<x for x in range(1<<(n-1)) if (t>>(2*x+bit))&1)
                 for bit in (0,1))
            projected=[p[1:] for p in primes(n,t)]
            assert len(set(projected))==len(projected)
            assert set(projected)==primes(n-1,a)|primes(n-1,b)|primes(n-1,a&b)
            cases+=1
    print("section-projection union, all truth sets n=1..4:",cases)

def fully_binate(n,t):
    for i in range(n):
        pairs={((t >> x)&1,(t >> (x | (1 << i)))&1)
               for x in range(1 << n) if not (x >> i)&1}
        if not {(0,1),(1,0)} <= pairs:
            return False
    return True

def ends_in_orientation(n,t,ps,m):
    for p in ps:
        low = sum((b if b != FREE else (m>>i)&1)<<i for i,b in enumerate(p))
        high = sum((b if b != FREE else 1-((m>>i)&1))<<i for i,b in enumerate(p))
        for i,b in enumerate(p):
            if b==FREE:
                continue
            endpoint = low if b!=((m>>i)&1) else high
            if (t >> (endpoint ^ (1<<i))) & 1:
                return False
    return True

def check():
    rank_checks=0
    for n in range(1,14):
        s=0
        for ranks in range(1<<(n+1)):
            w=runs_score(n,ranks)
            s=max(s,w)
            if n<=8:
                assert len(primes(n,direct_symmetric_truth(n,ranks)))==w,(n,ranks)
                rank_checks+=1
        assert s==symmetric_opt(n),(n,s,symmetric_opt(n))
    print("rank-word DP vs direct prime-face checks (all words, n=1..8):",rank_checks)
    print("rank-word DP vs independent enumeration: all words n=1..13")
    print("S(1)..S(11):", [symmetric_opt(i) for i in range(1,12)])
    assert [symmetric_opt(i) for i in range(1,12)] == [1,2,6,13,32,92,218,576,1698,4300,11770]
    for n in range(1,5):
        largest=max(len(primes(n,t)) for t in range(1<<(1<< n)))
        assert largest==symmetric_opt(n)
        print(f"all {(1<<(1<<n))} truth sets in dimension {n}: maximum {largest}")
    section_projection_check()
    for b,edge in {3:8,4:6,5:6,6:7,7:7,8:8,9:9}.items():
        assert growth_test(edge,b)>0
        print(f"growth closes (a,b)=({edge},{b}), exact numerator={growth_test(edge,b)}")
        for a in range(b,edge):
            d=symmetric_opt(a+b-1)-symmetric_opt(a)*symmetric_opt(b)
            print(f"  direct margin ({a},{b}): {d}")
            assert (d>0 or (a,b)==(3,3) and d==-4)
    assert 12*symmetric_opt(10)<3**10
    errors = [(a,b) for a in range(1,251) for b in range(1,a+1)
              if symmetric_opt(a+b-1) < symmetric_opt(a) * symmetric_opt(b)]
    assert errors == [(3,3)],errors
    print("spot check symmetric product comparison: 31,375 size pairs, sole failure (3,3)")
    for a,b in product((2,3),repeat=2):
        tested=0
        max_val=0
        best_pair=None
        for h in range(1,(1 << (1 << a))-1):
            for g in range(1 << (1 << b)):
                f=h_output_table(a,b,h,g)
                exp=expected_composed(a,b,h,g)
                actual=primes(a+b-1,f)
                assert exp==actual,(a,b,h,g,exp,actual)
                tested+=1
                if len(actual)>max_val:
                    best_pair=(h,g)
                max_val=max(max_val,len(actual))
        expected_tested=((1 << (1 << a))-2)*(1 << (1 << b))
        assert tested==expected_tested
        print(f"all {tested} substitution pairs, inner a={a}, outer b={b}: maximum {max_val}, first h,g={best_pair}")
    for n in range(4,9):
        f = 0
        for x in range(1<<n):
            u,v,w = (x&1), ((x>>1)&1), ((x>>2)&1)
            f |= ((u | (v ^ w)) ^ ((x >> 3).bit_count() % 2)) << x
        p=primes(n,f)
        assert len(p)==5*2**(n-4)
        assert fully_binate(n,f)
        assert not any(ends_in_orientation(n,f,p,m) for m in range(1<<n))
        print(f"non-signable witness n={n}: {len(p)} maximal faces, binate, no exposed-endpoint orientation")
    print("PASS all independent exact checks.")

if __name__ == '__main__':
    check()
