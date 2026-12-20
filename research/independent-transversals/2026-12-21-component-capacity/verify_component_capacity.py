from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random
TRI = [tuple((i+j)%6 for j in (0,1,3)) for i in range(6)] + [(0,2,4),(1,3,5)]
MIX = [(0,0,1,1),(2,2,3,3),(4,4,5,5),(0,2,4),(0,3,5),(1,2,5),(1,3,4)]

def exact(n, q, cols):
    rows = [[j for j,col in enumerate(cols) for p in col if p==i] for i in range(n)]
    assert all(len(row)==q for row in rows)
    ways = {0:1}
    for row in rows:
        nxt = defaultdict(int)
        for j, multiplicity in Counter(row).items():
            bit = 1 << j
            for used, count in ways.items():
                if not used & bit:
                    nxt[used|bit] += multiplicity*count
        ways = nxt
    return sum(ways.values())

def cert(n, q, cols):
    bound = F(q**(n*q))
    for col in cols:
        c, k = len(col), len(set(col))
        assert 0 < c <= q and k > 0
        bound *= F(k*q-c,k*q)**(k*q-c)/F(q-c,q)**(q-c)
    return bound

def count_literal(n, cols):
    vertices = [[(j,k) for j,col in enumerate(cols) for k,p in enumerate(col) if p==i]
                for i in range(n)]
    edges = {((j,k),(j,l)) for j,col in enumerate(cols)
             for k,a in enumerate(col) for l,b in enumerate(col) if a!=b}
    return sum(not any((x,y) in edges for i,x in enumerate(t) for y in t[i+1:])
               for t in product(*vertices))

for colset, expected in ((TRI,452),(MIX,288)):
    cnt = exact(6,4,colset)
    assert cnt == expected == count_literal(6,colset)
    assert all(sum(i!=j for j in col)==2 for col in colset for i in col)
    assert all(any(i in col and j in col for col in colset)
               for i in range(6) for j in range(i))
    assert cnt**4 >= cert(6,4,colset) > 128**4
assert cert(6,4,MIX) == (F(19683,8192)*64)**4

rng = Random(122140)
random_count, brute_count = 0, 0
for n in range(2,7):
    for d in range(1,5):
        q = 2*d
        for rep in range(12):
            pool = [i for i in range(n) for _ in range(q)]
            rng.shuffle(pool)
            cols = []
            while pool:
                c = rng.randint(1, min(len(pool), q))
                cols.append(tuple(pool[-c:]))
                del pool[-c:]
            count = exact(n,q,cols)
            assert count**q >= cert(n,q,cols)
            random_count += 1
            if n<=4 and rep<3:
                assert count == count_literal(n,cols)
                brute_count += 1
assert 15**33 < 2**8 * 5**3 * 11**33
assert 6**25 < 96 * 5**25
def log_lower(t, terms):
    return 2*sum((t**(2*j+1)/(2*j+1) for j in range(terms)),F())
assert log_lower(F(1,3),3)==F(842,1215)>F(693,1000)
assert log_lower(F(1,2),4)==F(7379,6720)>F(1097,1000)
assert log_lower(F(2,3),4)==F(122492,76545)>F(8,5)
assert F(25,36)<F(7,10)
print('fixtures: 452, 288; mixed lower bound 19683/128; exact scalar checks OK')
print(random_count, 'exact profile inequalities;', brute_count, 'additional literal enumerations')
