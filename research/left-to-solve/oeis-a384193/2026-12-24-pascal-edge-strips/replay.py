"""Independent literal honeycomb replay versus packed triangular recurrence."""
from collections import Counter
from math import comb

D, T, LITERAL_N = 256, 1024, 80
MASK = (1 << (D + 1)) - 1
expected = [1,3,5,13,17,59,81,219,257,899,1301,3381,4357,15245,20753,56123,65809,
            230331,332049,867227,1118465,3914627,5312837,14400365,16847169,58964835,
            85266693,221592365,285561153,999119715,1358954837,3674219349,4312076629,
            15094059861]

def choose_mod2(n, k):
    return comb(n, k) & 1 if 0 <= k <= n else 0

def truth(a,b,c):
    return (a & ~b & ~c) | (~a & b & ~c) | (~a & ~b & c)

def new_triangle_rows(rows):
    nxt = []
    for i in range(D+1):
        p = rows[i-1] if i >= 1 else 0
        q = rows[i-2] if i >= 2 else 0
        a,b,c = p<<1,q<<2,p<<2
        d,e,f,g = rows[i],rows[i]<<1,p,q<<1
        nxt.append((a ^ truth(truth(a,b,c), truth(a,d,e), truth(a,f,g))) & MASK)
    return nxt

def new_literal_sites(live):
    hits = Counter()
    for x,y,z in live:
        s = x+y+z
        assert s in (0,1)
        Q = 1 if s==0 else -1
        hits[x+Q,y,z] += 1
        hits[x,y+Q,z] += 1
        hits[x,y,z+Q] += 1
    return live ^ {u for u,cnt in hits.items() if cnt == 1}

literal = {(0,0,0)}
rows = [1] + [0]*D
Vs, Ws, Ps = [], [], []
lit_compares = named_rows = edge_comparisons = 0
for n in range(T+1):
    if n <= LITERAL_N:
        assert all(x+y+z == 0 for x,y,z in literal)
        literal_packed = [0]*(D+1)
        for x,y,z in literal:
            i,j = y+n,n-x
            assert 0 <= i <= D and 0 <= j <= D and z == j-i
            literal_packed[i] |= 1<<j
        assert literal_packed == rows
        lit_compares += 1
        for t in (2*n,2*n+1):
            if t < len(expected):
                s = sum(1<<(x-y) for x,y,z in literal if z==0 and x>=y)
                assert s == expected[t], (t,s)
                named_rows += 1
            literal = new_literal_sites(literal)

    pas = rows[0]
    v = sum(((rows[i]>>1)&1) << i for i in range(D+1))
    w = rows[1]
    assert pas == sum(choose_mod2(n,j) << j for j in range(D+1))
    assert pas == sum((rows[i]&1)<<i for i in range(D+1))
    m = n//2
    for i in range(D+1):
        assert (v>>i)&1 == (choose_mod2(m+(i%2==0),i//2) if n%2 else 0)
        edge_comparisons += 1
    Vs.append(v)
    Ws.append(w)
    Ps.append(pas)
    rows = new_triangle_rows(rows)

individual_periods=0
for i in range(D+1):
    k = (i//2).bit_length()
    P = 2<<k
    v = [r>>i&1 for r in Vs]
    assert all(v[n]==v[n+P] for n in range(T+1-P))
    assert any(v[n]!=v[n+P//2] for n in range(P))
    individual_periods += 1

west_matches = joint_dyadics = 0
for k in range(1,9):
    P = 1<<k
    mask = (1<<P)-1
    assert (Ws[P-1] & mask) == (1|sum(1<<j for j in range(1,P,2)))
    assert (Ws[P] & mask) == (mask ^ 3)
    for n in range(P-1,T+1-P):
        assert (Ws[n]&mask)==(Ws[n+P]&mask)
        assert (Ps[n]&mask)==(Ps[n+P]&mask)
        west_matches += P
    witness = (Ps[P] ^ Ps[P+P//2]) & (1<<(P//2))
    assert witness
    joint_dyadics += 1

# In the finite packed rectangle, all these windows include the complete V strip.
sum_checks = 0
for h in range(8):
    assert sum(r.bit_count() for r in Vs[:2**(h+1)]) == 2*3**h+1
    sum_checks += 1

print(f"3D literal/packed equality: {lit_compares} full even-time states, each {(D+1)**2} fixed window positions")
print(f"Held OEIS prefix: matched all {named_rows} rows (original time t=0..33)")
print(f"South-strip binomial comparisons: {edge_comparisons}; exact-period arithmetic replays: {individual_periods}; aggregate counts: {sum_checks}")
print(f"West-strip verified dyadic widths: {joint_dyadics}; periodic position comparisons: {west_matches}")
