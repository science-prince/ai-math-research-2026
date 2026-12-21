from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

@cache
def matching(k, a):
    if k == 1:
        assert a == 0
        return ((0,1),)
    m = matching(k-1, a >> 1)
    v = 2*k-3
    if a & 1:
        return m + ((v+1,v+2),)
    e = next(e for e in m if v in e)
    x = e[0] if e[1] == v else e[1]
    return tuple(t for t in m if t != e) + ((x,v+1),(v,v+2))

def connected(k, m, n):
    p = list(range(2*k))
    def r(x):
        while x != p[x]:
            p[x] = p[p[x]]
            x = p[x]
        return x
    for x,y in m+n:
        p[r(x)] = r(y)
    return all(r(x)==r(0) for x in range(2*k))

def gf2_rank(rows):
    b = {}
    for z in rows:
        while z:
            i = z.bit_length()
            if i not in b:
                b[i] = z
                break
            z ^= b[i]
    return len(b)

def layer(k):
    masks = [sum(1<<a for a in x) for x in combinations(range(2*k),k)]
    return masks, {x:i for i,x in enumerate(masks)}

def transpose_matching(m, idx):
    return sum(1<<idx[sum(1<<a for a in x)] for x in product(*m))

rng = Random(835)
for k in (2,4,6):
    blocks, idx = layer(k)
    mask = (1<<(2*k))-1
    A = []
    for x in blocks:
        b0 = [a for a in range(2*k) if x>>a&1]
        b1 = [a for a in range(2*k) if not(x>>a&1)]
        A.append(sum(1<<idx[x^(1<<a)^(1<<b)] for a in b0 for b in b1))
    J = [a^A[idx[x^mask]] for a,x in zip(A,blocks)]
    h, j = gf2_rank(A), gf2_rank(J)
    assert h==comb(2*k-2,k-1) and h-2*j==1<<(k-1)
    assert all(z.bit_count()%8==0 for z in J)
    for i in range(512):
        z = 0
        for x in rng.sample(J, min(len(J),12)):
            z ^= x
        assert z.bit_count()%8==0
    print('binary ranks',k,h,j,h-2*j)

for k in (2,4,6,8):
    blocks,idx=layer(k)
    d=1<<(k-1); mask=d-1
    T=[transpose_matching(matching(k,a),idx) for a in range(d)]
    for a in range(d):
        for b in range(d):
            t=(T[a]&T[b]).bit_count()
            assert t%2==0 and (t//2)%2==int(a^b==mask)
    if k >= 4:
        for i in range(256):
            sel=set(rng.sample(range(d),min(i%d,20)))
            z=0
            for a in sel: z ^= T[a]
            assert z.bit_count()%4==0
            q=(z.bit_count()//4)%2
            assert q==sum(a<(a^mask) and (a^mask) in sel for a in sel)%2
    if k == 2:
        S=[sum(1<<idx[(1<<a)+(1<<b)] for a,b in ((0,1),(2,3))),
           sum(1<<idx[(1<<a)+(1<<b)] for a,b in ((0,2),(1,3))),
           sum(1<<idx[(1<<a)+(1<<b)] for a,b in ((0,3),(1,2)))]
        score= [[(z&t).bit_count()//2%2 for t in T] for z in S]
        assert all(sum(x[a]*y[a^mask] for a in range(d))%2==(i!=j)
                   for i,x in enumerate(score) for j,y in enumerate(score))
    print('literal matching Gram',k,d*d)

k=16; d=1<<(k-1); mask=d-1
for a in range(d):
    assert connected(k, matching(k,a),matching(k,a^mask))
    assert not connected(k, matching(k,a),matching(k,a^mask^1))
    assert not connected(k, matching(k,a),matching(k,a^mask^(1<<(k-2))))
H=comb(30,15); N=comb(32,16); b=N//17
assert N==17*b and b%4==2 and ((k-1)*b//2)%2==1 and (k*b//4)%2==0
print('k16 all complementary and two classes noncomplementary unions',d,2*d)
print('k16 exact H,Hfix,J,quotient,blocks/class',H,(H+d)//2,(H-d)//2,d,b)
