from itertools import combinations, product
from collections import Counter

def fwht(a):
    a=list(a)
    r=1
    while r<len(a):
        for x in range(0,len(a),2*r):
            for i in range(x,x+r):
                u,v=a[i],a[i+r]
                a[i],a[i+r]=u+v,u-v
        r*=2
    return a

def verify(k):
    N=1<<k
    full=N-1
    masks=[full^(1<<i)^(1<<j) for i,j in combinations(range(k),2)]
    triples=0
    for x,y,z in combinations(masks,3):
        assert len({0,x,y,z,x^y,x^z,y^z,x^y^z})==8
        triples+=1
    def pm(i,j):return full^(1<<i)^(1<<j)
    h1,h2,h3,h4=pm(0,1),pm(2,3),pm(0,2),pm(1,3)
    W=h1^h2
    assert W==h3^h4==15
    def parity(x):return x.bit_count()&1
    C=[(2+parity(x&h3)) if parity(x&W) else parity(x&h1) for x in range(N)]
    assert list(sorted(Counter(C).values()))==[N//4]*4
    assert all(C[x]==C[x^full] for x in range(N))
    edges=0
    for x in range(N):
        for i in range(k):
            if not (x>>i)&1:
                assert C[x]!=C[x^(1<<i)]
                edges+=1
    trans=[fwht([int(a==b) for a in C]) for b in range(4)]
    nonzero=[]
    for h in masks:
        c=[(i,v[h]) for i,v in enumerate(trans) if v[h]]
        if c:
            assert len(c)==2 and sorted(v for i,v in c)==[-N//4,N//4]
            # G on this near cube is a parity split that negates the
            # prescribed high Fourier sign; this tests only that equation.
            gmask=(1<<(k-2))-1
            j=0 if c[0][1]<0 else 1
            G=[c[parity(y)^j][0] for y in range(gmask+1)]
            for i,v in c:
                assert v==-2*fwht([int(y==i) for y in G])[gmask]
            nonzero.append(h)
    assert set(nonzero)=={h1,h2,h3,h4}
    print(f'k={k} masks={len(masks)} independent_triples={triples} equality_cube_edges={edges} nonzero_near_masks={len(nonzero)}')
for k in (8,10,12,16):
    verify(k)

profiles=0
for s in (3,5,7,9,11,13,15):
    for i,j in combinations(range(s),2):
        attained=[]
        for a,b in product((0,1),repeat=2):
            x=(b<<i)|(a<<j)
            attained.append(((x&~(1<<i)).bit_count()%2,(x&~(1<<j)).bit_count()%2))
        assert len(set(attained))==4
        profiles+=1
assert profiles==308
print(f'single-extension parity pairs={profiles}; k=16 ordered near profiles: {16*15} with at most {2*4} dichromatic')
