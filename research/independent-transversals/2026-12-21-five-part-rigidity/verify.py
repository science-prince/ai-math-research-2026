from fractions import Fraction as F
from collections import Counter
from itertools import combinations, product
import random

V = tuple(range(5))
P = tuple(combinations(V,2))
pairs = tuple(combinations(V,3))
edge = lambda i,j: tuple(sorted((i,j)))
zero_wedge = Counter()
strict = Counter()
for mask in range(1<<10):
    G = {e for n,e in enumerate(P) if (mask>>n)&1}
    h = len(G)
    D = [sum(i in e for e in G) for i in V]
    w = sum(d*(d-1)//2 for d in D)
    s = sum(d*(d-1)*(d-2)//6 for d in D)
    m = sum(not (set(a)&set(b)) for a,b in combinations(G,2))
    l = sum(len({i,j,k,t})==4 and edge(i,k) in G and edge(j,t) in G
            for i,j in G for k in V for t in V)
    j = 0
    for i in V:
        for x,y in combinations([u for u in V if edge(i,u) in G],2):
            j += tuple(v for v in V if v not in (i,x,y)) in G
    t = sum(all(e in G for e in combinations(H,2)) for H in pairs)
    i5 = int(h==0)
    i4 = sum(not any(k not in e for e in G) for k in V)
    low = 6*i5+6*h+3*l+2*s+4*j-6-6*m-4*w
    assert low>=0
    strict['Wu strict'] += low>0
    if not t:
        strict['triangle-free masks'] += 1
        new = 75*i5+66*h+36*l+56*j+28*s-60-72*m-50*w-3*i4
        assert new>=0
        strict['ratio strict triangle-free'] += new>0
        if w and not low:
            assert j==w==1 and h==3 and sorted(D)==[1,1,1,1,2]
            zero_wedge['Wu zero wedge'] += 1
        if w and not new:
            assert j==w==1 and h==3 and sorted(D)==[1,1,1,1,2]
            zero_wedge['ratio zero wedge'] += 1
assert zero_wedge == Counter({'Wu zero wedge':30, 'ratio zero wedge':30})
print('1,024 literal patterns:', dict(strict), dict(zero_wedge))

def v(d,i,p): return 2*d*i+p
def itcounts(d,G):
    cells = [tuple(v(d,i,x) for x in range(2*d)) for i in V]
    tally = dict()
    def valid(C):
        return sum(all(edge(x,y) not in G for x,y in combinations(X,2))
                   for X in product(*(cells[i] for i in C)))
    tally[4] = sum(valid(C) for C in combinations(V,4))
    tally[5] = valid(V)
    return tally[4],tally[5]

def data(d,G):
    # All cross degrees in units d; exactly compute the independent endpoint moments.
    raw = [[0]*5 for _ in range(10*d)]
    e = Counter()
    for x,y in G:
        i,j=x//(2*d),y//(2*d)
        assert i!=j
        raw[x][j]+=1
        raw[y][i]+=1
        e[edge(i,j)] += 1
    assert all(sum(r)<=d for r in raw)
    p={ij:F(e[ij],4*d*d) for ij in P}
    c={ij:max(F(0),p[ij]-F(1,4)) for ij in P}
    C={}
    for i,j in P:
        C[i,j]=sum(F(raw[x][j]*raw[y][i],4*d**4) for x in range(2*d*i,2*d*(i+1))
                   for y in range(2*d*j,2*d*(j+1)) if (x,y) not in G)
        extra=F(sum(raw[x][j]*(d-raw[x][j]) for x in range(2*d*i,2*d*(i+1)))+
                 sum(raw[y][i]*(d-raw[y][i]) for y in range(2*d*j,2*d*(j+1))),8*d**3)
        assert C[i,j]>=4*p[i,j]**2-p[i,j]+extra
    W={}
    penalty=F(0)
    for H in pairs:
        z=F(0)
        for i in H:
            j,k=[t for t in H if t!=i]
            z+=sum(F(raw[x][j]*raw[x][k],8*d**3) for x in range(2*d*i,2*d*(i+1)))
        assert z<=F(3,16)
        assert sum(C[ij]-c[ij] for ij in combinations(H,2))>=2*z-F(3,16)
        lm=tuple(i for i in V if i not in H)
        W[lm]=z
        penalty+=c[lm]*z
    assert sum(c.values())<=F(1,2)
    assert F(56,3)*penalty<=3*sum(C.values())
    triangle = False
    for i,j in P:
        if triangle: break
        for x,y in G:
            if x//(2*d)!=i or y//(2*d)!=j: continue
            for k in V:
                if k==i or k==j: continue
                if any(edge(x,z) in G and edge(y,z) in G
                       for z in range(2*d*k,2*d*(k+1))):
                    triangle=True; break
            if triangle: break
    return triangle,sum(i>0 for i in c.values()),any(i>F(9,56) for i in W.values())

def putComplete(d,G,i,j,sideI,sideJ):
    G.update(edge(v(d,i,x),v(d,j,y)) for x in sideI for y in sideJ)

def tight(d,parts):
    G=set()
    for i,j in zip(parts,parts[1:]+parts[:1]):
        putComplete(d,G,i,j,range(d),range(d,2*d))
    return G

def heavyFixture(d,high):
    G=set()
    # Use support d+1 and make an all-but-matching d-regular interface.
    if high:
        for x in range(d+1):
            for y in range(d+1):
                if x!=y: G.add(edge(v(d,0,x),v(d,1,y)))
        for i,j in combinations([2,3,4],2):
            for s in [0,1]:
                for x in range(d):
                    for t in range(d//2):
                        G.add(edge(v(d,i,s*d+x),v(d,j,(1-s)*d+(x+t)%d)))
    else:
        for x in range(2*d):
            for t in range(d):
                G.add(edge(v(d,0,x),v(d,1,(x+t)%(2*d))))
        G |= tight(d,[2,3,4])
    return G

specs = [(d,tight(d,list(V)),True,'tight cycle') for d in (1,2,3,4,5)]
specs += [(d,heavyFixture(d,hi),False,'heavy high' if hi else 'heavy low')
          for d in (2,4,8) for hi in (False,True)]
for d,G,eq,label in specs:
    tri,he,high = data(d,G)
    assert not tri
    a4,a5=itcounts(d,G)
    assert a5>=2*d**5 and (a5==2*d**5)==eq
    assert 25*a5>=2*d*a4 and (25*a5==2*d*a4)==eq
    print(label,d,'A4/A5',a4,a5,'heavy',he,'high triple',high)

rnd = random.Random(25104)
tab=Counter()
for i in range(180):
    d=1+i%3
    # Alternate between arbitrary and bipartite conflict graphs.
    E = [edge(x,y) for x,y in combinations(range(10*d),2)
         if x//(2*d)!=y//(2*d) and (i%2==0 or (x-y)%2==1)]
    rnd.shuffle(E)
    G=set(); rem=[d]*(10*d)
    for x,y in E:
        if rem[x] and rem[y] and rnd.randrange(10)>i%5:
            G.add((x,y)); rem[x]-=1; rem[y]-=1
    tri,he,high=data(d,G)
    a4,a5 = itcounts(d,G)
    assert a5>=2*d**5
    if not tri: assert 25*a5>=2*d*a4
    tab['random graphs']+=1
    tab['rainbow triangle']+=tri
    tab['three-way heavy high branch']+=bool(he and high)
print(dict(tab))
