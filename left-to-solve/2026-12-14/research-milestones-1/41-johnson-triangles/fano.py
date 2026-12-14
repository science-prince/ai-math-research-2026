"""Exact local dart audit, Johnson graphs J(8,6) = J(8,2), Fano exchange."""
from itertools import combinations as combos, permutations as perms
from collections import Counter
from math import comb
B=tuple(range(8))
def mul(a,b):
    z=0
    while b:
        if b&1:z ^= a
        b >>= 1
        a <<= 1
        if a>=8:a ^= 11 # T^3+T+1
    return z
def pw(a,e):
    y=1
    for _ in range(e):y=mul(y,a)
    return y
def inv(a):
    assert a!=0
    return pw(a,6)
def ratio(a,b):
    return mul(a,inv(b))
R={pw(2,e) for e in [1,2,4]}
assert R=={2,4,6} and {inv(i) for i in R} == {3,5,7}
assert {inv(x^1) for x in R}==R
def pos(i,j,k):
    return ratio(i^k,i^j) in R
def fano(i,j,k,l):
    return inv(i^j)^inv(i^k)^inv(i^l)==0
def V(i,j):
    return tuple(sorted((i,j)))
def darts(F):
    return Counter((x,y) for a,b,c in F for x,y in [(a,b),(b,c),(c,a)])
def links(F):
    L={}
    for a,b,c in F:
        for x,y,z in [(a,b,c),(b,c,a),(c,a,b)]:
            assert y not in L.setdefault(x,{})
            L[x][y]=z
    return L
def cycle(P):
    assert set(P)==set(P.values())
    start=next(iter(P)); x=start; out=[]
    while x not in out:
        out.append(x);x=P[x]
    assert x==start and len(out)==len(P)
    return out
def match(i,j,k):
    return i^inv(inv(i^j)^inv(i^k))
def verify():
    OLD=[];NEW=[]
    for i,j,k in combos(B,3):
        if not pos(i,j,k): j,k=k,j
        assert pos(i,j,k) and pos(j,k,i) and pos(k,i,j)
        assert not (pos(i,k,j) or pos(k,j,i) or pos(j,i,k))
        OLD.append((V(i,j),V(i,k),V(j,k)))
    for i in B:
        for j,k,l in combos([v for v in B if v!=i],3):
            if not fano(i,j,k,l):continue
            if not pos(i,j,k):j,k=k,j
            assert pos(i,j,k) and pos(i,k,l) and pos(i,l,j)
            NEW.append((V(i,j),V(i,k),V(i,l)))
    assert len(OLD)==len(NEW)==56
    assert darts(OLD)==darts(NEW)
    assert max(darts(OLD).values())==1
    op=links(OLD); np=links(NEW)
    all_compressed=[]
    for i,j in combos(B,2):
        rem=set(B)-{i,j}
        a={k:match(i,j,k) for k in rem};b={k:match(j,i,k) for k in rem}
        assert all(a[a[k]]==b[b[k]]==k and len({k,a[k],b[k]})==3 for k in rem)
        x=V(i,j)
        # x->y is old outgoing ; reverse old corner becomes incoming z->x.
        invnp={z:y for y,z in np[x].items()}
        P={y:invnp[z] for y,z in op[x].items()}
        path=cycle(P)
        assert len(path)==6
        compressed=[next(iter(set(y)-{i,j})) for y in path]
        for k,l in zip(compressed,compressed[1:]+compressed[:1]):
            assert l in (a[k],b[k])
        all_compressed.append((x,compressed))
    # With K3 as the individual clique, the other face is just its reverse.
    full=NEW+[(a,c,b) for a,b,c in OLD]
    D=darts(full); routes=links(full)
    vertices=list(combos(B,2))
    want=Counter((a,b) for a,b in perms(vertices,2) if len(set(a)&set(b))==1)
    assert D==want
    assert len(routes)==28 and all(len(cycle(P))==12 for P in routes.values())
    v,e,f=len(vertices),len(D)//2,len(full)
    g=(2-v+e-f)//2
    assert (v,e,f,g)==(28,168,112,15)
    print('GF(8) old/new oriented triangles:',len(OLD),len(NEW))
    print('identical old/new darts:',len(darts(NEW)),'; compressed links:',len(all_compressed),'cycles of length 6')
    print('compressed example',all_compressed[0])
    print('J(8,6) all darts:',len(D),'; vertex links: 28 cycles of length 12; V E F g',v,e,f,g)
    return OLD,NEW
def arithmetic():
    hit=[]
    for n in range(8,20160+8):
        A=n%12==8 and all(comb(n-i,6-i)%comb(8-i,6-i)==0 for i in range(6))
        B=n%12==8 and n%5 in (0,3,4) and n%7 in (1,2,3,4,5)
        assert A==B
        if A:
            assert (n-7)*comb(n,6)%2==0
            if n<428:hit.append(n)
    print('admissible n mod 420:',hit,'; count',len(hit))
    assert len(hit)==15
if __name__=='__main__':
    verify()
    arithmetic()
