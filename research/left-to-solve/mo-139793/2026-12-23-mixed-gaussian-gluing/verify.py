from itertools import combinations, product
from collections import Counter

def gmul(x,y):
    a,b=x&1,x>>1
    c,d=y&1,y>>1
    return (a*c^b*d)|((a*d^b*c)<<1)
def tab(a,b,c,d):
    return tuple((gmul(a,x&3)^gmul(b,x>>2)) | ((gmul(c,x&3)^gmul(d,x>>2))<<2) for x in range(16))
def qmul(p,q):
    a,b,c,d=p; e,f,g,h=q
    z=(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
    assert all(x%2==0 for x in z)
    return tuple(x//2 for x in z) # doubled coordinates
def col(z):
    a,b,c,d=z
    w=(a-c,b-d,c+d,d-c)
    assert all(x%2==0 for x in w)
    return ((w[0]//2)%2)+2*((w[1]//2)%2), ((w[2]//2)%2)+2*((w[3]//2)%2)
I=tab(2,0,0,2)
P=[tab(1,0,0,1),tab(1,0,0,2),tab(2,0,0,2),tab(0,1,1,0)]
N=[tab(0,1,1,0),tab(1,3,3,2)]
gl2=sorted({tab(a,b,c,d) for a,b,c,d in product(range(2),repeat=4) if (a*d)^(b*c)})
G=[gl2,[tab(1,3*x,3*y,1) for x,y in product(range(2),repeat=2)],gl2,
   [tab(a,b,b,a) for a,b in [*product((1,2),(0,3)),*product((0,3),(1,2))]]]
W=[tuple(2*s if i==j else 0 for i in range(4)) for s in (-1,1) for j in range(4)]
W+=list(product((-1,1),repeat=4))
H=[]
for w in W:
    a,c=col(w)
    b,d=col(qmul((1,1,1,1),w))
    H.append(tab(a,b,c,d))
K=[[tab(a,b,b,a) for a,b in [(1,0),(2,0),(0,1),(0,2)]], sorted(set(H))]
assert [len(g) for g in G]==[6,4,6,8] and [len(k) for k in K]==[4,12]
def comp(t,u):
    return tuple(t[x] for x in u)
eye=tuple(range(16))
for A,AA in zip(P+N,G+K):
    assert eye in AA
    assert len(AA)==len(set(AA))
    for X in AA:
        assert sorted(X)==list(range(16))
        assert comp(X,I)==comp(I,X) and comp(X,A)==comp(A,X)
        assert all(comp(X,Y) in AA for Y in AA)
def graph_key(pts):
    return tuple(sorted(x+16*y for x,y in pts))
def stable(S,T):return all(T[x] in S for x in S)
# Build bases canonically by least vector first, deduplicating subspace.
bases={ (0,): () }
for _ in range(4):
    for V,b in list(bases.items()):
        for x in range(1,16):
            if x in V:continue
            U=tuple(sorted([*V,*[v^x for v in V]]))
            bases.setdefault(U,b+(x,))
assert Counter(len(b) for b in bases.values())=={0:1,1:15,2:35,3:15,4:1}
def span(bs):
    V=[0]
    for x in bs:V += [v^x for v in V]
    return V
def candidate_graphs(A,B):
    R=set()
    for D,b in bases.items():
        if not stable(D,I) or not stable(D,A): continue
        X=span(b)
        for c in product(range(1,16),repeat=len(b)):
            Y=span(c)
            if len(set(Y))!=len(Y): continue
            f=dict(zip(X,Y))
            if all(f[I[x]]==I[f[x]] and f[A[x]]==B[f[x]] for x in X):
                R.add(graph_key(f.items()))
    return R
def action(R,g,k):
    return graph_key((g[z&15],k[z>>4]) for z in R)
# Second enumeration groups RREF bases in the ambient graph space by pivots.
# This does not use basis choices or candidate maps computed above.
def rref_graphs():
    adm=[set() for _ in range(8)]
    for m in range(5):
        for piv in combinations(range(8),m):
            free=[[(i,j) for j in range(k+1,8) if j not in piv] for i,k in enumerate(piv)]
            entries=sum(free,[])
            for code in range(1<<len(entries)):
                rows=[1<<k for k in piv]
                for r,(i,j) in enumerate(entries):
                    if code>>r&1: rows[i]^=1<<j
                V=tuple(sorted(span(rows)))
                if len({z&15 for z in V})!=len(V) or len({z>>4 for z in V})!=len(V):continue
                VS=set(V)
                if any((I[z&15]+16*I[z>>4]) not in VS for z in rows):continue
                for i,A in enumerate(P):
                    for j,B in enumerate(N):
                        if all(A[z&15]+16*B[z>>4] in VS for z in rows):
                            adm[2*i+j].add(V)
    return adm
all_rref=rref_graphs()
total=0
for i,A in enumerate(P):
    for j,B in enumerate(N):
        R=candidate_graphs(A,B)
        assert R==all_rref[2*i+j],(i,j)
        gs=G[i]; ks=K[j]
        rem=set(R)
        orbits=Counter()
        reps=[]
        while rem:
            X=min(rem)
            orb={action(X,g,k) for g,k in product(gs,ks)}
            assert orb<=rem
            rem.difference_update(orb)
            orbits[len(X).bit_length()-1]+=1
            reps.append(X)
        fixed=[Counter(len(X).bit_length()-1 for X in R if action(X,g,k)==X) for g,k in product(gs,ks)]
        sums=[sum(c[d] for c in fixed) for d in range(5)]
        assert sums==[len(gs)*len(ks)*orbits[d] for d in range(5)]
        total+=sum(orbits.values())
        print(i,j, [sum(len(x)==1<<d for x in R) for d in range(5)], [orbits[d] for d in range(5)], sums)
        print("reps",reps)
print("mixed",total,"rank-four incl 9+3 pure",total+12)
