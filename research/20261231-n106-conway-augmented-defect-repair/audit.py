#!/usr/bin/env python3
"""Exact rational reconstruction of the augmented-rank repair.
No Conway-99 existence data; tests use the Petersen and Hoffman–Singleton graphs.
"""
from fractions import Fraction as F
from itertools import combinations

def tr(A):
    return list(map(list,zip(*A)))
def mm(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def ma(A,B,sign=1):
    return [[a+sign*b for a,b in zip(x,y)] for x,y in zip(A,B)]
def select(A):
    if not A:
        return [], F(1)
    basis=[]; selected=[]; product=F(1)
    for i,r in enumerate(A):
        w=list(map(F,r))
        for j,v in basis:
            c=w[j]
            if c:
                w=[x-c*y for x,y in zip(w,v)]
        nz=next((j for j,x in enumerate(w) if x),None)
        if nz is not None:
            p=w[nz]
            basis.append((nz,[x/p for x in w]))
            selected.append(i)
            product*=p
    return selected,product  # up to column permutation, determinant for square basis
def solve(A,B):
    n=len(A)
    L=[list(map(F,a+b)) for a,b in zip(A,B)]
    for col in range(n):
        p=next(i for i in range(col,n) if L[i][col])
        L[col],L[p]=L[p],L[col]
        c=L[col][col]
        L[col]=[a/c for a in L[col]]
        for i in range(n):
            if i!=col and (c:=L[i][col]):
                L[i]=[a-c*b for a,b in zip(L[i],L[col])]
    return [a[n:] for a in L]
def block(E,U,V):
    return [[E[i][j] for j in V] for i in U]
def adj(G):
    return [[int(j in row) for j in range(len(G))] for row in G]
def audit(G,H,k,mu,details=False):
    n=len(G); assert mu*(n-1)==k*k
    D=[i for i,row in enumerate(G) if len(row)<k]; R=[i for i in range(n) if i not in D]
    d=len(D); assert d and all(len(row)<=k for row in G)
    e=[k-len(G[i]) for i in D]
    A=adj(G); C=block(A,R,R); X=block(A,R,D); B=block(A,D,D)
    E=[[mu+(k-mu)*(i==j)-int(j in G[i])-len(G[i]&G[j]) for j in range(n)] for i in range(n)]
    assert min(map(min,E))>=0 and not any(map(any,block(E,R,R)))
    Q=block(E,R,D); T=block(E,D,D)
    XA=X+[[1]*d]; QA=Q+[e]
    rind,det=select(XA)
    assert mm(XA,tr(QA))==mm(QA,tr(XA))
    if len(rind)<d:
        return False,len(select(X)[0]),len(rind)
    M=solve([XA[i] for i in rind],[QA[i] for i in rind])
    assert mm(XA,M)==QA and M==tr(M)
    assert ma(ma(ma(mm(M,M),mm(B,M)),mm(M,B)),M)==T
    assert all(x.denominator==1 for row in M for x in row)
    Bnew=ma(B,M)
    assert Bnew==block(adj(H),D,D)  # Generated target, not used to recover M.
    outgoing=[(D[i],D[j]) for i,j in combinations(range(d),2) if M[i][j] == -1]
    incoming=[(D[i],D[j]) for i,j in combinations(range(d),2) if M[i][j] == 1]
    assert len(incoming)-len(outgoing)==sum(e)//2
    if details:
        private=[D[j] for j in range(d) if any(sum(row)==1 and row[j] for row in X)]
        print(f"k={k}, mu={mu}, n={n}, deficit={sum(e)}, edges={sum(map(len,G))//2}->{sum(map(len,H))//2}, D={D}, ranks plain/aug={len(select(X)[0])}/{len(rind)}, det_abs={abs(det)}")
        print(f"  unit columns={private}; pivot rows=" + str([R[i] if i<len(R) else "sum" for i in rind]))
        print(f"  add={incoming}; delete={outgoing}")
    return True,len(select(X)[0]),len(rind)

W=list(combinations(range(5),2))
P=[{j for j,v in enumerate(W) if not set(u)&set(v)} for u in W]
assert all(len(r)==3 for r in P)
assert all(len(P[i]&P[j])+(j in P[i])==1 for i,j in combinations(range(10),2))
G=[r.copy() for r in P]
for b in P[0]:
    G[0].remove(b); G[b].remove(0)
assert audit(G,P,3,1,True)==(True,3,4)

edges=[(a,b) for a,b in combinations(range(10),2) if b in P[a]]
for h in range(1,5):
    accepted=aug_only=skip=0
    for removed in combinations(edges,h):
        G=[row.copy() for row in P]
        for a,b in removed:
            G[a].remove(b);G[b].remove(a)
        ok,r,ra=audit(G,P,3,1)
        accepted+=ok; aug_only+=ok and r<ra; skip+=not ok
    print(f"Petersen delete {h}: reconstructed {accepted}, of these augmented-rank-only {aug_only}, rank-inconclusive {skip}")

V=[(s,i,j) for s in range(2) for i in range(5) for j in range(5)]
def hs_edge(u,v):
    s,i,j=u; t,p,q=v
    if s==t:
        return i==p and (j-q)%5 in ({1,4} if s==0 else {2,3})
    if s==1:
        return hs_edge(v,u)
    return (i*p+j)%5==q
H=[{j for j,v in enumerate(V) if hs_edge(u,v)} for u in V]
assert all(len(row)==7 for row in H)
assert all(len(H[i]&H[j])+(j in H[i])==1 for i,j in combinations(range(50),2))
G=[row.copy() for row in H]
a,b,keep=0,2,4
for u in H[a]-{keep}:
    G[u].remove(a); G[a].remove(u)
for u in H[b]:
    G[u].remove(b); G[b].remove(u)
G[a].add(b);G[b].add(a)
assert audit(G,H,7,1,True)==(True,13,14)

for d in range(1,7):
    if d>=2: assert 2*(16-2*d)+(d-2)>=12
assert 2*(16-2*7)+(7-2)==9
print("Conway numeric branches checked: d<=6 and Delta<=10 or d=7 and Delta=8 allow at most one non-guaranteed private row.")
print("All exact rational repair checks passed.")
