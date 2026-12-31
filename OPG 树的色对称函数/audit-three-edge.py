#!/usr/bin/env python3
"""Audit three-edge extraction, including local cancellations and matrix inversion."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction
from pathlib import Path
from random import Random
from importlib.util import spec_from_file_location, module_from_spec

spec=spec_from_file_location('wedge_audit',Path(__file__).with_name('audit-marked-wedges.py'))
P=module_from_spec(spec); spec.loader.exec_module(P)
edge=P.edge
mon=P.mon
incr=P.incr
add=P.add
comps=P.comps
adj=P.adj
canonical=P.canonical
truth=P.truth

def col(w,E):  # literal residual column of a single connected three-edge block
    E=tuple(E)
    de=[w[i]+w[j] for i,j in E]
    nE=[w[x] for e in E for x in e]
    tmp=[]
    for i,j in combinations(range(3),2):
        if set(E[i])&set(E[j]):
            k=3-i-j
            p=set(E[i])|set(E[j])
            tmp.append(mon([sum(w[r] for r in p),de[k]],
                           [w[r] for r in p]+[w[r] for r in E[k]]))
    T=Counter({mon([sum(w)],w):1})
    incr(T,mon(de,nE),len(tmp)-1)
    for m in tmp:incr(T,m,-1)
    return T

def extraction(R,a,b,c):
    J=mon([2*a,a+b+c],[a,a,a,b,c])
    D0=mon([2*a,a+b,a+c],[a,a,a,a,b,c])
    Db=mon([2*a,a+b,b+c],[a,a,a,b,b,c])
    Dc=mon([2*a,a+c,b+c],[a,a,a,b,c,c])
    S=-R[J]-R[Db]-R[Dc]
    return R[D0]-2*S,S,R[Db],R[Dc]

def safe(a,b,c):
    return a not in (b,c) and b!=c and 2*a not in (b,c) and abs(b-c)!=a and b+c!=a

def expected(w,E,a,b,c):
    A=adj(len(w),E)
    ib=w.index(b);ic=w.index(c)
    ans=0;star=0; B=0; C=0
    if Counter(w)==Counter([a,a,b,c]):
        z=[u for u in range(4) if w[u]==a]
        if len(A[ib])==len(A[ic])==1:
            if all(len(A[p])==2 for p in z):ans=1
            if any(len(A[p])==3 for p in z):star=1
        # path c-b-a-a: b internal, c leaf adjacent to b, the two a's adjacent
        if len(A[ib])==2 and A[ic]=={ib} and z[0] in A[z[1]]:B=1
        if len(A[ic])==2 and A[ib]=={ic} and z[0] in A[z[1]]:C=1
    return ans,star,B,C

def all_type_audit():
    E0={tuple(sorted(edge(u,v) for u,v in zip(p,p[1:]))) for p in permutations(range(4))}
    E0|={tuple(sorted(edge(u,v) for v in range(4) if u!=v)) for u in range(4)}
    assert len(E0)==16
    N=0
    for a in range(2,10):
        for b,c in combinations([x for x in range(2,10) if x!=a],2):
            if not safe(a,b,c):continue
            for x,y in combinations_with_replacement([x for x in range(2,10) if x not in (b,c)],2):
                w=[b,c,x,y]
                for E in E0:
                    assert extraction(col(w,E),a,b,c)==expected(w,E,a,b,c),(w,E,a,b,c)
                    N+=1
    print('complete labeled connected-column identities checked',N)
    for a,b,c in ((2,4,5),(2,3,5),(5,2,3)):
        found=None
        for x,y in combinations_with_replacement([x for x in range(2,10) if x not in (b,c)],2):
            w=[b,c,x,y]
            for E in sorted(E0):
                get=extraction(col(w,E),a,b,c)
                exp=expected(w,E,a,b,c)
                if get[0]!=exp[0]:
                    found=(w,E,get,exp);break
            if found:break
        print('unsafe local formula boundary sample (None means no failure in this sample), a,b,c',(a,b,c),found)

def residual(W,E):
    """Compute the entire 3-edge remainder by inventory and lower data only."""
    V=P.core_layer(W,E,3)[0]
    e,m=truth(W,E)
    edges=list(e.elements())
    for es in combinations(edges,3):
        incr(V,mon([sum(g) for g in es],[v for g in es for v in g]),-1)
    for (a,b,c),qty in m.items():
        g,h=sorted((a,b)),sorted((a,c))
        left=e.copy();left[tuple(g)]-=1;left[tuple(h)]-=1
        assert min(left.values())>=0
        for other,co in left.items():
            if not co:continue
            incr(V,mon([a+b+c,sum(other)],[a,b,c,*other]),-qty*co)
            incr(V,mon([a+b,a+c,sum(other)],[a,a,b,c,*other]),qty*co)
    return V

def direct_paths(W,E,a,b,c):
    i=W.index(b);j=W.index(c)
    A=adj(len(W),E)
    return sum(v in A[u] for u in A[i] if W[u]==a for v in A[j] if W[v]==a)

def invert(A):
    n=len(A);T=[[Fraction(y) for y in row]+[Fraction(i==j) for j in range(n)]
                     for i,row in enumerate(A)]
    for i in range(n):
        j=next((j for j in range(i,n) if T[j][i]),None)
        if j is None:return
        T[i],T[j]=T[j],T[i]
        p=T[i][i];T[i]=[x/p for x in T[i]]
        for j in range(n):
            if j==i:continue
            t=T[j][i];T[j]=[x-t*y for x,y in zip(T[j],T[i])]
    return [row[n:] for row in T]

def matrix(A,B):
    V=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in V] for row in A]

def reconstruct_matrix(W,E):
    a=2;A=adj(len(W),E);U=[i for i,w in enumerate(W) if w==a]
    X=[i for i,w in enumerate(W) if w!=a]
    assert all(safe(a,b,c) for b,c in combinations([W[i] for i in X],2))
    # For this witness use the already known B-neighborhood multiset from the
    # actual edges; its invariant recovery was audited in the previous script.
    N=[[int(v in A[u]) for v in X] for u in U]
    G=residual(W,E)
    B=[[0 if i==j else extraction(G,a,W[i],W[j])[0] for j in X] for i in X]
    # extraction is symmetric in the endpoint labels (P and S counts);
    # the two auxiliary readings swap positions.
    assert B==[[0 if i==j else direct_paths(W,E,a,W[i],W[j]) for j in X] for i in X]
    assert any(all(sum(row[j] for row in N)>1 for j,v in enumerate(N[i]) if v)
               for i in range(len(U))) or len(X)==len(U)
    for J in combinations(range(len(X)),len(U)):
        D=invert([[row[i] for i in J] for row in N])
        if D is None:continue
        R=[[0]*len(U) for x in X]
        for j,u in enumerate(J):R[u]=D[j]
        rec=matrix(matrix(list(map(list,zip(*R))),B),R)
        assert rec==[[int(v in A[u]) for v in U] for u in U]
        return N,B,rec
    raise AssertionError('no right inverse')

def main():
    all_type_audit()
    rng=Random(3221); count=0
    for n in range(4,11):
        for i in range(75):
            W=[rng.randrange(2,11) for j in range(n)]
            E=P.prufer([rng.randrange(n) for j in range(n-2)],n)
            G=residual(W,E)
            T=Counter(W)
            for a in sorted(T):
                for b,c in combinations([b for b in sorted(T) if T[b]==1],2):
                    if T[a]>=2 and safe(a,b,c):
                        h=extraction(G,a,b,c)[0]
                        assert h==direct_paths(W,E,a,b,c)
                        count+=1
    print('random full 3-edge remainder vs direct anchor paths',count)
    W=[2]*6+[5,6,9,10,13,14]
    E1={(0,1),(0,2),(3,4),(3,5),(2,6),(4,6),(0,7),(1,8),(3,9),(4,10),(5,11)}
    E2={edge(i,i+1) for i in range(5)}|{edge(i,6+i) for i in range(6)}
    for nm,E in [('two_disjoint_stars',E1),('one_same_color_path',E2)]:
        N,B,A=reconstruct_matrix(W,E)
        print(nm,'weights',W,'edges',sorted(E),'original_order',sum(W),
              'diameter',P.distances(*P.expand_tree(W,E)))
        print('N',N,'B',B,'A',[[int(x) for x in a] for a in A])
    W=[2,2,2,2,5,6,9,10]
    common={(1,4),(2,4),(0,5),(2,6),(3,7)}
    T1=common|{(0,1),(2,3)}; T2=common|{(0,2),(1,3)}
    assert canonical(W,T1)!=canonical(W,T2) and truth(W,T1)==truth(W,T2)
    assert all(P.core_layer(W,T1,h)==P.core_layer(W,T2,h) for h in (0,1,2))
    mats=[reconstruct_matrix(W,Q) for Q in (T1,T2)]
    assert mats[0][0]==mats[1][0] and mats[0][2]!=mats[1][2]
    b,c=6,9;a=2
    Wg=[P.expand_tree(W,Q) for Q in (T1,T2)]
    vals=[extraction(residual(W,Q),a,b,c)[0] for Q in (T1,T2)]
    assert vals==[0,1]
    print('literal 38-vertex complete lower-layer rival pair',sorted(T1),sorted(T2),
          'diameters',[P.distances(*H) for H in Wg], 'N',mats[0][0],
          '6-2-2-9 path counts',vals,'recovered A matrices',[G[2] for G in mats])
    print('PASS')

if __name__=='__main__': main()
