#!/usr/bin/env python3
"""Deterministic certificate replay: half-cube port folding. Standard Python only.

The theorem uses Fink--Hotmar's one-uncovered-end path result on A.
This replay supplies explicit A paths, reconstructs B by the standard
recursive pairing proof, and checks the full resulting cube cycle.
It does not verify the published theorem or the official Lean leaf.
"""
from collections import defaultdict
from random import Random
from itertools import combinations

def edge(a,b):
    assert a != b
    return (min(a,b), max(a,b))

def pc(x):
    return x.bit_count()

def matched(M):
    S=[v for e in M for v in e]
    assert len(S)==len(set(S))
    return set(S)

def chain(P):
    return {edge(u,v) for u,v in zip(P,P[1:])}

def cycle_order(V,E):
    A=defaultdict(list)
    for a,b in E:
        A[a].append(b); A[b].append(a)
    assert set(A)==set(V) and all(len(A[v])==2 for v in V)
    p=min(V); prev=None; x=p; W=[]; seen=set()
    while x not in seen:
        W.append(x); seen.add(x)
        y,w=A[x]
        prev,x=x,(w if y==prev else y)
    assert x==p and set(W)==set(V)
    return W

def split_by(Q,J):
    paths=[]; a=0
    for i in range(len(Q)-1):
        if edge(Q[i],Q[i+1]) in J:
            paths.append(Q[a:i+1]); a=i+1
    paths.append(Q[a:])
    assert len(paths)==len(J)+1 and all(len(P)>=2 for P in paths)
    return paths

def pairing_complement(P,dirs):
    """Fink's folding recursion, entirely on prescribed vertex labels."""
    V=matched(P)
    assert len(V)==1<<len(dirs)
    if len(dirs)==2:
        for q in dirs:
            N={edge(v,v^q) for v in V}
            if not N&P:
                cycle_order(V,N|P)
                return N
        raise AssertionError
    q=next(q for q in dirs if any((a^b)&q for a,b in P))
    D=[v for v in dirs if v!=q]
    A={e for e in P if not e[0]&q and not e[1]&q}
    B={e for e in P if e[0]&q and e[1]&q}
    X=dict((b,a) if a&q else (a,b) for a,b in P if (a^b)&q)
    S=sorted(X)
    assert len(S)%2==0 and len(S)>=2
    J={edge(a,b) for a,b in zip(S[::2],S[1::2])}
    NA=pairing_complement(A|J,D)
    U=matched(A|J); adj=defaultdict(list)
    for a,b in A|NA:  # delete placeholder edges
        adj[a].append(b); adj[b].append(a)
    K=set(); visited=set()
    for s in S:
        if s in visited:
            continue
        x=s; last=None
        while x not in visited:
            visited.add(x)
            nxt=[y for y in adj[x] if y!=last]
            if not nxt:
                break
            assert len(nxt)==1
            last,x=x,nxt[0]
        assert x in X and s!=x
        K.add(edge(X[s],X[x]))
    assert visited==U and matched(K)==set(X.values())
    NB=pairing_complement(B|K,D)
    N=NA|NB
    assert not N&P and matched(N)==V
    assert all((a^b) in dirs for a,b in N)
    cycle_order(V,N|P)
    return N

def verify(n,M,C):
    """Separate edge-set/coordinate and explicit traversal verifier."""
    assert len(C)==2**n and sorted(C)==list(range(2**n))
    C1=C[1:]+C[:1]
    bitstrings=[format(x,'0%db'%n) for x in range(2**n)]
    E=set()
    for a,b in zip(C,C1):
        assert sum(x!=y for x,y in zip(bitstrings[a],bitstrings[b]))==1
        E.add(frozenset((a,b)))
    assert len(E)==2**n
    assert {frozenset(e) for e in M}<=E
    assert len({a for e in M for a in e})==2*len(M)

def fold(A,B,X,P,J,d):
    """A,B are matchings with both sides labelled 0..2^d-1."""
    H=1<<d; V=set(range(H)); D=[1<<i for i in range(d)]
    Y=V-matched(B)
    assert X<=Y and not X&matched(A)
    a,b=P[0],P[-1]
    assert len(P)==H and set(P)==V and (pc(a)^pc(b))&1
    assert not {a,b}<=matched(A)
    assert all((v^w) in D for v,w in zip(P,P[1:]))
    assert A|J<=chain(P)
    assert len({v^w for v,w in A|J})<=5
    if Y:
        assert not matched(J)&matched(A)
        assert matched(J)==Y-{a,b} and {a,b}<=Y
        parts=split_by(P,J)
        assert {x for p in parts for x in (p[0],p[-1])}==Y
    else:
        assert not J and not X
        # Here b was chosen by the caller from a Fink cycle on B;
        # retesting that particular edge B-complement is done by fold_empty.
        raise AssertionError('use fold_empty')
    K={edge(p[0],p[-1]) for p in parts}
    assert len(K)==len(Y)//2 and matched(B|K)==V
    N=pairing_complement(B|K,D)
    assert not N&(B|K)
    Bcycle=cycle_order(V,B|K|N)
    M=A|{edge(x+H,y+H) for x,y in B}|{edge(x,x+H) for x in X}
    oriented={t:P0 for p in parts for t,P0 in [((p[0],p[-1]),p),((p[-1],p[0]),p[::-1])]}
    C=[]
    for u,v in zip(Bcycle,Bcycle[1:]+Bcycle[:1]):
        C.append(H+u)
        if (u,v) in oriented:
            C.extend(oriented[u,v])
    verify(d+1,M,C)
    actual={v%H for v,w in zip(C,C[1:]+C[:1]) if (v^w)==H}
    assert actual==Y
    return M,C

def lace(D,u,v):
    """Exact cube Hamilton-laceability by split between opposite endpoints."""
    if len(D)==1:
        assert u^v==D[0]
        return [u,v]
    q=next(q for q in D if (u^v)&q)
    E=[a for a in D if a!=q]; x=u^E[0]
    return lace(E,u,x)+lace(E,x^q,v)

def layer(d,q):
    return {edge(x,x^q) for x in range(1<<d)}

def make_B(d,z):
    """Saturate B except 0,z, using all d axes."""
    assert pc(z)%2==1
    q=1
    B=layer(d,q); p=0; projections={0}
    for i in range(1,d):
        j=1<<i
        if z&j:
            B.remove(edge(p,p^q))
            p^=q
            B.add(edge(p,p^j))
            p^=j
            projections.add(p&~q)
    B.remove(edge(p,p^q)); p^=q
    assert p==z
    for j in (1<<i for i in range(1,d) if not z&(1<<i)):
        a=next(x for x in range(0,1<<d,2) if
               not x&j and x not in projections and (x^j) not in projections)
        b=a^j
        B.remove(edge(a,a|q)); B.remove(edge(b,b|q))
        B.add(edge(a,b)); B.add(edge(a|q,b|q))
        projections.update((a,b))
    assert set(range(1<<d))-matched(B)=={0,z}
    assert {a^b for a,b in B}=={1<<i for i in range(d)}
    return B

def all_directions(d,delta):
    # Full dimension d+1, z odd (no first bit); holes are 1 and 2^d+z.
    z=sum(1<<i for i in range(1,delta-1))
    A=layer(d,1)-{edge(0,1)}
    Q=lace([1<<i for i in range(1,d)],0,z)
    P=[u|(i%2)^j for i,u in enumerate(Q) for j in (0,1)]
    assert P[0]==0 and P[-1]==z and A<=chain(P)
    M,C=fold(A,make_B(d,z),{0},P,set(),d)
    holes=set(range(1<<(d+1)))-matched(M)
    assert holes=={1,(1<<d)+z} and pc(1^((1<<d)+z))==delta
    assert {a^b for a,b in M}=={1<<i for i in range(d+1)}
    return M,C

def many_ports(d,kind,rng):
    H=1<<d
    G=[i^(i>>1) for i in range(H)]
    P=[0]+G[:0:-1]
    qmatch=layer(d,1)
    option=sorted(qmatch-{edge(0,1),edge(P[-2],P[-2]^1)})
    assert P[-1]==1 and qmatch-{edge(0,1)}<=chain(P)
    J=set(rng.sample(option,rng.randrange(1,min(9,len(option))+1)))
    Y=matched(J)|{0,1}
    if kind==0:
        Z=set()
    elif kind==1:
        Z={1}
    else:
        Z={1}|set(rng.sample(sorted(Y-{1}),rng.randrange(1,len(Y))))
    X=Y-Z
    B={e for e in qmatch if not (set(e)&Y)}
    occupied=set(Y)
    A=set()
    if kind!=0:  # endpoint 1 is M_A-covered, endpoint 0 is not
        A={edge(P[-2],1)}
        occupied.add(P[-2])
    for e in sorted(qmatch):
        if not set(e)&occupied and rng.randrange(4)!=0:
            A.add(e)
    M,C=fold(A,B,X,P,J,d)
    assert matched(M)==matched(A)|X|{H+b for b in matched(B)|X}
    assert set(range(H))-{u-H for u in matched(M) if u>=H}==Z
    return len(J),len(Z),len(X),len(C)

def fold_empty(d,rng):
    H=1<<d; V=set(range(H)); D=[1<<i for i in range(d)]
    B=layer(d,D[rng.randrange(d)])
    N=pairing_complement(B,D)
    s=rng.randrange(H)
    t=next(v if u==s else u for u,v in N if s in (u,v))
    Bcyc=cycle_order(V,B|N); i=Bcyc.index(t)
    Q=Bcyc[i:]+Bcyc[:i]
    if Q[-1]!=s:
        Q=Q[:1]+Q[:0:-1]
    assert Q[0]==t and Q[-1]==s
    P=lace(D,s,t)
    A={edge(P[i],P[i+1]) for i in range(1,H-1,2)
       if (P[i]^P[i+1]) in D[:5]}
    assert s not in matched(A) and len({u^v for u,v in A})<=5
    M=A|{edge(u+H,v+H) for u,v in B}
    C=P+[H+u for u in Q]
    verify(d+1,M,C)
    return len(C)

def max_matching(Y,D):
    """Bipartite augmenting paths; edge set given by cube directions D."""
    mate={}
    def visit(u,seen):
        for q in D:
            v=u^q
            if v in Y and v not in seen:
                seen.add(v)
                if v not in mate or visit(mate[v],seen):
                    mate[v]=u
                    return True
        return False
    for u in sorted(Y):
        if pc(u)%2==0:
            visit(u,set())
    return len(mate)

def possible_by_explicit_endpoints(Y,O,D):
    """Independent brute endpoint choice, then exhaustive perfect-pairing search."""
    def brute(T):
        if not T:
            return True
        u=min(T)
        return any(u^v in D and brute(T-{u,v}) for v in T-{u})
    for a,b in combinations(sorted(Y),2):
        if pc(a)%2!=pc(b)%2 and O<={a,b} and not {a,b}<=O and brute(Y-{a,b}):
            return True
    return False

def audit_port_test():
    count=0; positive=0
    for m in range(1,256):
        Y={x for x in range(8) if m>>x&1}
        h=sum(pc(x)%2 for x in Y)
        if 2*h!=len(Y):
            continue
        for dmask in range(8):
            D=[1<<i for i in range(3) if dmask>>i&1]
            for k in range(3):
                for C in combinations(sorted(Y),k):
                    O=set(C)
                    got=k<=1 and max_matching(Y-O,D)>=h-1
                    assert got==possible_by_explicit_endpoints(Y,O,D)
                    count+=1; positive+=got
    return count,positive

def main():
    print('port criterion max matching vs brute endpoints',*audit_port_test())
    rng=Random(9831)
    total=0; count=0; exact=None
    for n in range(6,13):
        distances=[]
        for delta in range(5,n+1,2):
            M,C=all_directions(n-1,delta)
            distances.append(delta); total+=len(C); count+=1
            if (n,delta)==(7,7):
                exact=(sorted(M),C)
        print('all-directions dim',n,'nonadjacent-hole distances',distances)
    print('all-directions explicit cycles',count,'vertices checked',total)
    for kind in range(3):
        a=b=c=total=0; mZ=mX=0
        for d in range(5,10):
            for _ in range(12):
                j,z,x,v=many_ports(d,kind,rng)
                a+=1; b+=j; c+=z; total+=v; mZ=max(mZ,z); mX=max(mX,x)
        print('port cases kind',kind,'cycles',a,'real path helper edges',b,
              'B holes',c,'max B holes',mZ,'max prescribed crossing',mX,'vertices',total)
    total=sum(fold_empty(d,rng) for d in range(5,10) for _ in range(12))
    print('no-port branch cycles',60,'vertices',total)
    M,C=exact
    print('explicit dim7 dist7 matching',M)
    print('explicit dim7 dist7 Hamilton cycle',C)
    print('PASS')

if __name__=='__main__':
    main()
