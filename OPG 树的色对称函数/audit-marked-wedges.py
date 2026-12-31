#!/usr/bin/env python3
"""Two-layer Laurent wedge recovery and weighted-core star reconstruction.
Standard Python, no packages. All coefficients are exact integers.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb
from collections import Counter, defaultdict
from random import Random

def edge(a,b): return (min(a,b),max(a,b))
def mon(pos,neg=()):
    Z=Counter(pos); Z.subtract(neg)
    return tuple(sorted((i,c) for i,c in Z.items() if c))

def incr(C,k,v):
    if not v: return
    C[k]+=v
    if C[k]==0: del C[k]

def add(C,B,s=1):
    for k,v in B.items(): incr(C,k,s*v)

def adj(N,E):
    G=[set() for _ in range(N)]
    for a,b in E: G[a].add(b); G[b].add(a)
    return G

def comps(N,E):
    G=adj(N,E); todo=set(range(N)); out=[]
    while todo:
        x=todo.pop(); Q=[x]
        for u in Q:
            for v in G[u]&todo:
                todo.remove(v); Q.append(v)
        out.append(Q)
    return out

def expand(D,degree=2):
    """List of (block mass, core size). Coefficients in z^0..degree."""
    P={():1}
    for h,j in D:
        N=Counter()
        for k,c in P.items():
            for i in range(min(j-1,degree-k.count(1))+1):
                x=tuple(sorted(k+(1,)*i+(h-i,)))
                incr(N,x,c*(-1)**i*comb(j-1,i))
        P=N
    return P

def core_layer(W,E,j):
    C=[Counter() for _ in range(3)]
    for F in combinations(sorted(E),j):
        D=[(sum(W[x] for x in comp),len(comp)) for comp in comps(len(W),F)]
        for k,v in expand(D).items():
            incr(C[k.count(1)],mon(k[k.count(1):],W),v)
    return C

def pretend(node1,node2,z):
    u,v=node1; s,t=node2; c=Counter()
    for k in range(2):
        if 0<=z-k<=1:
            incr(c,mon([u+v-k,s+t-(z-k)],[u,v,s,t]),(-1)**z)
    return c

def row(a,b,c,z):
    C=Counter({mon([a+b+c-z],[a,b,c]):(-1)**z*comb(2,z)})
    add(C,pretend((a,b),(a,c),z),-1)
    return C

def wavelength(W,E):
    """Recover typed edges and unordered-endpoint wedges from the two marked layers."""
    weights=sorted(set(W)); m=Counter(W)
    pairs=[(a,b) for a,b in combinations_with_replacement(weights,2)
           if not Counter([a,b])-m]
    R1=core_layer(W,E,1)[0]
    ec=Counter({V:R1[mon([sum(V)],V)] for V in pairs if R1[mon([sum(V)],V)]})
    assert sum(ec.values())==len(E)
    R=core_layer(W,E,2)
    for p,q in combinations(list(ec.elements()),2):
        for z in (0,1,2): add(R[z],pretend(p,q,z),-1)
    orig=[r.copy() for r in R]
    C=[(a,b,c) for a in weights for b,c in combinations_with_replacement(weights,2)
       if not Counter([a,b,c])-m]
    Q0={v:row(*v,0) for v in C}; Q2={v:row(*v,2) for v in C}
    owners=defaultdict(list)
    for v in C:
        for k in Q2[v]: owners[k].append(v)
    wb=Counter(); special=0
    for v in C:
        a,b,c=v
        if a+b==c:
            k=mon([a+b-1,a+c-1],[a,a,b,c])
            assert Q2[v][k]==-1 and owners[k]==[v]
            w=-R[2][k]
            assert w>=0
            if w: wb[v]=w
            add(R[0],Q0[v],-w)
            special+=1
    Z={v:Q0[v] for v in C if v[0]+v[1]!=v[2]}
    V=defaultdict(set)
    for e,Q in Z.items():
        assert sorted(Q.values())==[-1,1]
        for k in Q: V[k].add(e)
    while Z:
        k=next((k for k,B in V.items() if len(B)==1),None)
        assert k is not None, 'monomial incidence graph must be a forest'
        e=next(iter(V[k]))
        Q=Z.pop(e)
        w=R[0][k]*Q[k]
        assert w>=0
        if w: wb[e]=w
        add(R[0],Q,-w)
        for k in Q: V[k].remove(e)
    assert not R[0]
    for z in (0,1,2):
        zc=Counter()
        for v,w in wb.items(): add(zc,row(*v,z),w)
        assert zc==orig[z]
    return ec,wb,special

def truth(W,E):
    e=Counter(tuple(sorted((W[a],W[b]))) for a,b in E)
    A=adj(len(W),E)
    w=Counter((W[a],*sorted((W[b],W[c]))) for a in range(len(W))
              for b,c in combinations(sorted(A[a]),2))
    return e,w

def canonical(W,E):
    A=adj(len(W),E)
    def go(x,p):
        return (W[x],tuple(sorted(go(y,x) for y in A[x] if y!=p)))
    return min(go(x,-1) for x in range(len(W)))

def make_from_wedges(W,e,w):
    types=Counter(W)
    red=[a for a,k in types.items() if k>1]
    assert len(red)<=1
    a=red[0] if red else None
    B=sorted(set(W)-set(red)); bid={b:i for i,b in enumerate(B)}
    e1={edge(bid[b],bid[c]) for b,c in combinations(B,2) if e[b,c]}
    if a is None:return B,e1
    L={b:{c for c in B if c!=b and w[(a,*sorted((b,c)))]} for b in B}
    neighborhoods=set()
    for b,c in combinations(B,2):
        if c in L[b]: neighborhoods.add(tuple(sorted({b,c}|(L[b]&L[c]))))
    M=Counter({S:1 for S in neighborhoods})
    for b in B:
        z=e[tuple(sorted((a,b)))]-sum(b in S for S in neighborhoods)
        assert z>=0
        if z:M[b,]=z
    empty=types[a]-sum(M.values())
    assert empty>=0
    if empty:M[()]=empty
    extra=list(sorted(M.elements()))
    assert len(extra)==types[a]
    Out=B+[a]*len(extra)
    for i,R in enumerate(extra,start=len(B)):
        for b in R: e1.add(edge(i,bid[b]))
    f=e[a,a]
    if not f:return Out,e1
    assert w[a,a,a]==comb(f,2)
    kappa={b:w[(a,*sorted((a,b)))] for b in B}
    def clusters(V):
        todo=set(V); U=[]
        while todo:
            Q=[todo.pop()]
            for b in Q:
                for c in L[b]&todo:
                    todo.remove(c); Q.append(c)
            Q.sort()
            assert all(c in L[b] for b,c in combinations(Q,2))
            U.append(tuple(Q))
        return U
    def pick(R,used):
        return next(i+len(B) for i,T in enumerate(extra) if T==R and i+len(B) not in used)
    if f==1:
        C=clusters([b for b in B if kappa[b]==1])
        assert len(C)<=2
        C.extend([()]*(2-len(C)))
        i=pick(C[0],set()); j=pick(C[1],{i})
        e1.add(edge(i,j))
    else:
        assert set(kappa.values())<={0,1,f}
        R=tuple(b for b in B if kappa[b]==f)
        C=clusters([b for b in B if kappa[b]==1])
        assert len(C)<=f
        C.extend([()]*(f-len(C)))
        hub=pick(R,set()); used={hub}
        for P in C:
            i=pick(P,used); used.add(i); e1.add(edge(hub,i))
    return Out,e1

def prufer(code,N):
    d=[1]*N
    for x in code:d[x]+=1
    E=set()
    for x in code:
        u=next(i for i,p in enumerate(d) if p==1)
        E.add(edge(x,u));d[x]-=1;d[u]-=1
    E.add(tuple(i for i,p in enumerate(d) if p==1))
    assert len(E)==N-1
    return E

def expand_tree(W,E):
    F=set(E); m=len(W)
    for u,w in enumerate(W):
        for j in range(w-1):F.add((u,m));m+=1
    return m,F

def brute_transform(W,E):
    """Independent expanded ordinary forest enumeration, then direct substitution."""
    n,F=expand_tree(W,E)
    k=len(W)
    F=sorted(F); ans=[[Counter() for _ in range(3)] for _ in range(k)]
    D=Counter()
    for a in range(1<<len(F)):
        C=comps(n,[e for i,e in enumerate(F) if (a>>i)&1])
        p=tuple(sorted(len(c) for c in C))
        if p.count(1)<=2:D[p]+=1
    for p,count in D.items():
        for z in product(*[list(range(min(i-1,2)+1)) for i in p]):
            a=p.count(1)+sum(z)
            if a>2:continue
            inds=[]; coeff=count
            for h,l in zip(p,z):
                if h-l>=2:
                    inds.append(h-l)
                elif h!=1:
                    a+=1
                coeff*=(-1)**l*comb(h-1,l)
            if a>2:continue
            mk=mon(inds,W)
            j=k-len(inds)
            assert 0<=j<k
            incr(ans[j][a],mk,coeff)
    for j in range(k):assert ans[j]==core_layer(W,E,j)

def raw2_collision():
    for W in ([2,2,3,3,5],[2,2,3,3,5,5],[2,2,3,3,5,7],[2,2,3,3,5,7,9]):
        seen={};n=len(W);tests=0
        for code in product(range(n),repeat=n-2):
            E=prufer(code,n)
            P=truth(W,E)
            independent=(tuple(sorted(P[0].items())),tuple(sorted(core_layer(W,E,2)[0].items())))
            if independent in seen:
                Q,H=seen[independent]
                if Q!=P[1] and canonical(W,H)!=canonical(W,E):
                    D=tuple(sorted((core_layer(W,E,2)[2]-core_layer(W,H,2)[2]).items()))
                    assert D
                    return W,sorted(H),sorted(E),tests,D[:2]
            else: seen[independent]=(P[1],E)
            tests+=1
    return None

def distances(n,E):
    A=adj(n,E); length=0
    for x in range(n):
        p={x:0}; q=[x]
        for u in q:
            for v in A[u]:
                if v not in p:p[v]=p[u]+1;q.append(v)
        assert len(p)==n
        length=max(length,max(p.values()))
    return length

def old_layer_witness():
    W=[2,2,3,3,5]
    C=[{(0,2),(0,4),(1,2),(3,4)}, {(0,2),(0,3),(1,4),(2,4)}]
    for i in range(len(W)):
        assert core_layer(W,C[0],i)[0]==core_layer(W,C[1],i)[0]
    assert canonical(W,C[0])!=canonical(W,C[1])
    m=mon([3,4,6],W)
    marked=[core_layer(W,E,2)[2][m] for E in C]
    raw=[]
    for E in C:
        n,T=expand_tree(W,E)
        assert n==15
        raw.append(sum(sorted(len(c) for c in comps(n,F))==[1,1,3,4,6]
            for F in combinations(sorted(T),10)))
    assert marked[0]!=marked[1] and raw[0]!=raw[1]
    print('literal 15-vertex proper trees: all 5 no-singleton layers agree; exact z^2 p3 p4 p6',
          marked,'ordinary u1^2 u3 u4 u6',raw)

def make_arms(L):
    E=set(); size=1
    for l in L:
        p=0
        for _ in range(l):
            E.add(edge(p,size)); p=size;size+=1
    return E,size

def wedge_boundary():
    X,n=make_arms([1,2,4]); Y,m=make_arms([1,3,3]); W=[3]+[2]*7
    assert n==m==len(W) and canonical(W,X)!=canonical(W,Y)
    assert truth(W,X)==truth(W,Y)
    for j in (0,1,2): assert core_layer(W,X,j)==core_layer(W,Y,j)
    diffs=[]
    q0=core_layer(W,X,3)[0]; q1=core_layer(W,Y,3)[0]
    for exp in sorted(set(q0)|set(q1)):
        if q0[exp]!=q1[exp]: diffs.append((exp,q0[exp],q1[exp]))
    print('wedge boundary: arms (1,2,4)/(1,3,3), center weight3 others2, first three marked layers agree; differing next terms',diffs[:3])

def main():
    rng=Random(100884)
    count=0; special=0; recover=[0,0,0]; stars=Counter(); total_wedges=0
    for n in range(3,11):
        for _ in range(60):
            E=prufer([rng.randrange(n) for j in range(n-2)],n)
            W=[rng.randrange(2,8) for j in range(n)]
            D,T,x=wavelength(W,E); assert (D,T)==truth(W,E)
            count+=1; special+=x;total_wedges+=sum(T.values())
            k=rng.randrange(2,n+1)
            if k==n: k=min(4,n)
            W=[2]*k+rng.sample(list(range(3,12)),n-k);rng.shuffle(W)
            r,t=(truth(W,E))
            nred=r[2,2]
            if t[2,2,2]==comb(nred,2):
                d,p,_=wavelength(W,E)
                W1,E1=make_from_wedges(W,d,p)
                assert canonical(W,E)==canonical(W1,E1)
                recover[min(nred,2)]+=1;stars[nred]+=1
    print('arbitrary proper-core weights: wedge recoveries',count,'typed wedges',total_wedges,
          'exceptional cancellation candidate extractions',special)
    print('one repeated class reconstruction e=0,1,>=2',recover,'star edges histogram',sorted(stars.items()))
    expanded=0
    for n in range(2,6):
        for _ in range(12):
            W=[2+rng.randrange(1+(n<=4)) for j in range(n)]
            E=prufer([rng.randrange(n) for j in range(n-2)],n)
            brute_transform(W,E);expanded+=1
    print('independent expanded ordinary-polynomial transforms',expanded)
    ce=raw2_collision()
    print('unmarked first-two-layer separating witness',ce)
    old_layer_witness()
    wedge_boundary()
    E={edge(a,b) for a,b in [(0,1),(0,2),(0,3),(1,4),(4,5),(5,6),(2,7),(7,8),(8,9),(3,10)]}
    for W,is_even in [([2,2,2,2,3,4,5,6,7,8,10],False),([2,2,2,2,3,4,5,6,7,12,9],True)]:
        W1,E1=make_from_wedges(W,*wavelength(W,E)[:2])
        assert canonical(W,E)==canonical(W1,E1)
        masses=[min(sum(W[x] for x in S) for S in comps(len(W),E-{e})) for e in sorted(E)]
        assert (sum(W)%2==0 and sum(W)//2 in masses)==is_even
        print('full-diameter subfamily witness',sum(W),'vertices, diameter',distances(*expand_tree(W,E)),
              'balanced edge',is_even,'weights',W,'core edges',sorted(E),'smaller-cut masses',masses)
    print('PASS')

if __name__=='__main__': main()
