#!/usr/bin/env python3
"""Exact rational and literal rainbow-rank replay (Python 3.10+)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

def cycle(n,k):
    return Q(2*n,2*n-k)*comb(2*n-k,k)

def weights(n):
    d=Q(36*(n-3))
    c2=Q(2*(n-2)*(n-4)*(n-5)*(n+2),9)
    c3=Q((n-4)*(n-5)*(2*n-1),3)
    c4=Q((n-4)*(n-5)*(4*n-7),3*(n-3))
    c5=Q(5*(n-5)*(2*n-5),6*(n-3))
    c0=c4-n
    ll=c0/2+Q(10,3)
    a=c2/2-c0*(n-Q(1,2))/2-Q(n*n,2)-3
    b=c3-(n-3)*c5-Q(3,2)*c4-2*ll
    v=c4/2-ll/4
    h=c0/2+2
    r=cycle(n,6)/cycle(n,5)
    assert (c2,c3,c4,c5)==tuple(2**(5-j)*comb(n-j,5-j)*(Q(2*(n-5),6-j)-r) for j in range(2,6))
    if n>=10:
        x=n-10
        assert a*d==4*x**5+128*x**4+1562*x**3+9016*x**2+24156*x+22824
        assert b*d/6==4*x**4+80*x**3+538*x*x+1303*x+545
        assert v*d*Q(2,3)==12*x**3+234*x*x+1480*x+3040
        assert min(a,b,v,ll,h,c0,c5-Q(5,2))>0
    return r, a,b,v,ll,h

def conn_tree_sums(k):
    """Möbius sums on every graph mask, then an independent vertex deletion test."""
    pairs=list(combinations(range(k),2))
    val=[]
    for mask in range(1<<len(pairs)):
        comp=list(range(k))
        for z,(i,j) in enumerate(pairs):
            if mask>>z&1:
                a,b=comp[i],comp[j]
                comp=[a if x==b else x for x in comp]
        val.append((-1)**(k-1+mask.bit_count()) if len(set(comp))==1 else 0)
    for z in range(len(pairs)):
        for m in range(len(val)):
            if m>>z&1: val[m]+=val[m^(1<<z)]
    assert min(val)>=0
    return pairs,val

def mask_replay():
    allv={k:conn_tree_sums(k) for k in range(3,7)}
    for k in range(4,7):
        ee,vals=allv[k]
        rest=[
            [ee.index(z) for z in combinations([i for i in range(k) if i!=x],2)]
            for x in range(k)
        ]
        touches=[[i for i,e in enumerate(ee) if x in e] for x in range(k)]
        for m,val in enumerate(vals):
            out=0
            for idxs,edges in zip(rest,touches):
                mm=sum((m>>i&1)<<j for j,i in enumerate(idxs))
                out+=allv[k-1][1][mm]*sum(m>>i&1 for i in edges)
            assert 2*val<=out
    print('All connected masks, sizes 3 through 6:',sum(len(x[1]) for x in allv.values()))
    print('Leaf-deletion mask checks, sizes 4 through 6:',sum(len(allv[k][1]) for k in (4,5,6)))

def graph_record(n,d,edges):
    edges={tuple(sorted(e)) for e in edges}
    m=2*d; V=n*m
    adj=[0]*V; rays=[[0]*n for _ in range(V)]
    mass=Counter()
    for x,y in edges:
        i,j=x//m,y//m
        assert i!=j and x<y
        adj[x]|=1<<y;adj[y]|=1<<x
        rays[x][j]+=1;rays[y][i]+=1
        mass[i,j]+=1
    assert max(x.bit_count() for x in adj)<=d
    e={I:Q(v,d*d) for I,v in mass.items()}
    eps=sum(e.values())
    s=[sum((w for I,w in e.items() if i in I),Q(0)) for i in range(n)]
    assert max(s)<=2
    U=2*(n-eps)
    H=sum(w*max(0,w-1) for w in e.values())
    L=sum(w*max(0,1-w) for w in e.values())
    def em(I):
        return e.get(tuple(sorted(I)),Q(0))
    kappa=sum(em((i,j))*em((i,k))*em((j,k)) for i,j,k in combinations(range(n),3))
    P=sum(e[I]*e[J] for I,J in combinations(e,2) if not set(I)&set(J))
    C=sum(e[I]*e[J]*e[K] for I,J,K in combinations(e,3) if len(set(I+J+K))==6)
    K=sum(x*x for x in s)-sum(x*x for x in e.values())
    M=sum(w*(s[i]+s[j]-w)**2 for (i,j),w in e.items())
    assert 2*P==eps**2-K
    assert 6*C==eps**3-3*eps*K+3*M-sum(x**3 for x in s)+sum(w**3 for w in e.values())-6*kappa
    p0=Q(n*(n-3),2); q0=Q(n*(n-4)*(n-5),6)
    assert P-p0>=-(n-Q(3,2))*U/2+(H-L)/2
    assert C-q0<=eps*(P-p0)-U*p0/2+n*n*U/2-U/3-2*H+Q(10,3)*L
    # Enumerate all rainbow triples and their actual edges. nu = W - T on a triple.
    g=t=v=n3=0
    for I in combinations(range(n),3):
        rr=[range(i*m,(i+1)*m) for i in I]
        for x,y,z in product(*rr):
            n3+=1
            k=(adj[x]>>y&1)+(adj[x]>>z&1)+(adj[y]>>z&1)
            if k<2: continue
            gg=k-1
            g+=gg;t+=k==3
            v+=gg*sum(rays[u][i] for u in (x,y,z) for i in I)
    g,t,v=Q(g,d**3),Q(t,d**3),Q(v,d**4)
    assert L<=U+2*g-t+v/4
    # Completely separate literal recursion over independent choices.
    ranks=[0]*7
    def dfs(i,bad,k):
        ranks[k]+=1
        if k==6: return
        for j in range(i,n):
            B=((1<<m)-1)&~(bad>>(j*m))
            while B:
                low=B&-B
                B-=low
                dfs(j+1,bad|adj[j*m+low.bit_length()-1],k+1)
    dfs(0,0,0)
    if n>=9:
        r,a,b,vv,ll,h=weights(n)
        score=Q(ranks[6],d**6)-r*Q(ranks[5],d**5)
        lower=a*U+b*g+vv*v+ll*t+h*H
        assert score>=lower, (n,d,score,lower)
        if n>=10:
            assert (score==0)==(U==0 and g==0 and H==0 and kappa==0)
    return ranks, n3

def cyclic(d,lengths):
    m=2*d;v=0;out=[]
    for ell in lengths:
        for j in range(ell):
            x=(v+j)*m
            y=(v+(j+1)%ell)*m+d
            out += list(product(range(x,x+d),range(y,y+d)))
        v+=ell
    return out

def randgraph(n,d,typ,rng):
    m=2*d;N=n*m
    if typ==0:
        allp=[(u,v) for u,v in combinations(range(N),2) if u//m!=v//m]
        rng.shuffle(allp)
        used=[0]*N;edges=[]
        for u,v in allp:
            if used[u]<d and used[v]<d and rng.randrange(10)<8:
                edges.append((u,v));used[u]+=1;used[v]+=1
        return edges
    if typ==1:
        e=cyclic(d,[n])
        return [z for z in e if rng.randrange(8)]
    if typ==2:
        e=cyclic(d,[3,n-3]);edges=set(map(lambda x:tuple(sorted(x)),e))
        for _ in range(12):
            (x,y),(z,w)=rng.sample(sorted(edges),2)
            u,v=tuple(sorted((x,w))),tuple(sorted((z,y)))
            if len({x,y,z,w})==4 and u[0]//m!=u[1]//m and v[0]//m!=v[1]//m and u not in edges and v not in edges:
                edges.remove((x,y));edges.remove((z,w));edges|={u,v}
        return list(edges)
    # Heavy independent paired components, including incomplete non-Kdd bipartite halves.
    return [((i*m)+a,(i+1)*m+(a+b)%m) for i in range(0,n-1,2) for a in range(m) for b in range(d)]

if __name__=='__main__':
    mask_replay()
    for n in range(9,1001): weights(n)
    rng=Random(601283)
    tests=[]
    for n,d,layout in [(9,1,[4,5]),(10,1,[10]),(10,1,[5,5]),(10,1,[3,7]),
                      (11,1,[3,4,4]),(12,1,[4,4,4]),(10,2,[5,5]),(10,2,[3,3,4])]:
        tests.append((n,d,cyclic(d,layout)))
    for n,d in [(9,1),(9,2),(10,1),(10,2),(11,1),(12,1)]:
        for typ in range(4):
            tests.append((n,d,randgraph(n,d,typ,rng)))
    counts=[graph_record(*z) for z in tests]
    print('Rational arithmetic gates:',992,'part counts')
    print('Literal fixtures:',len(counts),'rainbow triples:',sum(x[1] for x in counts),
          'independent rank-five sets:',sum(x[0][5] for x in counts),
          'independent rank-six sets:',sum(x[0][6] for x in counts))
