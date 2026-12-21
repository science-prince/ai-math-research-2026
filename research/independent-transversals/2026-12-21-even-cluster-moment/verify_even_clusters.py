from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import Random
from fractions import Fraction as Q

H = [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]
Hp = [[-x for x in H[0]]] + H[1:]

@cache
def kappa(k):
    if k%2: return 0
    if k<2: raise ValueError(k)
    return 1-sum(comb(k-1,t-1)*kappa(t) for t in range(2,k,2))

def moment_sign(mu,u):
    n,m=len(mu),len(u[0])
    return Q(sum(prod(mu[i]+sum(x*s for x,s in zip(u[i],eps))
                      for i in range(n)) for eps in product((-1,1),repeat=m)),2**m)

def moment_hyper(mu,u):
    n,m=len(mu),len(u[0]); by=[[] for _ in range(n)]
    for k in range(2,n+1,2):
        for I in combinations(range(n),k):
            w=kappa(k)*sum(prod(u[i][j] for i in I) for j in range(m))
            if w:
                b=sum(1<<i for i in I)
                for i in I: by[i].append((b,w))
    @cache
    def Z(s):
        if not s: return 1
        bit=s&-s; i=bit.bit_length()-1
        return mu[i]*Z(s^bit)+sum(w*Z(s^b) for b,w in by[i] if s&b==b)
    return Z((1<<n)-1)

def fixture_cells(c,signs):
    return [[(c-1,1) if z>0 else (1,c-1) for z in row] for row in signs]

def restricted_count(cells):
    n=len(cells); m=len(cells[0]); counts=[0]*(m+1)
    for assignment in product(range(m), repeat=n):
        touched=set(assignment)
        weight=prod(sum(prod(cells[i][j][side] for i in range(n) if assignment[i]==j)
                        for side in (0,1)) for j in touched)
        counts[len(touched)] += weight
    return counts

def build(c,signs):
    cells=fixture_cells(c,signs); d=2*c+1
    parts=[[] for _ in range(4)]; comps=[[] for _ in range(4)]; adj=[]
    def v(i):
        idx=len(adj);adj.append(set());parts[i].append(idx);return idx
    def edge(x,y):
        assert x!=y and y not in adj[x]
        adj[x].add(y);adj[y].add(x)
    for j in range(4):
        side=[[v(i) for i in range(4) for _ in range(cells[i][j][s])] for s in (0,1)]
        large,small=sorted(side,key=len,reverse=True)
        for t,y in enumerate(small):
            edge(large[t],y)
            if t: edge(large[t-1],y)
        for t,x in enumerate(large[len(small):]):
            edge(x,small[t%len(small)])
        comps[j]=large+small
        # These core vertices are available for links without touching the max-degree witness.
        assert max(map(lambda x:len(adj[x]),comps[j]))<=5
        if j==0:
            y=small[0]
            for x in large:
                if len(adj[y])==d: break
                if x not in adj[y]:edge(x,y)
            assert len(adj[y])==d
    extra=[v(i) for i in range(4) for _ in range(2)]
    for j in range(3):
        edge(extra[j],comps[j][0]);edge(extra[j],comps[j+1][1])
    for x in extra[3:]:edge(x,comps[0][2])
    seen={0}; q=[0]
    for x in q:
        for y in adj[x]-seen: seen.add(y);q.append(y)
    assert len(seen)==len(adj)
    assert [len(row) for row in parts]==[2*d]*4
    assert max(map(len,adj))==d
    excluded=set(extra)
    assert [len(C) for C in comps]==[4*c]*4
    for C in comps:
        sh=set(C); seen={C[0]}; q=[C[0]]
        for x in q:
            for y in (adj[x]&sh)-seen: seen.add(y);q.append(y)
        assert seen==sh and set.union(*(adj[x] for x in C)) <= sh|excluded
    return parts,adj

def literal_full(parts,adj):
    A,B,C,D=parts
    bix={v:i for i,v in enumerate(B)}
    cix={v:i for i,v in enumerate(C)}
    dix={v:i for i,v in enumerate(D)}
    mB=(1<<len(B))-1; mC=(1<<len(C))-1; mD=(1<<len(D))-1
    def allowed(x,mask,mp):
        return mask^sum(1<<mp[z] for z in adj[x] if z in mp)
    Bmask={x:allowed(x,mB,bix) for x in A}
    Cmask={x:allowed(x,mC,cix) for x in A+B}
    Dmask={x:allowed(x,mD,dix) for x in A+B+C}
    cd=[Dmask[z] for z in C]
    result=0
    for x in A:
        bm=Bmask[x]
        while bm:
            bit=bm&-bm;bm^=bit
            y=B[bit.bit_length()-1]
            cm=Cmask[x]&Cmask[y]; dm=Dmask[x]&Dmask[y]
            while cm:
                bit=cm&-cm;cm^=bit
                result+=(dm&cd[bit.bit_length()-1]).bit_count()
    return result

def main():
    assert [kappa(k) for k in (2,4,6,8)]==[1,-2,16,-272]
    rng=Random(35184)
    repetitions=420
    for _ in range(repetitions):
        n=rng.randrange(1,9);m=rng.randrange(1,7)
        u=[[rng.randrange(-3,4) for _ in range(m)] for _ in range(n)]
        mu=[sum(abs(t) for t in row)+rng.randrange(1,4) for row in u]
        assert moment_sign(mu,u)==moment_hyper(mu,u)
    print("exact sign enumeration vs independent hyperedge recursion:",repetitions)
    for c in (73,79,101):
        for signs,sigma in ((Hp,1),(H,-1)):
            mu=[2*c]*4
            # Use doubled cell weights throughout to avoid half-integral biases.
            scaled_u=[[x*(c-2) for x in row] for row in signs]
            assert all(sum(x*y for x,y in zip(row,s))==0
                       for row,s in combinations(signs,2))
            Z=moment_sign([4*c]*4,scaled_u)
            assert Z==moment_hyper([4*c]*4,scaled_u)
            low=32*c**4+sigma*(c-2)**4
            assert Z==8*low
            L=restricted_count(fixture_cells(c,signs))
            assert Q(sum(2**(4-k)*v for k,v in enumerate(L)),16)==Z/16
            assert sum(L)>low
            print("c",c,"sign",sigma,"twice moment",low,"parts-used",L)
        all_edges=2*(2*c+1)**4
        assert 32*c**4<all_edges<32*c**4+(c-2)**4
        assert 4096*(c-1)**2<all_edges
        parts,adj=build(c,Hp)
        print("connected original, verified max-degree",2*c+1,"and target",all_edges)
        if c==73:
            x=literal_full(parts,adj)
            y=literal_full(list(reversed(parts)),adj)
            assert x==y
            print("literal full graph count (two part orders):",x)

if __name__=="__main__":
    main()
