from collections import defaultdict
from itertools import combinations
from random import Random


def bits(M):
    while M:
        x = M & -M
        yield x.bit_length()-1
        M ^= x


def by_left(R,k):
    D=[0]*k
    for j,V in enumerate(R):
        assert V>>k == 0
        for i in bits(V):
            D[i] |= 1<<j
    return D


def closure_path(G,l,r,counters):
    # G: mutable adjacency-bitset graph on ordinary left vertices.
    G = G.copy()
    k=len(G); N=k+1; dummy=k
    G.append((1<<l)|(1<<r))
    G[l] |= 1<<dummy
    G[r] |= 1<<dummy
    added=[]
    for i in range(k):
        for j in range(i+1,k):
            if G[i]>>j&1:
                continue
            assert G[i].bit_count()+G[j].bit_count()>=N
            G[i] |= 1<<j
            G[j] |= 1<<i
            added.append((i,j))
    cyc=[dummy,l]+[i for i in range(k) if i not in (l,r)]+[r]
    counters["closure_edges"] += len(added)
    for i,j in reversed(added):
        G[i] ^= 1<<j
        G[j] ^= 1<<i
        at=cyc.index(i)
        if cyc[(at+1)%N]==j:
            path=cyc[at:]+cyc[:at]
            path=[path[0]]+path[:0:-1]
        elif cyc[at-1]==j:
            path=cyc[at:]+cyc[:at]
        else:
            continue
        assert path[0]==i and path[-1]==j
        z=next(t for t in range(N-1)
               if (G[i]>>path[t+1]&1) and (G[j]>>path[t]&1))
        cyc=path[:z+1]+path[z+1:][::-1]
        assert all(G[x]>>y&1 for x,y in zip(cyc,cyc[1:]+cyc[:1]))
        counters["cycle_repairs"] += 1
    t=cyc.index(dummy)
    P=cyc[t+1:]+cyc[:t]
    if P[0]!=l: P.reverse()
    assert (P[0],P[-1])==(l,r)
    return P


def find_order(R,p,n,m,b,counters):
    k=p+1; q=len(R); s=n+m; h=2*b-1
    assert q==p+s and all(x.bit_count()<=b for x in R)
    D=by_left(R,k)
    assert max(x.bit_count() for x in D)<=p-1
    G=[0]*k
    for a in range(k):
        for z in range(a+1,k):
            if (D[a]|D[z]).bit_count()<=q-h:
                G[a] |= 1<<z
                G[z] |= 1<<a
    c=b*(s+1)//(s-2*b+3)
    for a,M in enumerate(G):
        t=q-D[a].bit_count()
        missing = p-M.bit_count()
        assert missing*(t-h+1)<=b*t
        assert missing<=c
    assert p>=2*c+2
    twins=defaultdict(list)
    if s==2*b-2:
        for a,V in enumerate(D):
            if V.bit_count()==p-1: twins[V].append(a)
    fat=[A for A in twins.values() if len(A)==b]
    if fat:
        assert len(fat)==1
        X=fat[0]
        assert all(not (D[j]&D[X[0]]) for j in range(k) if j not in X)
        a,z=[j for j,V in enumerate(D) if V==0][:2]
        P=[a]+X+[z]+[j for j in range(k) if j not in X and j not in (a,z)]
        counters["grouped_twins"]+=1
    else:
        if max(n,m)<=2*p:
            l,r=[j for j,V in enumerate(D) if V.bit_count()<=p-2*b+2][:2]
        else:
            assert min(n,m)>=2*b-2
            l=0
            r=next(j for j in range(1,k) if (D[l]&D[j]).bit_count()<=p-2*b+2)
            counters["large_quotas"]+=1
        P=closure_path(G,l,r,counters)
    assert sorted(P)==list(range(k))
    assert all(G[x]>>y&1 for x,y in zip(P,P[1:]))
    a,z=P[0],P[-1]
    assert D[a].bit_count()<=p+m-h
    assert D[z].bit_count()<=p+n-h
    assert (D[a]&D[z]).bit_count()<=p-2*b+2
    if fat:
        where=sorted(P.index(x) for x in fat[0])
        assert where==list(range(where[0],where[0]+b))
    return P


def match_and_check(R,P,n,m):
    p=len(P)-1; q=len(R)
    bridge=[(1<<a)|(1<<z) for a,z in zip(P,P[1:])]
    slot=bridge+[1<<P[0]]*n+[1<<P[-1]]*m
    assert len(slot)==q
    permit=[sum(1<<j for j,t in enumerate(R) if not (t&mask)) for mask in slot]
    mate=[-1]*q; F=(1<<q)-1
    def insert(i):
        nonlocal S,F
        empty=permit[i]&F
        if empty:
            x=empty&-empty; j=x.bit_length()-1
            F ^= x; mate[j]=i
            return True
        while C:=permit[i]&S:
            x=C&-C; j=x.bit_length()-1
            S ^= x
            if insert(mate[j]):
                mate[j]=i
                return True
        return False
    S=0
    for i in sorted(range(q),key=lambda i:permit[i].bit_count()):
        S=(1<<q)-1
        assert insert(i)
    assert F==0 and sorted(mate)==list(range(q))
    out=[-1]*q
    for j,i in enumerate(mate):
        out[i]=j
    # Independently inspect every actual blue tree edge.
    edges=[(a,out[i]) for i,(a,z) in enumerate(zip(P,P[1:]))]
    edges += [(z,out[i]) for i,(a,z) in enumerate(zip(P,P[1:]))]
    edges += [(P[0],j) for j in out[p:p+n]]
    edges += [(P[-1],j) for j in out[p+n:]]
    assert len(set(edges))==2*p+n+m
    assert all(not(R[j]>>a&1) for a,j in edges)
    return len(edges)


def twin_cut(b,p):
    R=[(1<<b)-1]*(p-1)
    for j in range(2*b-1):
        R.append(((1<<b)-1)<<(b*(j+1)))
    # A deliberately failing order through a zero-degree vertex between each twin.
    D=by_left(R,p+1)
    zero=[i for i in range(p+1) if not D[i]]
    old=[]
    for i in range(b): old.extend((zero[i],i))
    old.append(zero[b])
    bridge=[(1<<a)|(1<<z) for a,z in zip(old,old[1:])]
    assert len(bridge)==2*b
    assert sum(any((V&h)==0 for h in bridge) for V in R)==2*b-1
    assert max(map(int.bit_count,R))==b
    return R


def check_centres():
    trials=0; good=0
    for b in range(2,7):
        for p in range(2*b,2*b+4):
            red=[sum(1<<i for i in U) for U in combinations(range(p+1),b)]
            covers=[(M,(M|M>>1)&((1<<p)-1)) for M in red]
            for E in combinations(range(p),2*b):
                A=sum(1<<i for i in E)
                exact=[M for M,C in covers if C&A==A]
                groups=[]
                for i in E:
                    if groups and groups[-1][-1]==i-1: groups[-1].append(i)
                    else: groups.append([i])
                if any(len(H)%2 for H in groups):
                    assert exact==[]
                else:
                    expected=sum(1<<(i+1) for H in groups for i in H[::2])
                    assert exact==[expected]
                    assert not (expected&expected>>1)
                    good+=1
                trials+=1
    return trials,good


def main():
    rng=Random(20261221071)
    C=defaultdict(int)
    print("exact two-b bridge subsets and feasible unique covers:",check_centres())
    for b in [3,4,5,6]:
        p=4*b*b-2*b+2
        R=twin_cut(b,p)
        P=find_order(R,p,b-1,b-1,b,C)
        C["literal_blue_edges"]+=match_and_check(R,P,b-1,b-1)
        C["explicit_twins"]+=1
    for b in [3,4,5,6]:
        for case in range(92):
            if case%3==0:
                p=4*b*b-2*b+2+(case%2)
                n,m=b-1,b-1
            elif case%3==1:
                p=2*b*b+2+(case%4)
                n,m=b,b-1
            else:
                p=2*b*b+2
                n,m=2*p+3,2*b-2
            k=p+1; q=p+n+m
            H=case%b
            R=[(1<<H)-1 if j<p-1 else 0 for j in range(q)]
            D=[p-1]*H+[0]*(k-H)
            for j in range(q):
                u=case%4
                cap=[b, b-1, rng.randrange(b+1), b][u]
                if cap<R[j].bit_count(): cap=R[j].bit_count()
                candidates=[i for i in range(H,k) if D[i]<p-1]
                picks=rng.sample(candidates,min(len(candidates),cap-R[j].bit_count()))
                if u==3 and j%5==0: picks=picks[:1]
                for i in picks: R[j]|=1<<i; D[i]+=1
            P=find_order(R,p,n,m,b,C)
            C["literal_blue_edges"]+=match_and_check(R,P,n,m)
            C["seeded_cuts"]+=1
    assert C["closure_edges"] and C["cycle_repairs"] and C["grouped_twins"]==4
    print("full embeddings, replay stats:",dict(sorted(C.items())))


if __name__=="__main__":
    main()
