from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
def e(u,v): return (u,v) if u<v else (v,u)
def path_edges(P): return [e(u,v) for u,v in zip(P,P[1:])]
def row(a,i):
    return [x%(2*a) for k in range(a) for x in (i+k,i-k-1)]
def pack(parts, arcs):
    # parts are lists of distinct vertices. Each directed edge is owned by its tail.
    member={v:j for j,A in enumerate(parts) for v in A}
    assert all(A and len(A)%2==0 for A in parts)
    assert len(member)==sum(map(len,parts))
    tail=dict(arcs)
    assert len(tail)==len(arcs) and len({e(u,v) for u,v in arcs})==len(arcs)
    assert all(member[u]!=member[v] for u,v in arcs)
    pairs=[]; heavy=[]; receiver={}
    for j,A in enumerate(parts):
        a=len(A)//2
        c=Counter(tail[u] for u in A if u in tail)
        big=[v for v in c if c[v]>a]
        assert len(big)<=1
        if big:
            v=big[0]; delta=c[v]-a
            assert v not in tail and v not in receiver
            receiver[v]=j
            H=[x for x in A if tail.get(x)==v]
            T=[x for x in A if tail.get(x)!=v]
            z=list(zip(H[:delta],H[delta:2*delta]))+list(zip(H[2*delta:],T))
            heavy.append((v,delta,H))
        else:
            S=sorted(A,key=lambda u:(u not in tail,tail.get(u,u),u))
            z=list(zip(S[:a],S[a:]))
            heavy.append(None)
        assert len(z)==a
        pairs.append(z)
    partner={u:w for j in pairs for u,w in j+[t[::-1] for t in j]}
    # Existing opposite-end heads are invariant under relabeling the heavy class.
    avoids=0
    for i,h in enumerate(heavy):
        if not h: continue
        v,delta,H=h
        f=tail.get(partner[v])
        if f in H:
            avoids+=1
            if f in [u for u,_ in pairs[i][:delta]]:
                spare=next(x for x in H if x not in [u for u,_ in pairs[i][:delta]])
                pairs[i]=[tuple(spare if x==f else f if x==spare else x for x in t) for t in pairs[i]]
                assert f not in [u for u,_ in pairs[i][:delta]]
    base=[]; spill={}; terminal_count=Counter()
    for j,Z in enumerate(pairs):
        a=len(Z)
        label=[t[0] for t in Z]+[t[1] for t in Z]
        h=heavy[j]
        if h: spill[h[0]]=[h[0]]+label[:h[1]]
        for i,(u,w) in enumerate(Z):
            P=[label[t] for t in row(a,i)]
            assert P[0]==u and P[-1]==w
            if h and i<h[1]:
                v=h[0]
                assert tail[u]==tail[w]==v
                if i==0:
                    P=P+[v]
                else:
                    assert P[1]==label[i-1]
                    P=P[1:]+[v,u]
            else:
                if u in tail:P=[tail[u]]+P
                if w in tail:P=P+[tail[w]]
            assert len(P)==len(set(P))
            for x in (P[0],P[-1]):
                if member[x]==j: terminal_count[x]+=1
            base.append((j,P))
    for v in receiver: assert terminal_count[v]==1
    paths=[]
    for j,P in base:
        x,y=P[0],P[-1]
        if x in spill and member[x]==j: P=spill.pop(x)[1:][::-1]+P
        if y in spill and member[y]==j: P=P+spill.pop(y)[1:]
        assert len(P)==len(set(P)) and len(P)>1
        paths.append(P)
    assert not spill
    expected={e(u,v) for A in parts for u,v in combinations(A,2)}
    expected.update(e(u,v) for u,v in arcs)
    edges=[f for P in paths for f in path_edges(P)]
    assert set(edges)==expected and len(edges)==len(expected)
    assert len(paths)==sum(map(len,parts))//2
    return len(expected),len(receiver),avoids
def orient_two(A,B,J):
    V=A+B; N={x:set() for x in V}
    for u,v in J: N[u].add(v); N[v].add(u)
    unseen=set(V); out=[]
    cap={u:len(B)//2 for u in A}|{v:len(A)//2 for v in B}
    while unseen:
        v=min(unseen); C={v}; Q=[v]
        for u in Q:
            for w in N[u]-C: C.add(w);Q.append(w)
        unseen-=C
        m=sum(len(N[v]) for v in C)//2
        absheavy=[v for v in C if len(N[v])>=cap[v]+2]
        if m>len(C) or len(absheavy)>1-(m==len(C)): return None
        if m<len(C):
            Q=[absheavy[0] if absheavy else min(C,key=lambda x:(len(N[x]),x))]
            S=set(Q)
            for u in Q:
                for w in N[u]-S:
                    out.append((w,u));Q.append(w);S.add(w)
        else:
            active=set(C);deg={u:len(N[u]) for u in C}
            Q=[u for u in C if deg[u]==1]
            for u in Q:
                if u not in active:continue
                Vj=N[u]&active
                assert len(Vj)==1
                w,=Vj
                out.append((u,w));active.remove(u);deg[w]-=1
                if deg[w]==1:Q.append(w)
            x=min(active);Q=[x];prev=-1
            while True:
                y=min((N[Q[-1]]&active)-{prev})
                if y==x:break
                prev=Q[-1];Q.append(y)
            assert set(Q)==active
            out+=list(zip(Q,Q[1:]+Q[:1]))
    assert {e(u,v) for u,v in out}=={e(u,v) for u,v in J}
    return out
def verify():
    rng=Random(35583);stat=Counter()
    def good(parts,J):
        s,k,t=pack(parts,J)
        stat.update(cases=1,edges=s,spills=k,avoided=t)
    for a,b in [(1,1),(1,2),(1,3),(2,2)]:
        A=list(range(2*a));B=list(range(2*a,2*a+2*b))
        E=list(product(A,B))
        for bits in range(1<<len(E)):
            J=[x for i,x in enumerate(E) if bits>>i&1]
            arcs=orient_two(A,B,J)
            if arcs is not None:good([A,B],arcs)
    for k in range(2,21):
        A=list(range(2*k));B=list(range(2*k,4*k))
        good([A,B],[(u,B[0]) for u in A])
        good([A,B],orient_two(A,B,[(u,v) for i,u in enumerate(A) for v in (B[i],B[(i+1)%len(B)])]))
        for _ in range(7):
            # A crossing tree planted with a heavy apex. Its recipient's paired endpoint
            # may extend back into the heavy-source clique.
            T=[(u,B[0]) for u in A[:k+2]]
            T.extend((rng.choice(A[:k+2]),v) for v in B[1:])
            arcs=orient_two(A,B,T)
            if arcs is not None:good([A,B],arcs)
    for _ in range(1000):
        sizes=[2*rng.randint(1,8) for _ in range(3)]
        X=[list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(3)]
        # Two independently overloaded source cliques, with distinct free recipients.
        # If the recipients are paired, this invokes legitimate two-ended splicing.
        heavyA=X[2][0];heavyB=X[2][len(X[2])//2]
        L=[(x,heavyA) for x in X[0]]+[(x,heavyB) for x in X[1]]
        L.extend((v,rng.choice(X[i%2])) for i,v in enumerate(X[2]) if v not in (heavyA,heavyB) and i<max(2,len(X[2])//2))
        for A in X:rng.shuffle(A)
        good(X,L)
    A=list(range(6));B=list(range(6,12))
    # The mandatory avoidance really occurs: v=9 is paired with 6 and 6->0.
    # The spill from A begins with the default label 0, then relabels to avoid it.
    good([A,B],[(u,9) for u in range(6)]+[(6,0)])
    assert stat['avoided']>0 and stat['spills']>=2000
    print(dict(stat))
if __name__=='__main__':verify()
