from collections import Counter
from itertools import combinations
from random import Random
from graph_verify import e,ef,ends,cert,nb,exact_opt,marked_partition,fan_add

def fuse(E,T,X,H,cut,P,routes=()):
    V={v for a in E for v in a}
    J=V-T
    assert X<=H<=T
    EI={a for a in E if set(a)<=T}
    U={a for a in E if set(a)<=J} | {a for a in E if set(a)&X and set(a)&J}
    caps={i:t for i,t,j in cut}
    out=U|{e(i,j) for i,_,j in cut}
    assert EI|U|{e(t,j) for _,t,j in cut} == E
    assert not EI&U
    assert not set(caps)&V
    assert len(set(caps.values()))==len(caps)
    assert not set(caps.values())&H
    cert(P,out)
    groups=[tuple(v for v in row if v in caps) for row in P]
    groups=list(filter(None,groups))
    Z=max(V|caps.keys())+1
    marks={Z+i:g for i,g in enumerate(groups)}
    allmarks=H|marks.keys()
    S={e(a,caps[i]) for a,g in marks.items() for i in g}
    A=EI|S
    F=nb(A)
    EE={v for v in T if len(F.get(v,()))%2==0}
    assert H<=EE
    removed=[x for p in routes for x in ef(p)]
    endpoints=[i for p in routes for i in (p[0],p[-1])]
    assert len(set(endpoints))==len(endpoints) and set(endpoints)==EE-H
    assert len(set(removed))==len(removed) and set(removed)<=EI
    assert all(not set(p[1:-1])&EE for p in routes)
    A-=set(removed)
    Q=marked_partition(T-H,allmarks,A)
    relays=0
    for p in routes:
        for i,(a,b) in enumerate(zip(p,p[1:])):
            counts=ends(Q)
            assert counts[a]==1+int(i>0) and counts[b]==1
            blank=sum(counts[x]==0 for x in nb(A).get(b,()))
            assert blank<counts[a]
            support=list(map(set,Q))
            assert fan_add(Q,[a],b)==a
            assert sum(o!=set(row) for o,row in zip(support,Q))==1
            assert all(o==set(row) or set(row)==o|{b} for o,row in zip(support,Q))
            A.add(e(a,b))
            relays+=1
    cert(Q,EI|S)
    assert all(len(set(p)&allmarks)<=1 for p in Q)
    before=ends(Q)
    assert all(before[x]==0 for x in H)
    kept=[]; arms={}; joined_has_x=0
    for p in Q:
        c=next((x for x in p if x in marks),None)
        if c is None:
            kept.append(p); continue
        j=p.index(c)
        for arm in filter(None,(p[:j][::-1],p[j+1:])):
            assert not set(arm)&X
            i,=filter(lambda i: caps[i]==arm[0],marks[c]); assert i not in arms
            arms[i]=arm
    assert arms.keys()==caps.keys()
    for p in P:
        a,b=p[0],p[-1]
        joined_has_x+=bool((a in arms or b in arms) and set(p)&X)
        if a in arms: p=arms[a][::-1]+p[1:]
        if b in arms: p=p[:-1]+arms[b]
        kept.append(p)
    cert(kept,E)
    outside=ends(P); actual=ends(kept)
    assert all(actual[x]==outside[x] for x in J|X)
    assert all(actual[x]==before[x] for x in T-X)
    assert 2*len(kept)+len(H)+len(cut)==2*len(P)+len(T)
    return kept,joined_has_x,relays

def cycle(xs):
    return set(ef(xs+xs[:1]))

def randomized_fixtures():
    rng=Random(583159)
    stats=Counter()
    for k in (1,2,4,7):
        for i in range(24):
            q=i%7; h=k+i%3
            X=set(range(k)); H=set(range(h))
            nei=list(range(h,3*h)); ports=list(range(3*h,3*h+q))
            T=H|set(nei+ports)
            EI={(j,h+2*j+t) for j in H for t in (0,1)}
            routes=[]
            if i%2:
                g,w,v,pad0,pad1=range(len(T),len(T)+5)
                rr=[g,pad0,w,pad1,v]
                T.update(rr)
                for x in rr:
                    leaf=len(T); T.add(leaf); EI.add(e(x,leaf))
                routes=[(g,w,v)]; EI.update(ef(routes[0]))
            else: rr=[]
            cyc=rr+nei+ports
            if len(cyc)>=3: EI.update(cycle(cyc))
            else:
                # No ordinary ports: the two spokes already provide odd ends.
                assert len(cyc)==2 and h==1 and not q and not rr
            nxt=len(T)
            xs=sorted(X);rng.shuffle(xs)
            chain=[]
            for x in xs:
                chain.extend((nxt,x));nxt+=1
            chain.append(nxt);nxt+=1
            # The main exterior row contains interface sites. Its paired-cap
            # subtree splice must not revisit them.
            pending=[]
            if q:
                pending.append((ports[0],chain[0]))
            if q>=2:
                pending.append((ports[1],chain[-1]))
            P=[]
            for x in xs:
                for _ in range(2+rng.randrange(5)+(i%3==0)*h):
                    P.append((x,nxt));nxt+=1
            for x in ports[2:]:
                stem=rng.choice(chain[::2])
                pending.append((x,stem))
            cut=[(nxt+j,t,s) for j,(t,s) in enumerate(pending)]
            if q: chain.insert(0,cut[0][0])
            if q>=2: chain.append(cut[1][0])
            P.append(tuple(chain))
            P.extend((s,f) for f,t,s in cut[2:])
            opts={i:t for i,t,s in cut}
            outer={e(opts.get(u,u),opts.get(v,v)) for row in P for u,v in ef(row)}
            G=EI|outer
            assert len(set(x for z in G for x in z))==nxt
            R,join,steps=fuse(G,T,X,H,cut,P,routes)
            stats["total"]+=1
            stats["routes"]+=steps
            stats["splices-visiting-interface"]+=join
            stats["q-real-greater-than-shore-order"]+=len([a for a in G if len(set(a)&T)==1])>len(T)
            stats["shared-endpoints-retained"]+=sum(ends(P)[x] for x in X)
    return dict(sorted(stats.items()))

def exact_fixtures():
    a,b,c,d,e1,f=range(3,9)
    T=set(range(9)); X={0,1}; H={0,1,2}
    EI=cycle([a,b,c,d,e1,f])|{(0,a),(0,b),(1,c),(1,d),(2,e1),(2,f)}
    U=cycle([0,9,10])|cycle([1,11,12,13,14,15])
    G=EI|U
    P=exact_opt(9,U); R,_,_=fuse(G,T,X,H,[],P)
    assert len(R)==7 and len(R)<=len(set(v for a in G for v in a))//2
    # This has an odd leafless exterior component. The surplus hidden vertex
    # not used as interface pays for it.
    T2={0,1,2};X2={0}
    U2={e(0,i) for i in range(3,8)}
    P2=exact_opt(6,U2)
    G2=U2|{(0,1),(0,2)}
    R2,_,_=fuse(G2,T2,X2,X2,[],P2)
    assert len(R2)==4
    return {"odd-leafless-plus-even":len(R),"one-shared-stem-five-crossings":len(R2)}

def parts(n,k):
    if not n: yield ()
    for x in range(k,n+1):
        for rest in parts(n-x,x): yield (x,)+rest

def budget_fixtures():
    stats=Counter()
    for N in range(4,23,2):
        for w in range(1,N):
            for q in range(w+1):
                M=N-w+q
                for ds in parts(M,2):
                    if any(d>=N for d in ds): continue
                    O=[i for i,d in enumerate(ds) if d%2]
                    for bits in range(1<<len(O)):
                        leafless={i for j,i in enumerate(O) if bits>>j&1}
                        if any(ds[i]+1>=N for i in leafless): continue
                        heavy=sum(i not in leafless and d%2 and 2*(d-1)>=N for i,d in enumerate(ds))
                        savings=sum(i not in leafless and d%2 and 2*(d-1)<N for i,d in enumerate(ds))
                        assert heavy<=1
                        B=len(leafless)
                        bound=sum((d+int(i in leafless or 2*(d-1)>=N))//2 for i,d in enumerate(ds))
                        assert 2*bound==M+B+heavy-savings
                        for h in range((w-q)%2,w-q+1,2):
                            if B+heavy-savings>h+1: continue
                            p=bound+(w-h-q)//2
                            assert p<=N//2
                            stats["bounds"]+=1; stats["leafless-paid"]+=B>0
    return dict(sorted(stats.items()))

def main():
    print("shared-port lifts",randomized_fixtures())
    print("literal exact witnesses",exact_fixtures())
    print("disconnected component-budget checks",budget_fixtures())

if __name__=='__main__': main()
