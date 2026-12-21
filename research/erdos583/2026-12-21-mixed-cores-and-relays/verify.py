from itertools import combinations
from random import Random
from graph_verify import e,ef,ends,cert,nb,fan_add,marked_partition,restore_order,exact_opt,connected

def bridge_check():
    tested = 0
    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        for bm in range(1<<len(pairs)):
            J = {a for i,a in enumerate(pairs) if bm>>i&1}
            if n>1 and not connected(n,J): continue
            for v in range(n):
                K = J|{(v,n)}
                X = e(v,v+n)
                B = J|{(a+n,b+n) for a,b in J}|{X}
                U = exact_opt(n+1,K); V = exact_opt(2*n,B)
                cert(U,K); cert(V,B)
                assert len(V)+1 == 2*len(U)
                S = [[],[]]
                for p in V:
                    if X not in ef(p):
                        i = int(p[0]>=n)
                        assert all(int(x>=n)==i for x in p)
                        S[i].append(p)
                    else:
                        if p[0]>=n: p=p[::-1]
                        j=p.index(v)
                        assert p[j+1]==v+n
                        S[0].append(p[:j+1]+(2*n,))
                        S[1].append((2*n+1,)+p[j+1:])
                cert(S[0],J|{(v,2*n)})
                cert(S[1],{(a+n,b+n) for a,b in J}|{(v+n,2*n+1)})
                assert sum(map(len,S)) == len(V)+1
                tested+=1
    return tested

def part(n,k=1):
    if not n:
        yield ()
    for x in range(k,n+1):
        for xs in part(n-x,x):
            yield (x,)+xs

def budget_check():
    ct=odd=0
    for N in range(2,30,2):
        for s in range(N+1):
            for ws in part(s):
                cost=sum((w+int(2*(w-1)>=N))//2 for w in ws)
                assert 2*cost <= s+1
                assert sum(2*(w-1)>=N for w in ws)<=1
                # Set hidden=0: twice the abstract bound on the whole never
                # fits between the even N and N+2 after accounting for N-s.
                assert 2*cost+N-s<N+2
                ct+=1; odd+=any(w%2 and 2*(w-1)>=N for w in ws)
    return ct,odd

def lift(E,T,H,routes,cut,P):
    caps={i:u for i,u,_ in cut}
    assert len(set(caps.values()))==len(caps)
    groups=[g for p in P if (g:=tuple(v for v in p if v in caps))]
    assert sorted(i for g in groups for i in g)==sorted(caps)
    EI={a for a in E if set(a)<=T}; N=nb(E)
    EE={a for a in T if len(N.get(a,()))%2==0}
    bd=set(caps.values())
    assert H<=EE-bd and all(not(set(N[h])&H) for h in H)
    assert all(sum(h in H for h in N[x])+(x in bd)<=1 for x in T-H)
    endpoints=[x for p in routes for x in (p[0],p[-1])]
    edges=[a for p in routes for a in ef(p)]
    assert len(set(endpoints))==len(endpoints)
    assert len(edges)==len(set(edges)) and set(edges)<=EI
    assert set(endpoints)==EE-H
    assert all(len(p)>=2 and len(set(p))==len(p) and not (set(p[1:-1])&EE) for p in routes)
    j0=max(T|set(caps))+1
    extra={j0+i:g for i,g in enumerate(groups)}
    E0=(EI-set(edges))|{e(c,caps[i]) for c,g in extra.items() for i in g}
    marks=H|set(extra)
    Q=marked_partition(T-H,marks,E0)
    nw=set(E0); steps=late=0
    for p in routes:
        for j,(a,b) in enumerate(zip(p,p[1:])):
            ps=ends(Q); assert ps[a]==(1 if j==0 else 2) and ps[b]==1
            loss=sum(ps[x]==0 for x in nb(nw).get(b,()))
            assert ps[a]>loss
            late+=int(loss>0)
            was=[set(t) for t in Q]
            assert fan_add(Q,(a,),b)==a
            now=[set(t) for t in Q]
            assert sum(u!=v for u,v in zip(was,now))==1
            assert all(u==v or v==u|{b} and b not in u for u,v in zip(was,now))
            ps[a]-=1; ps[b]+=1
            assert ends(Q)==ps
            steps+=1; nw.add(e(a,b))
    cert(Q,E0|set(edges))
    assert all(len(set(p)&marks)<=1 for p in Q)
    expect=ends(Q)
    for x in T:
        if x in H or any(p[0]==x for p in routes): assert expect[x]==0
        elif any(p[-1]==x for p in routes): assert expect[x]==2
        else: assert expect[x]==1
    inner=[]; arms={}
    for p in Q:
        c=next((x for x in p if x in extra),None)
        if c is None: inner.append(p); continue
        ix=p.index(c)
        for a in (p[:ix][::-1],p[ix+1:]):
            if not a: continue
            i,=filter(lambda j:caps[j]==a[0],extra[c])
            assert i not in arms; arms[i]=a
    assert arms.keys()==caps.keys()
    for p in P:
        a,b=p[0],p[-1]
        if a in caps: p=arms[a][::-1]+p[1:]
        if b in caps: p=p[:-1]+arms[b]
        inner.append(p)
    cert(inner,E)
    ep=ends(inner)
    assert all(ep[x]==expect[x] for x in T)
    assert all(ep[x]==ends(P)[x] for x in set(N)-T)
    assert 2*len(inner)+len(H)+len(caps)==2*len(P)+len(T)
    return steps,late

def fixtures():
    rng=Random(583); ct=steps=late=hidden=shared_count=0
    for k in (3,5,7,9,11):
        for j in range(24):
            a=0; routes=[]; T=set(); E=set(); F=[]; W=[]; H=set()
            central=None
            for i in range(k):
                ell=rng.randint(2,6)
                vs=tuple(range(a,a+ell+1)); a+=ell+1
                if j%3==0 and ell>=3:
                    if central is None: central=vs[-2]
                    else: vs=vs[:-2]+(central,vs[-1])
                routes.append(vs)
                E.update(ef(vs)); T.update(vs); W.append(vs[1]); F.append(vs[-1])
            for w in sorted({x for p in routes for x in p[1:-1]}):
                T.add(a); E.add(e(w,a)); a+=1
            E.update(ef(W+W[:1]))
            E.update(combinations(sorted(F),2))
            if j%4==0:
                # Touch a native pendant on each of two distinct corridors by
                # a triangle on those pendants and the new odd guard.
                x,y=sorted(T-set(x for p in routes for x in p))[:2]
                g,h,l=range(a,a+3); a+=3
                T.update((g,h,l)); H={h}
                E.update({e(x,y),e(g,x),e(g,y),e(g,h),e(h,l)})
                hidden+=1
            ports=[x for p in routes for x in (p[0],p[-1])]
            rng.shuffle(ports); P=[]; cut=[]
            while ports:
                u=ports.pop(); v=a; f=a+1; a+=2
                E.add(e(u,v)); cut.append((f,u,v))
                if ports and rng.randrange(3):
                    u2=ports.pop(); f2=a; a+=1
                    if rng.randrange(2):
                        v2=a; a+=1; E.update({e(v,v2),e(u2,v2)})
                        P.append((f,v,v2,f2)); cut.append((f2,u2,v2))
                    else:
                        E.add(e(u2,v)); P.append((f,v,f2)); cut.append((f2,u2,v))
                else:
                    v2=a; a+=1; E.add(e(v,v2)); P.append((f,v,v2))
            out={x for x in E if not set(x)&T}|{e(i,v) for i,_,v in cut}
            cert(P,out)
            tt,ll=lift(E,T,H,routes,cut,P)
            # Every first port is isolated in the even induced graph, and as
            # a port it cannot be hidden. No R57 edge-matching applies.
            N=nb(E); EE={x for x in T if len(N.get(x,()))%2==0}
            assert all(not (set(N[p[0]])&EE) for p in routes)
            assert restore_order(EE-H,N,H,set()) is None
            shared_count+=int(sum(len(p[1:-1]) for p in routes)>len({x for p in routes for x in p[1:-1]}))
            ct+=1;steps+=tt;late+=ll
    return ct,steps,late,hidden,shared_count

def saturated_shore():
    fixtures=0
    # Matching saturated on T; J is disconnected. m=q, so old connected
    # size condition does not hold. L components are all odd paths of order 3.
    for q in (4,6,8,10,12,14,16):
        T=set(range(q))
        E=set(ef(list(range(q))+[0]))
        cut=[]; P=[]
        for u in range(q):
            x=q+2*u;y=x+1;l=3*q+u
            E.update({(u,x),(x,y)});cut.append((l,u,x));P.append((l,x,y))
        assert connected(3*q,E)
        assert lift(E,T,set(),[],cut,P)==(0,0)
        # Exactly 2q odd vertices in G; q paths are optimal by parity.
        assert sum(len(v)%2 for v in nb(E).values())==2*q
        fixtures+=1
    return fixtures

if __name__=="__main__":
    print("bridge exact with independent anchored path solver:",bridge_check())
    print("numeric budgets and heavy-odd cases:",budget_check())
    print("path-pair lifts, steps, tolerant steps, hidden fixtures, shared-internal fixtures:",fixtures())
    print("saturated matching disconnected cores, actual unqualified optimum:",saturated_shore())
