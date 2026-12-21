from collections import Counter
from itertools import combinations
from random import Random
from graph_verify import e, ef, cert, nb, exact_opt, marked_partition

def component(J,E,s):
    N=nb(E)
    seen={s}; todo=[s]
    while todo:
        for x in N.get(todo.pop(),()):
            assert x in J
            if x not in seen: seen.add(x); todo.append(x)
    return seen

def optimal(J,E):
    P=exact_opt(len(J),E)
    cert(P,E)
    return P

def cap_repair(V,E,x,y,u,v,other=()):
    """V contains only the core; other is a list (cap,stem)."""
    J=V|{a for a,_ in other}
    U=E|{e(a,b) for a,b in other}
    assert component(J,U,x)==J
    assert u not in J and v not in J and u!=v
    if x==y:
        P=optimal(J,U)+[(u,x,v)]
        mode="same-stem"
    elif e(x,y) not in U:
        H=U|{e(x,y)}
        Q=optimal(J,H)
        P=[]
        split=0
        for p in Q:
            if e(x,y) not in ef(p):
                P.append(p); continue
            if p.index(x)>p.index(y): p=p[::-1]
            j=p.index(x); assert p[j+1]==y
            P.extend((p[:j+1]+(u,), (v,)+p[j+1:]))
            split+=1
        assert split==1 and len(P)==len(Q)+1
        mode="virtual-nonedge"
    elif component(J,U-{e(x,y)},x)==J:
        H=U-{e(x,y)}
        P=optimal(J,H)+[(u,x,y,v)]
        mode="delete-nonbridge"
    else:
        return None,"bridge"
    cert(P,U|{e(u,x),e(v,y)})
    assert 2*len(P)<=len(J)+2
    return P,mode

def capped_pair_splice(A,B,x,y,u,v,P,Q):
    r,=[p for p in P if u in p]
    s,=[p for p in Q if v in p]
    if r[-1]!=u: r=r[::-1]
    if s[0]!=v: s=s[::-1]
    assert r[-2]==x and s[1]==y
    assert not set(r)&set(s)
    R=[p for p in P if u not in p]+[p for p in Q if v not in p]+[r[:-1]+s[1:]]
    cert(R,A|B|{e(x,y)})
    assert len(R)==len(P)+len(Q)-1
    return R

def check_small(vs, E, stats):
    n=len(vs)
    assert n%2==0 and n>=2
    for x in sorted(vs):
        for y in range(x,n):
            a,b=n,n+1
            P,mode=cap_repair(vs,E,x,y,a,b)
            total=E|{e(a,x),e(b,y)}
            if P is not None:
                opt=optimal(vs|{a,b},total)
                assert len(opt)<=len(P)
                stats[mode]+=1
                stats["uses-singleton-in-source"]+=mode=="virtual-nonedge" and any(
                    len(p)==2 and (a in p or b in p) for p in P)
                continue
            R=E-{e(x,y)}
            A=component(vs,R,x); B=component(vs,R,y)
            assert A|B==vs and not A&B
            Ex={z for z in R if set(z)<=A}|{e(x,a)}
            Ey={z for z in R if set(z)<=B}|{e(y,b)}
            u,v=n+2,n+3
            L=optimal(A|{a,u},Ex|{e(x,u)})
            M=optimal(B|{b,v},Ey|{e(y,v)})
            U=capped_pair_splice(Ex,Ey,x,y,u,v,L,M)
            assert len(U)==len(optimal(vs|{a,b},total))
            stats["bridge-optimal-splice"]+=1
            if len(A)%2==0:
                assert 2*len(U)<=n+2
                stats["even-cores"]+=1
            elif len(A)!=len(B):
                assert 2*len(U)<=n+2
                stats["unequal-odd-cores"]+=1
            else:
                stats["equal-odd-cores"]+=1
            # An internal shore consisting of a 2-vertex edge can be returned by subdivision.
            Q0=optimal(vs,E)
            W=[]
            for p in Q0:
                if e(x,y) not in ef(p):
                    W.append(p); continue
                if p.index(x)>p.index(y): p=p[::-1]
                i=p.index(x)
                W.append(p[:i+1]+(a,b)+p[i+1:])
            W.append((x,y))
            cert(W,total|{e(a,b)})
            assert len(W)==len(Q0)+1 and 2*len(W)<=n+2
            stats["subdivided-connected-two-shore"]+=1

def saturated_cycle(q):
    # N=2q, m=q. Both sides are q-cycles; every native is odd in the
    # full graph. All stems are even in J. Exterior caps are m=q distinct leaves.
    T=set(range(q)); J=set(range(q,2*q)); cut=[]
    JT={e(j,q+(j-q+1)%q) for j in J}
    TT={e(i,(i+1)%q) for i in T}
    for i in range(q): cut.append((2*q+i,i,q+i))
    G=JT|TT|{e(i,j) for _,i,j in cut}
    X,Y=q,q+(1 if q==3 else 2)
    u,v=2*q,2*q+(Y-q)
    other=[(f,j) for f,_,j in cut if f not in (u,v)]
    P,mode=cap_repair(J,JT,X,Y,u,v,other)
    caps={f:i for f,i,_ in cut}
    groups=[tuple(x for x in p if x in caps) for p in P]
    groups=[p for p in groups if p]
    marks={3*q+i:g for i,g in enumerate(groups)}
    Q=marked_partition(T,set(marks),TT|{e(m,caps[f]) for m,g in marks.items() for f in g})
    arms={}; result=[]
    for p in Q:
        ms=set(p)&marks.keys()
        if not ms: result.append(p);continue
        h,=ms; j=p.index(h)
        for arm in (p[:j][::-1],p[j+1:]):
            if arm:
                f,=filter(lambda f:caps[f]==arm[0],marks[h]);arms[f]=arm
    for p in P:
        a,b=p[0],p[-1]
        if a in arms: p=arms[a][::-1]+p[1:]
        if b in arms: p=p[:-1]+arms[b]
        result.append(p)
    cert(result,G)
    assert len(result)==len(P)==q
    return q,mode,len(result)

def main():
    stats=Counter()
    for n in (2,4):
        V=set(range(n)); E0=list(combinations(range(n),2))
        for bits in range(1<<len(E0)):
            E={a for i,a in enumerate(E0) if bits>>i&1}
            if component(V,E,0)==V: check_small(V,E,stats)
    rng=Random(58359)
    for t in range(36):
        n=6; V=set(range(n)); E={e(rng.randrange(v),v) for v in range(1,n)}
        for _ in range(t%3): E.add(e(*rng.sample(sorted(V),2)))
        check_small(V,E,stats)
    # This path core of order 8 plants an unequal 3+5 odd bridge split.
    V=set(range(8)); E={e(x,x+1) for x in range(7)}
    check_small(V,E,stats)
    print("two-cap surgeries and exact optima",dict(sorted(stats.items())))
    print("saturated all-odd prism fixtures",[saturated_cycle(q) for q in (3,4,5,6,7)])
if __name__=='__main__': main()
