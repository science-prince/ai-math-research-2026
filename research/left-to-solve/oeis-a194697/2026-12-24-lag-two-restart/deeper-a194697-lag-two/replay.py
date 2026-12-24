#!/usr/bin/env python3
from collections import defaultdict, Counter
D=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
def e(p,q): return (p,q) if p<=q else (q,p)
def x(p,q): return e((p[0],q[1]),(q[0],p[1]))
def active(p): return p!=(0,0) and p[0]<=2*p[1] and p[1]<=2*p[0]
def dirs(u,p):
    d=p[0]-u[0],p[1]-u[1]
    i=D.index(d)
    return D[(i+1)%8],D[(i-1)%8]
def grow(T):
    init=e((0,0),(1,1))
    G={init}; neigh=defaultdict(set); frontier={(1,1)}
    neigh[(0,0)].add((1,1)); neigh[(1,1)].add((0,0))
    for t in range(1,T+1):
        free=set(); tips=defaultdict(list); stuck=[]
        for p in frontier:
            if not active(p) or len(neigh[p])!=1:continue
            u=next(iter(neigh[p]))
            for dx,dy in dirs(u,p):
                q=p[0]+dx,p[1]+dy
                if e(p,q) in G: raise AssertionError((t,u,p,q))
                if dx and dy and x(p,q) in G:
                    stuck.append((u,p,q));continue
                free.add(e(p,q));tips[p].append(q)
        new=set()
        for p,q in free:
            if p[0]!=q[0] and p[1]!=q[1] and x(p,q) in free: raise AssertionError(('simult',t,p,q))
            new.add((p,q))
        yield t,G,neigh,tips,stuck,new
        G|=new;frontier=set()
        for p,q in new:
            neigh[p].add(q); neigh[q].add(p);frontier.add(p);frontier.add(q)


def lamp(a,j): return 0 <= j <= a and (j & a) == j
def lag2(A):
 E={}
 for a in range(1,A+1):
    O={}; V={}
    for j in range(a+1):
        if lamp(a-1,j) or lamp(a-1,j-1): continue
        parents=[]
        if E.get(j,0) in (1,2): parents.append('D')
        if lamp(a-1,j-2): parents.append('E')
        if lamp(a-1,j+1): parents.append('N')
        if len(parents)==1: O[j]=parents[0]
    for j,p in O.items():
        if p in ('N','D') and 1<=j<=a: V[j]=V.get(j,0)|1
        if p in ('E','D') and 1<=j+1<=a: V[j+1]=V.get(j+1,0)|2
    yield a,E,O
    E=V



def replay(T):
    steps=0; comparisons=0; captures=0; h1=0; lbase=0
    states={}
    for a,E,O in lag2(T//2): states[a]=(E,O)
    for t,G,neigh,tip,stuck,new in grow(T):
        a=t//2
        if t>=2:
            E,O=states[a]
            if t%2==0:
                for j in range(1,a):
                    p=(a+j-1,2*a-j-1)
                    incoming=neigh.get(p,set()); dirs0={(p[0],p[1]-1),(p[0]-1,p[1])}
                    exp=({(p[0],p[1]-1)} if E.get(j,0)&1 else set())|({(p[0]-1,p[1])} if E.get(j,0)&2 else set())
                    assert incoming==exp,(t,j,'even neighbor',incoming,exp)
                    comparisons+=1
            else:
                expect={(a+j,2*a-j) for j in O}
                observed={p for p in tip if sum(p)==3*a}
                assert observed==expect,(t,'lag origins',observed,expect)
                for j,z in O.items():
                    p=(a+j,2*a-j); u=next(iter(neigh[p]))
                    assert (p[0]-u[0],p[1]-u[1])==({'D':(1,1),'E':(1,-1),'N':(-1,1)}[z])
                    assert len(tip[p])==2 and z!='D'
                comparisons+=len(expect)+1

        if t>=3 and t%2==1:
            def formula(j):
                m,i=a-j+1,j-2
                if not (i>=0 and m>=4 and m%4==0): return False
                M,u,r=m//4,i//4,i%4
                A=not (u&M)
                return A and (r==0 or r==2 and bool((u+1)&(M-1)))
            assert {j:z for j,z in O.items()}=={j:('E' if formula(j) else 'N') for j in range(a+1) if formula(j) or formula(a-j)},(t,'closed form')
            assert not any(formula(j) and formula(a-j) for j in range(a+1))
        if t>=2 and t&(t-1)==0:
            a=t//2
            assert set(tip)=={(2*a,a),(a,2*a)} and len(new)==4
            for p,ns in neigh.items():
                if active(p) and len(ns)==1 and p not in tip:
                    u=next(iter(ns))
                    for dx,dy in dirs(u,p):
                        q=p[0]+dx,p[1]+dy
                        assert dx and dy and x(p,q) in G
                        h1+=1
            captures+=1
        if t>=11 and (t+5)&(t+4)==0:
            h=(t+5)//2; a=h-3
            E,O=states[a]
            expected={**{j:'E' for j in range(2,h-4,4)},**{j:'N' for j in range(3,h-4,4)}}
            assert O==expected,(t,O,expected)
            nxt=states[a+1][0]
            assert nxt=={j:3 for j in range(3,h-4,4)},(t,nxt)
            lbase+=1
        steps+=len(new)
    print('REPLAY',T,'prefix comparisons',comparisons,'new edges',steps,'dyads',captures,'trapped directions',h1,'last pulses',lbase)
def full_scan(T):
    S={e((0,0),(1,1))}
    nchecked=0
    for t,G,neigh,tip,stuck,new in grow(T):
        assert S==G
        r={}
        for p,q in S:
            r.setdefault(p,set()).add(q);r.setdefault(q,set()).add(p)
        F=set()
        for p,ns in r.items():
            if not active(p) or len(ns)!=1: continue
            u=next(iter(ns)); d=(p[0]-u[0],p[1]-u[1])
            b= ([(1,d[1]),(-1,d[1])] if d[0]==0 else ([(d[0],1),(d[0],-1)] if d[1]==0 else [(d[0],0),(0,d[1])]))
            for dx,dy in b:
                q=(p[0]+dx,p[1]+dy)
                s=e(p,q)
                if s not in S and (not(dx and dy) or x(p,q) not in S):F.add(s)
        added={e(p,q) for p,q in F if p[0]==q[0] or p[1]==q[1] or x(p,q) not in F}
        assert added==new,(t,'fail')
        nchecked+=len(S)
        S|=added
    print('FULL SCAN',T,'old-edge visits',nchecked,'end',len(S))
replay(2048)
full_scan(256)
