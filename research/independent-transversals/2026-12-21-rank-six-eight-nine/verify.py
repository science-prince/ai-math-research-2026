#!/usr/bin/env python3
"""Exact edge-arm, weighted tree deletion, and rank-nine replay."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from random import Random

def pair(u,v):
    return (min(u,v),max(u,v))

def path(T,u,v):
    todo=[(u,(),frozenset())]
    while todo:
        x,p,old=todo.pop()
        if x==v: return p
        for e in T:
            if x in e:
                y=e[0] if e[1]==x else e[1]
                if y not in old: todo.append((y,p+(e,),old|{x}))
    return None

def is_connected(n,E):
    seen={0}
    for i in range(n):
        for x,y in E:
            if x in seen or y in seen: seen.update((x,y))
    return len(seen)==n

def trees(n,E,order):
    for T in combinations(E,n-1):
        if not is_connected(n,T): continue
        if all(any(order[f]>order[e] for f in path(T,*e)) for e in E if e not in T):
            yield T

def mask_check():
    inventory=counts=deletions=stars=paths=0
    pairs=tuple(combinations(range(4),2))
    for mask in range(64):
        E=tuple(e for i,e in enumerate(pairs) if (mask>>i)&1)
        mobius=sum((-1)**(j+3) for j in range(len(E)+1) for F in combinations(E,j) if is_connected(4,F))
        for order0 in permutations(E):
            inventory+=1
            order={e:i for i,e in enumerate(order0)}
            F=list(trees(4,E,order))
            assert len(F)==mobius
            share=Q(0)
            for T in F:
                leaves=[u for u in range(4) if sum(u in e for e in T)==1]
                assert len(leaves) in (2,3)
                for u in leaves:
                    e=next(e for e in T if u in e)
                    v=next(v for v in e if v!=u)
                    kept=tuple(f for f in T if u not in f)
                    for x in E:
                        if u in x or x in kept: continue
                        p=path(kept,*x)
                        assert p is not None and any(order[f]>order[x] for f in p)
                    was_center=sum(v in f for f in kept)==2
                    assert (len(leaves)==3)==was_center
                    stars+=was_center; paths+=not was_center
                    deletions+=1; share+=Q(1,3 if was_center else 2)
            assert share==mobius
            counts+=len(F)
    print("Every four-label graph and all actual edge orders:",inventory,
          "canonical trees:",counts,"leaf deletions:",deletions, "star/path",stars,paths)

def tables(n):
    pairs=tuple(combinations(range(n),2)); out={}
    for m in range(1<<len(pairs)):
        E=tuple(e for j,e in enumerate(pairs) if (m>>j)&1)
        order={e:j for j,e in enumerate(E)}
        out[m]=tuple(trees(n,E,order))
    return pairs,out

def cyclic(d,lengths):
    m=2*d;o=0;E=set()
    for l in lengths:
        for j in range(l):
            u=m*(o+j); v=m*(o+(j+1)%l)+d
            E.update(pair(x,y) for x,y in product(range(u,u+d),range(v,v+d)))
        o+=l
    return E

def randgraph(n,d,typ,rng):
    M=2*d; V=n*M
    if typ==1: return {e for e in cyclic(d,[n]) if rng.randrange(6)}
    if typ==2:
        E=cyclic(d,[3,n-3])
        for _ in range(24):
            (x,y),(z,w)=rng.sample(sorted(E),2)
            a,b=pair(x,w),pair(z,y)
            if len({x,y,z,w})==4 and all(u//M!=v//M and (u,v) not in E for u,v in (a,b)):
                E.remove((x,y)); E.remove((z,w)); E.update((a,b))
        return E
    if typ==3: return {((i*M)+a,(i+1)*M+(a+j)%M)
                      for i in range(0,n-1,2) for a in range(M) for j in range(d)}
    if typ==4:
        E=set()
        for j in range(0,n-2,3):
            cols=[j*M+a for a in range(M)]
            A=M//2; q=d//2
            for z in (0,1):
                p=j+z;w=j+(z+1)%3
                for a in range(A):
                    for b in range(q):
                        E.add(pair(p*M+a,w*M+(a+b)%A))
            for a in range(A):
                for b in range(q):
                    E.add(pair((j+2)*M+a,j*M+(a+b)%A))
        return E
    poss=[(u,v) for u,v in combinations(range(V),2) if u//M!=v//M]
    rng.shuffle(poss); used=[0]*V; E=set()
    for x,y in poss:
        if used[x]<d and used[y]<d and rng.randrange(10)<7:
            E.add((x,y)); used[x]+=1; used[y]+=1
    return E

def graph_check(n,d,E,T3,T4):
    M=2*d; count=n*M
    adj=[0]*count; rays=[[0]*n for _ in range(count)]
    ed={}
    for x,y in E:
        i,j=x//M,y//M
        assert i<j
        adj[x]|=1<<y; adj[y]|=1<<x; rays[x][j]+=1; rays[y][i]+=1
        ed[i,j]=ed.get((i,j),0)+1
    deg=[x.bit_count() for x in adj]
    assert max(deg)<=d
    U=Q(n*2*d*d-sum(deg),d*d)
    e={J:Q(v,d*d) for J,v in ed.items()}
    L=sum(x*max(1-x,0) for x in e.values())
    H=sum(x*max(x-1,0) for x in e.values())
    p=sum(e[a]*e[b] for a,b in combinations(e,2) if not set(a)&set(b))
    q=sum(e[a]*e[b]*e[c] for a,b,c in combinations(e,3) if len(set(a+b+c))==6)
    kappa=sum(val*e.get((i,k),0)*e.get((j,k),0) for (i,j),val in e.items() for k in range(j+1,n))
    arms=prod_edge=tri_paid=0
    for u,v in E:
        i,j=u//M,v//M
        a,b=rays[u][j],rays[v][i]
        X,Y=deg[u]-a,deg[v]-b
        A,B=d-a,d-b
        arms+=B*X+A*Y
        prod_edge+=A*B
        cm=((adj[u]&adj[v])&~((((1<<M)-1)<<(i*M))|(((1<<M)-1)<<(j*M)))).bit_count()
        tri_paid+=cm*max(A,B)
        assert B*X+A*Y<=2*A*B
        assert cm*max(A,B)<=A*B
    pairs3,m3=T3; pairs4,m4=T4
    n_triples=w=t=gs=vs=wleaf=arm_literal=cappaid=mass3=0
    severities={}; fold4=Q(0); charged4=Q(0)
    def complement(I):
        return sum(Q(z) for J,z in e.items() if not set(J)&set(I))
    def cut(I):
        return sum(Q(z) for J,z in e.items() if len(set(J)&set(I))==1)
    degmass=[sum(z for J,z in e.items() if i in J) for i in range(n)]
    deficiency=[2-z for z in degmass]
    for I in combinations(range(n),3):
        sels=[range(i*M,(i+1)*M) for i in I]
        triangular=triangle_mass=0
        leave=eight_y=0
        if n==8:
            leave=complement(I)
            eight_y=5-leave
            assert 0<=leave<=5 and eight_y>=cut(I)/2
        for V in product(*sels):
            n_triples+=1
            m=sum(((adj[V[i]]>>V[j])&1)<<k for k,(i,j) in enumerate(pairs3))
            if m.bit_count()<2: continue
            is_triangle=m==7
            t+=is_triangle
            cur=sum(rays[v][j] for v in V for j in I)
            inn=[sum(rays[v][j] for j in I) for v in V]
            ext=[deg[v]-x for v,x in zip(V,inn)]
            if is_triangle: triangular+=1; triangle_mass+=cur
            for center in range(3):
                js=[j for j in range(3) if j!=center]
                if all((adj[V[center]]>>V[j])&1 for j in js):
                    w+=1
                    leafsum=sum(rays[V[j]][I[center]] for j in js)
                    wleaf+=leafsum;arm_literal+=2*d-leafsum
            for T in m3[m]:
                c=next(i for i in range(3) if sum(i in e for e in T)==2)
                gs+=1; vs+=cur
                cap=2*ext[c]+3*sum(ext[i] for i in range(3) if i!=c)
                assert cap<=8*d-2*cur
                cappaid+=cap
                mass3+=1
                if n==8:
                    # Local four-tree price times the exact outgoing corner budgets.
                    sigma=Q(inn[c],3*d)+sum(Q(inn[i],2*d) for i in range(3) if i!=c)
                    charged4+=(22-leave)*Q(cap,6*d**4)
                    fold4+=(Q(301,6)-17*sigma-eight_y*(Q(25,6)+sigma))/d**3
        if n==8: severities[I]=(Q(triangular,d**3),Q(triangle_mass,d**4))
    n4=ms4=0; price4=Q(0)
    for I in combinations(range(n),4):
        sels=[range(i*M,(i+1)*M) for i in I]
        subtotal=0
        for V in product(*sels):
            n4+=1
            m=sum(((adj[V[i]]>>V[j])&1)<<k for k,(i,j) in enumerate(pairs4))
            subtotal+=len(m4[m])
        ms4+=subtotal
        if n==8: price4+=(20-complement(I))*Q(subtotal,d**4)
    assert arms==arm_literal and wleaf<=vs and gs==w-t
    assert 6*ms4<=cappaid<=8*d*gs-2*vs
    W,T,g,V,G4=Q(w,d**3),Q(t,d**3),Q(gs,d**3),Q(vs,d**4),Q(ms4,d**4)
    pe,ar,tr=Q(prod_edge,d**4),Q(arms,2*d**4),Q(tri_paid,d**4)
    dispersion=Q(sum(sum(a*(d-a) for a in r) for r in rays),d**3)
    assert L+pe<=dispersion<=U+2*W
    assert ar==W-Q(wleaf,2*d**4) and ar<=pe
    tri_mass=0
    for i,j,k in combinations(range(n),3):
        for x,y,z in product(*(range(p*M,(p+1)*M) for p in (i,j,k))):
            if (adj[x]>>y&1) and (adj[y]>>z&1) and (adj[x]>>z&1):
                tri_mass+=sum(rays[v][p] for v in (x,y,z) for p in (i,j,k))
    assert 3*T-Q(tri_mass,2*d**4)<=tr<=pe
    assert L<=U+g+T+V/2 and L<=U+2*g-T+V/4
    assert L<=U+Q(3,2)*g+Q(3,8)*V
    assert G4<=Q(4,3)*g-V/3
    ranks=[0]*7; full=(1<<M)-1
    def dfs(start,bad,k):
        ranks[k]+=1
        if k==6: return
        for j in range(start,n):
            B=full&~(bad>>(j*M))
            while B:
                bit=B&-B; B^=bit
                dfs(j+1,bad|adj[j*M+bit.bit_length()-1],k+1)
    dfs(0,0,0)
    b5=Q(2*n,2*n-5)*comb(2*n-5,5)
    b6=Q(2*n,2*n-6)*comb(2*n-6,6)
    diff=Q(ranks[6],d**6)-(b6/b5)*Q(ranks[5],d**5)

    if n==9:
        coef=(Q(347,12),Q(499,108),Q(2219,432),Q(245,18))
        assert diff>=sum(c*x for c,x in zip(coef,(U,g,V,H)))>=0
        assert (-Q(509,4))*U+Q(245,18)*H-Q(269,18)*L<=Q(290,9)*(p-27)-(q-30)
    if n==8:
        # Replay all positive-slack terms of the exact moment comparison.
        D2=sum(x*x for x in deficiency)
        assert sum(deficiency)==U and sum(x*x for x in deficiency)<=min(U*U,2*U)
        assert Q(14)*U-Q(19,3)*D2+Q(17,6)*U*U>=7*U
        assert -Q(212,3)*U+8*H-Q(28,3)*L+kappa+7*U<=20*(p-20)-(q-16)
        r5=Q(0)
        for I in combinations(range(n),3):
            sub=0
            for vals in product(*(range(i*M,(i+1)*M) for i in I)):
                mask=sum(((adj[vals[i]]>>vals[j])&1)<<k for k,(i,j) in enumerate(pairs3))
                sub+=len(m3[mask])
            r5+=complement(I)*Q(sub,d**3)
        assert price4<=charged4 and charged4+Q(11,2)*r5<=fold4
        remain=Q(0); charges=Q(0); credits=Q(0)
        for I,(tI,MI) in severities.items():
            z=cut(I); delta=sum(deficiency[i] for i in I); beta=2-z
            tri=Q(25,6)*beta*tI-Q(19,2)*MI
            kt=Q(1)
            for i,j in combinations(I,2):
                kt*=e.get((i,j),Q(0))
            credits+=kt
            if z<2:
                D=z+delta
                assert tri<=beta**3*D/600
                if delta<beta/2:
                    assert beta**3*D/600<kt
                    charges+=kt
                else:
                    assert beta**3*D/600<=Q(2,25)*delta
                    charges+=Q(2,25)*delta
            else: assert tri<=0
            remain-=tri
        assert credits==kappa and -remain<=charges<=kappa+Q(42,25)*U
        assert diff>=7*U+8*H+kappa+(g-2*T)/2+remain
        assert diff>=Q(133,25)*U+8*H+(g-2*T)/2>=0
    assert (diff==0)==(U==0 and g==0 and H==0 and kappa==0)
    if U==0 and g==0 and H==0: assert diff==kappa
    return n_triples,n4,ranks[5],ranks[6],mass3,ms4,(diff==0)


def scalar_eight():
    d=60; k=0
    for t,x in product(range(2*d+1),range(d+1)):
        rho=Q(t,d); x=Q(x,d)
        A=Q(25,18)*rho; C=Q(19,2)
        assert x*x*max(0,A-C*x)/4<=rho**3*(1-x)/600
        k+=1
    m=0
    for t,u in product(range(1,2*d+1),range(6*d+1)):
        rho=Q(t,d); delta=Q(u,d); D=2-rho+delta
        if D>6: continue
        if delta<rho/2:
            assert rho**3*D/600<(rho-delta)**2/4
        else:
            assert rho**3*D/600<=Q(2,25)*delta
        m+=1
    print("Exact sparse-triangle scalar/part-deficit trials:",k,m)


def sparse_triangle_witness(d, bulk):
    # A type denotes a set of independent interchangeable twins.
    sizes=[(d-1,d,1)]*3+[(d,d)]*5
    classes=[(i,j) for i in range(8) for j in range(len(sizes[i]))]
    wt=dict((x,sizes[x[0]][x[1]]) for x in classes)
    bad=set(pair((i,2),(j,2)) for i,j in combinations(range(3),2))
    if bulk:
        for start,ell in ((0,3),(3,5)):
            for j in range(ell):
                bad.add(pair((start+j,0),(start+(j+1)%ell,1)))
    deg={v:sum(wt[u] for u in classes if u!=v and pair(u,v) in bad) for v in classes}
    assert max(deg.values())<=d
    rr=[0]*7
    def choose(i,hist,w):
        rr[len(hist)]+=w
        if len(hist)==6:return
        for j in range(i,8):
            for k,x in enumerate(sizes[j]):
                v=(j,k)
                if not any(pair(u,v) in bad for u in hist):
                    choose(j+1,hist+(v,),w*x)
    choose(0,(),1)
    t=Q(1,d**3); M=Q(6,d**4)
    D=Q(sum(wt[v]*(d-deg[v]) for v in classes if v[0]<3),d*d)
    assert not any(u[0]<3<=v[0] for u,v in bad)
    demand=Q(25,3)*t-Q(19,2)*M
    assert 0<demand<=Q(8,600)*D
    if bulk: assert D<1
    else: assert D>=1
    score=Q(rr[6],d**6)-Q(1,2)*Q(rr[5],d**5)
    # For n=8 B6/(d B5) = 3*5/(6*5) = 1/2.
    assert score>0
    return d,bulk,D,demand,score

if __name__=='__main__':
    mask_check()
    scalar_eight()
    print("Exact sparse-triangle witnesses (d, with bulk, deficit, demand, S):",
          [sparse_triangle_witness(d,bulk) for d in (10,40) for bulk in (False,True)])
    p3,p4=tables(3),tables(4)
    rng=Random(921006)
    graphs=[(d,cyclic(d,l)) for d in (1,2,3) for l in ([9],[4,5],[3,6],[3,3,3])]
    graphs.extend((d,randgraph(9,d,typ,rng)) for d in (1,2,3) for typ in range(5))
    graphs.extend((2,randgraph(9,2,i%3,rng)) for i in range(18))
    graphs += [(1,set()),(2,set())]
    rows=[graph_check(9,d,G,p3,p4) for d,G in graphs]
    print("Literal n=9 graphs:",len(rows),"triples/quadruples/A5/A6/trees3/trees4/equalities:",
          *(sum(z) for z in zip(*rows)))
    graphs8=[(d,cyclic(d,l)) for d in (1,2,3) for l in ([8],[4,4],[3,5])]
    graphs8.extend((d,randgraph(8,d,typ,rng)) for d in (1,2,3) for typ in range(5))
    graphs8.extend((2,randgraph(8,2,i%3,rng)) for i in range(18))
    graphs8 += [(1,set()),(2,set())]
    rows=[graph_check(8,d,G,p3,p4) for d,G in graphs8]
    print("Literal n=8 graphs:",len(rows),"triples/quadruples/A5/A6/trees3/trees4/equalities:",
          *(sum(z) for z in zip(*rows)))
