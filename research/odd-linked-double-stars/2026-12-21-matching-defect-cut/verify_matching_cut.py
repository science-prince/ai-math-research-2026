#!/usr/bin/env python3
"""Exact finite checks for matching-defect cuts of odd-linked double stars."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

def edge(x,y):
    assert x!=y
    return (min(x,y),max(x,y))

def edges(P): return {edge(x,y) for x,y in zip(P,P[1:])}
def graph(n,E):
    D=[set() for _ in range(n)]
    for a,b in E:D[a].add(b);D[b].add(a)
    return D
def path(D,k,S=None):
    S=set(range(len(D))) if S is None else S
    def rec(Q):
        if len(Q)==k:return tuple(Q)
        for y in sorted((D[Q[-1]]&S)-set(Q)):
            z=rec(Q+[y])
            if z:return z
        return None
    for x in sorted(S):
        z=rec([x])
        if z:return z
    return None
def comps(D):
    unseen=set(range(len(D)))
    while unseen:
        A={min(unseen)};Q=list(A)
        for u in Q:
            for v in D[u]-A:
                A.add(v);Q.append(v)
        unseen-=A
        yield A
def profile(D):
    """Construct w disjoint wedges, and independently ≤w deletions to degree 2."""
    wedges=[]; cut=set(); count=Counter()
    for S in comps(D):
        if max((len(D[v]) for v in S),default=0)<=1:
            count["matching_component"]+=1
            continue
        if len(S)<=4:
            count["small_rich_component"]+=1
            wedges.append(path(D,3,S));cut.add(min(S))
            continue
        tri=next((z for z in combinations(sorted(S),3)
                  if all(v in D[u] for u,v in combinations(z,2))),None)
        if tri:
            count["triangle_with_leaves"]+=1
            c=max(tri,key=lambda v:len(D[v]))
            assert all(D[z]=={c} for z in S-set(tri))
            assert len(D[c])==len(S)-1
            wedges.append(tri);cut.add(c)
            continue
        ctr=[u for u in sorted(S) if len(D[u])>1]
        assert len(ctr) in (1,2)
        assert all(len(D[v])==1 and D[v]<=set(ctr) for v in S-set(ctr))
        if len(ctr)==1:
            count["star"]+=1
            c=ctr[0]; x,y=sorted(D[c])[:2]
            wedges.append((x,c,y));cut.add(c)
        else:
            c,b=sorted(ctr,key=lambda u:len(D[u]),reverse=True)
            assert b in D[c]
            K=sorted(D[c]-{b});L=sorted(D[b]-{c})
            if len(L)>=2:
                count["two_rich_centres"]+=1
                wedges += [(K[0],c,K[1]),(L[0],b,L[1])]
                cut|={c,b}
            else:
                count["one_rich_centre"]+=1
                assert len(K)>=2 and len(L)==1
                wedges.append((K[0],c,K[1]));cut.add(c)
    assert all(len(Q)==len(set(Q))==3 and Q[1] in D[Q[0]] and Q[2] in D[Q[1]] for Q in wedges)
    assert len({v for P in wedges for v in P})==3*len(wedges)
    assert len(cut)<=len(wedges) and all(len(row-cut)<=2 for v,row in enumerate(D) if v not in cut)
    return wedges,cut,count

def match(slots,verts,ok):
    inverse={}
    def augment(s,seen):
        for v in verts:
            if v in seen or not ok(s,v):continue
            seen.add(v)
            if v not in inverse or augment(inverse[v],seen):
                inverse[v]=s;return True
        return False
    for s in slots:
        if not augment(s,set()):
            raise AssertionError(("Hall failed",s,verts,slots))
    return {s:v for v,s in inverse.items()}

def marks(n,m,p):
    # A-side path labels are 0..p. B-side bridge labels are 0..p−1,
    # their label j has required A labels j,j+1. Then n+m B-side leaves.
    return [(j,j+1) for j in range(p)]+[(0,)]*n+[(p,)]*m

def result(n,m,p,a,F,E):
    q=n+m+p;t=q+p+1;N=max(2*q-1,q+2*p+1)
    b=N-a
    assert b>=a
    A=list(range(a)); B=list(range(a,N))
    R=marks(n,m,p);blueB=graph(b,E)
    assert len(F)==len({x for x,y in F})==len({y for x,y in F})
    assert all(0<=x<a<=y<N for x,y in F)
    blue=lambda x,y:(edge(x,y) in Eglobal) if x>=a and y>=a else (edge(x,y) not in F)
    Eglobal={edge(a+u,a+v) for u,v in E}
    Lmap={};Rmap={}
    if a>=p+1:
        label="wide"
        Lmap=dict(enumerate(A[:p+1]))
        Rmap=match(range(q),B,lambda j,y:all(blue(y,Lmap[i]) for i in R[j]))
        blu=True
    else:
        h=p+1-a
        assert 1<=h<=p//2
        P=path(blueB,5) if h==2 else None
        W=[];D=set()
        if P:
            label="P5-splice"
            for j,v in enumerate(P):
                (Lmap if j%2 else Rmap)[(j+1)//2]=a+v
        elif h==1:
            Z=path(blueB,3)
            if Z:W=[Z]
        else:
            assert not path(blueB,5)
            W,D,_=profile(blueB)
        if P or len(W)>=h:
            if not P:
                label="separated-wedges"
                for k,(x,y,z) in enumerate(W[:h]):
                    Rmap[2*k]=a+x;Lmap[2*k+1]=a+y;Rmap[2*k+1]=a+z
            Lopts=range(p+1)
            assert len(Lmap)==h and len(Rmap)==(h+1 if P else 2*h)
            fixedL=set(Lmap);fixedR=set(Rmap)
            ext=match([i for i in Lopts if i not in fixedL],A,
                      lambda i,x:all(blue(x,Rmap[j]) for j in fixedR if i in R[j]))
            Lmap.update(ext)
            tail=[y for y in B if y not in set(Lmap.values())|set(Rmap.values())]
            assert len(tail)>=q-len(Rmap)+p
            ext=match([j for j in range(q) if j not in fixedR],tail,
                      lambda j,y:all(blue(y,Lmap[i]) for i in R[j]))
            Rmap.update(ext);blu=True
        else:
            label="red-complement"
            B1=[y for y in B if y-a not in D][:t]
            assert len(B1)==t
            cap=max((len(blueB[y-a]&{z-a for z in B1}) for y in B1),default=0)
            assert cap<=(1 if h==1 else 2)
            Lmap=dict(enumerate(B1[:p+1]))
            Rmap=match(range(q),B1[p+1:],lambda j,y:all(not blue(y,Lmap[i]) for i in R[j]))
            blu=False
    assert set(Lmap)==set(range(p+1)) and set(Rmap)==set(range(q))
    assert len(set(Lmap.values())|set(Rmap.values()))==t
    manifest=[edge(Lmap[i],Rmap[j]) for j,members in enumerate(R) for i in members]
    assert len(set(manifest))==t-1
    assert all(blue(u,v)==blu for u,v in manifest)
    return label,len(manifest)

def all_matchings(a,b):
    for k in range(a+1):
        for Q in combinations(range(a),k):
            for S in permutations(range(a,a+b),k):
                yield set(zip(Q,S))

def random_matching(a,b,r):
    k=r.randrange(a+1)
    return set(zip(r.sample(range(a),k),r.sample(range(a,a+b),k)))

if __name__=="__main__":
    cnt=Counter(); total=0;fr=0
    for order in range(1,7):
        E=list(combinations(range(order),2))
        for mask0 in range(1<<len(E)):
            D=graph(order,[e for j,e in enumerate(E) if mask0>>j&1])
            if not path(D,5):
                W,S,K=profile(D);cnt.update(K);fr+=1
            total+=1
    print("blue graphs through 6 vertices",total,"P5-free",fr,dict(sorted(cnt.items())))
    r=Random(560282)
    stats=Counter();trees=0;em=0;exhaustive=0
    def run(n,m,p,a,F,E):
        global trees,em
        s,z=result(n,m,p,a,F,E);stats[s]+=1;trees+=1;em+=z
    for n,m,p,a,datas in (
       (2,2,2,2,[edges([0,1,2]),{(0,1),(2,3)}]),
       (2,2,4,3,[edges([0,1,2,3,4]),edges([0,1,2])|edges([3,4,5]),{(0,1),(1,2),(2,3),(0,3)}])):
        q=n+m+p;N=max(2*q-1,q+2*p+1)
        for F in all_matchings(a,N-a):
            for E in datas: run(n,m,p,a,F,E);exhaustive+=1
    for p in range(2,18):
       for n,m in ((2,2),(2,9),(7,5),(18,2)):
          q=p+n+m;N=max(2*q-1,q+2*p+1)
          for a in (p+1,N//2):
              b=N-a
              for _ in range(12):
                run(n,m,p,a,random_matching(a,b,r),
                    {e for e in combinations(range(b),2) if r.randrange(4)==0})
          for h in range(1,p//2+1):
            a=p+1-h;b=N-a
            for mode in (0,1,2):
              for _ in range(5):
               P=r.sample(range(b),b)
               if mode==0: E=edges(P[:5]) if h==2 else edges(P[:3])
               if mode==1: E=set().union(*(edges(P[3*j:3*j+3]) for j in range(h)))
               if mode==2:
                E=set().union(*({edge(P[4*j+u],P[4*j+v]) for u,v in combinations(range(4),2)}
                                for j in range(h-1)))
               if mode==0 and h==2:E|={e for e in combinations(range(b),2) if r.randrange(3)==0}
               run(n,m,p,a,random_matching(a,b,r),E)
    print("explicit cuts",trees,"exhaustive defect choices",exhaustive,dict(sorted(stats.items())))
    print("literal verified tree edges",em)
