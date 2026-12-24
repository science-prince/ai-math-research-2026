#!/usr/bin/env python3
from fractions import Fraction
from itertools import accumulate, combinations, product
from math import gcd
from heapq import heappush, heappop
import random

def graph(n, mask):
    a=[set() for _ in range(n)]
    for i,(u,v) in enumerate(combinations(range(n),2)):
        if mask>>i&1:
            a[u].add(v);a[v].add(u)
    return a

def options(a,w,B=0):
    # A star need not be induced. The list at j is an attaining witness.
    out={}
    for u,ns in enumerate(a):
        vs=sorted(ns,key=lambda x:(-w[x],x))
        z=w[u]
        for t,v in enumerate(vs,2):
            z+=w[v]
            if t not in out or z>out[t][0]:
                out[t]=(z,(u,*vs[:t-1]))
    single=tuple(sorted((v for v in range(len(w)) if not B>>v&1),key=lambda v:(-w[v],v)))
    return out, single, list(accumulate((w[v] for v in single),initial=0))

def finite(a,w,K,B=0):
    sizes,single,pref=options(a,w,B)
    atom=[0]+[None]*K
    ans=[0]*(K+1)
    for k in range(K+1):
        if k:
            zs=[atom[k-j]+z for j,(z,_) in sizes.items() if j<=k and atom[k-j] is not None]
            atom[k]=max(zs,default=None)
        zs=[atom[k-t]+pref[t] for t in range(min(k,len(single))+1) if atom[k-t] is not None]
        ans[k]=max(zs,default=None)
    return ans

def residue(a,w,B=0):
    opts,single,pref=options(a,w,B)
    if not opts:
        return None
    s=max(opts,key=lambda j:(Fraction(opts[j][0],j),-j))
    h=opts[s][0]
    cost={j:j*h-s*z for j,(z,_) in opts.items()}
    assert min(cost.values())==0
    g=0
    for j,z in cost.items():
        if not z:
            g=gcd(g,j)
    # Dijkstra tie-breaks first by actual number of emitted symbols, not by arc count.
    d=[None]*s
    d[0]=(0,0)
    todo=[(0,0,0)]
    while todo:
        l,m,r=heappop(todo)
        if d[r]!=(l,m):
            continue
        for j,x in cost.items():
            q=(r+j)%s
            nxt=(l+x,m+j)
            if d[q] is None or nxt<d[q]:
                d[q]=nxt
                heappush(todo,(*nxt,q))
    assert all(z is None or (z[1]%s==r and z[1]<=(s-1)*max(opts)) for r,z in enumerate(d))
    assert all(d[r] is None if d[(r+g)%s] is None else d[r] is not None and d[r][0]==d[(r+g)%s][0] for r in range(s))
    offsets=tuple(max(s*p-t*h-d[(r-t)%s][0] for t,p in enumerate(pref) if d[(r-t)%s] is not None) for r in range(s))
    assert all(offsets[r]==offsets[(r+g)%s] for r in range(s))
    cutoff=len(single)+(s-1)*max(opts)
    return s,h,g,offsets[:g],cutoff

def large(a,w,k,B=0):
    R=residue(a,w,B)
    if R is None:
        avail=sorted((x for v,x in enumerate(w) if not B>>v&1),reverse=True)
        return sum(avail[:k]) if k<=len(avail) else None
    s,h,g,ds,T=R
    if k<T:
        return finite(a,w,k,B)[-1]
    return Fraction(k*h+ds[k%g],s)

def literal_legal(a,word,B=0):
    for i,v in enumerate(word):
        for old in reversed(word[:i]):
            if old==v:
                return False
            if old in a[v]:
                break
        else:
            if B>>v&1:
                return False
    return True

def literal_scores(a,w,K,B=0):
    words=[()]
    ans=[0]
    for k in range(1,K+1):
        words=[p+(v,) for p in words for v in range(len(w)) if literal_legal(a,p+(v,),B)]
        ans.append(max((sum(w[v] for v in p) for p in words),default=None))
    return ans

def blocked_scores(a,w,K,frozen=0):
    B={frozen:0}
    masks=[sum(1<<v for v in ns) for ns in a]
    ans=[0]
    for _ in range(K):
        nb={}
        for f,z in B.items():
            for v,x in enumerate(w):
                if not f>>v&1:
                    q=(f&~masks[v])|(1<<v)
                    y=z+x
                    if q not in nb or nb[q]<y:
                        nb[q]=y
        B=nb
        ans.append(max(B.values(),default=None))
    return ans

def blocked_power(a,w,k,B=0):
    n=len(a)
    masks=[sum(1<<v for v in ns) for ns in a]
    vm=[b for b in range(1<<n) if all(not (b>>v&1) or not(b&masks[v]) for v in range(n))]
    ix={b:i for i,b in enumerate(vm)}
    M=[{} for _ in vm]
    for i,b in enumerate(vm):
        for v,x in enumerate(w):
            if not b>>v&1:
                j=ix[(b&~masks[v])|(1<<v)]
                if j not in M[i] or M[i][j]<x:
                    M[i][j]=x
    P={ix[B]:0}
    def compose(x,ys):
        z={}
        for j,p in x.items():
            for t,q in ys[j].items():
                z[t]=max(z.get(t,p+q),p+q)
        return z
    while k:
        if k&1:
            P=compose(P,M)
        k//=2
        if k:
            M=[compose(x,M) for x in M]
    return max(P.values(),default=None)

def feasible(a,c,B=0):
    return all(c[v]<=1-(B>>v&1)+sum(c[u] for u in ns) for v,ns in enumerate(a))

def star_split(a,c,B=0):
    """Independent check of the token splitting and one-pass deletion proof."""
    assert feasible(a,c,B)
    counts=[0]*len(a)
    E=[]
    deg={(v,t):0 for v in range(len(a)) for t in range(c[v])}
    for u,ns in enumerate(a):
        for v in sorted(ns):
            if u<v:
                k=min(c[u],c[v])
                for h in range(k):
                    x,y=(u,(counts[u]+h)%c[u]),(v,(counts[v]+h)%c[v])
                    E.append((x,y));deg[x]+=1;deg[y]+=1
                counts[u]+=k;counts[v]+=k
    S=[v for (v,_),x in deg.items() if not x]
    assert len(S)==len(set(S)) and all(not B>>v&1 for v in S)
    keep=[]
    for x,y in E:
        if deg[x]>1 and deg[y]>1:
            deg[x]-=1;deg[y]-=1
        else:
            keep.append((x,y))
    T={}
    for x,y in keep:
        if deg[x]<deg[y] or (deg[x]==deg[y] and x>y):
            x,y=y,x
        assert deg[y]==1
        T.setdefault(x,[]).append(y)
    atoms=[]
    for (v,_),ys in T.items():
        L=[u for u,_ in ys]
        assert L and len(L)==len(set(L)) and all(u in a[v] for u in L)
        atoms.append((v,*L))
    assert tuple(S.count(v)+sum(B.count(v) for B in atoms) for v in range(len(a)))==tuple(c)
    return S, atoms

def emit(a,S,atoms,B=0):
    word=list(S)
    assert literal_legal(a,word,B)
    def ready(v):
        for old in reversed(word):
            if old==v:
                return False
            if old in a[v]:
                return True
        return not B>>v&1
    for u,*L in atoms:
        if ready(u):
            word.extend((u,*L))
        else:
            # An unavailable center cannot have an unavailable neighbour.
            assert ready(L[0])
            word.extend((L[0],u,*L[1:]))
    return tuple(word)


def checks():
    rng=random.Random(138287)
    direct=profiles=graphs=scores=power=prefix_states=prefix_cells=prefix_profiles=0
    for n in range(6):
        for mask in range(1<<(n*(n-1)//2)):
            a=graph(n,mask)
            graphs+=1
            w=[rng.randrange(-12,13) for _ in a]
            K=45+2*n*n
            base=blocked_scores(a,w,K)
            assert finite(a,w,K)==base
            R=residue(a,w)
            if R:
                s,h,g,ds,T=R
                assert T<=K
                assert all(Fraction(k*h+ds[k%g],s)==base[k] for k in range(T,K+1))
            else:
                assert all(large(a,w,k)==base[k] for k in (0,min(n,K),K))
            scores+=K+1
            if n<=4:
                assert literal_scores(a,w,7)==base[:8]
                direct+=8
                for c in product(range(4),repeat=n):
                    if feasible(a,c):
                        S,atoms=star_split(a,c)
                        for B in (atoms,list(reversed(atoms))):
                            p=emit(a,S,B)
                            assert literal_legal(a,p)
                            assert tuple(p.count(v) for v in range(n))==c
                        profiles+=1
            if (n<=4 and mask%3==0) or (n==5 and mask%47==0):
                for k in (10**8+mask,10**18+mask):
                    assert large(a,w,k)==blocked_power(a,w,k)
                    power+=1
            if n<=4:
                for B in range(1,1<<n):
                    if any(B>>v&1 and any(B>>u&1 for u in ns) for v,ns in enumerate(a)):
                        continue
                    f=blocked_scores(a,w,K,B)
                    assert finite(a,w,K,B)==f
                    Rb=residue(a,w,B)
                    if Rb:
                        s,h,g,ds,T=Rb
                        assert all(Fraction(k*h+ds[k%g],s)==f[k] for k in range(T,K+1))
                    assert literal_scores(a,w,5,B)==f[:6]
                    prefix_states+=1
                    prefix_cells+=K+1
                    for c in product(range(3),repeat=n):
                        if feasible(a,c,B):
                            S,atoms=star_split(a,c,B)
                            p=emit(a,S,atoms,B)
                            assert literal_legal(a,p,B)
                            assert tuple(p.count(v) for v in range(n))==c
                            prefix_profiles+=1
    for n,edges,w in [
        (4,[(0,1),(0,2),(0,3)],[0,3,5,7]),
        (3,[(0,1),(0,2)],[0,1,2]),
        (6,[(0,1),(0,2),(0,3),(4,5)],[0,2,2,2,0,3]),
        (4,[(0,1),(0,2),(1,3)],[Fraction(1,3),Fraction(-4,5),Fraction(2,7),Fraction(5,4)]),
        (2,[(0,1)],[-7,-9]),
        (5,[(0,1)],[-3,-4,88,-13,1]),
        (4,[],[100,1,-2,45])]:
        E=set(edges);a=graph(n,sum(1<<i for i,e in enumerate(combinations(range(n),2)) if e in E))
        R=residue(a,w)
        k=10**18+13
        assert large(a,w,k)==blocked_power(a,w,k)
        power+=1
        print("fixture",str(w),"residue",R,"k=10",large(a,w,10),"huge",large(a,w,k))
    # One stress witness has fractional potential and different optimal star sizes.
    print("all labelled graphs",graphs,"exact score cells",scores,
          "literal length cells",direct,"rainbow-tested profiles",profiles,"huge-k powers",power)
    print("independent nonempty initial blocked states",prefix_states,
          "prefix-score cells",prefix_cells,"prefix tested profiles",prefix_profiles)
if __name__=="__main__":
    checks()
