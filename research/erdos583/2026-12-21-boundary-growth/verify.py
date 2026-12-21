#!/usr/bin/env python3
"""Independent integer inventory replay. No solver, packages, or network."""
from collections import Counter, deque
from itertools import pairwise
from random import Random
import sys

# (Missing a-to-b path in local labels; non-singleton Qs keyed by root.)
R = {
  1: ((0,2,3,1), {1:(0,1,2),2:(3,0)}),
  2: ((0,3,4,2,1), {1:(0,2),2:(2,3,1,0,4),3:(4,1)}),
  3: ((0,4,5,2,3,1), {1:(0,2),2:(3,0,1,4),3:(2,1,5,0),4:(5,3,4,2)}),
  4: ((0,5,6,2,3,4,1), {1:(0,2),2:(2,1,3,0,4),3:(4,5,1,0,6),4:(3,5,2,4,6,1),5:(6,3)}),
  5: ((0,6,7,2,3,4,5,1), {1:(0,1,2),2:(2,0,3,1,4),3:(3,5,0,4,2,6),4:(4,6,1,7,0),5:(7,3,6,5,2),6:(5,7,4)}),
  -2: ((0,3,2,1), {1:(0,2),2:(3,1,0)}),
  -6: ((0,7,6,2,3,4,5,1), {1:(0,1,2),2:(3,0,4),3:(4,1,3,5,2,0,6),4:(2,4,6,1,7,5,0),5:(5,6,3,7,2),6:(7,4)}),
}

def e(a,b):
    assert a != b
    return (a,b) if a < b else (b,a)

def E(p):
    assert p and len(p)==len(set(p))
    return {e(a,b) for a,b in pairwise(p)}

def Z(r,n):
    return tuple(r+j//2 if not j%2 else r-(j+1)//2 for j in range(n))

def clip(L,r):
    return Z(r,1+min(2*r,2*(L-r)-1))

def inventory(I,lo,hi):
    old,new=set(),set()
    for r,(p,q) in I.items():
        assert p==Z(r,len(p)) and len(p)>=2 and lo<=min(p)<=max(p)<=hi
        assert q[-1]==p[-1] and set(q)<=set(p)
        ep,eq=E(p),E(q)
        assert not old&ep and not new&eq
        old.update(ep);new.update(eq)
    assert new<=old
    return old,new

def audit_atoms():
    for k,(p,Q) in R.items():
        L=len(p)
        I={r:(q,Q.get(r,(q[-1],))) for r in range(1,L) if (q:=clip(L,r))}
        old,new=inventory(I,0,L-1)
        assert len(old)==L*(L-1)//2 and old-new==E(p) and (0,1) in new
        assert p[0]==0 and p[-1]==1 and set(p)==set(range(L))
        if k>0:
            assert p[1:3]==(L-2,L-1) and L==k+3
        else:
            assert p[1:3]==(L-1,L-2) and L==2-k

def seed():
    I={1:((1,0,2),(1,2)),2:((2,1,3,0),(3,0)),3:((3,2),(2,))}
    p=(0,1,3,2)
    return 0,3,I,E(p)|{(0,2)}

def left(lo,hi,I,F):
    assert lo not in I and (lo,lo+1) in F
    I[lo]=((lo,lo-1,lo+1),(lo,lo+1))
    F.remove((lo,lo+1));F.update({(lo-1,lo),(lo-1,lo+1)})

def right(lo,hi,I,F,k):
    p,Q=R[k]
    a=hi-1
    assert I.pop(hi)==((hi,a),(a,))
    F.remove((a,hi))
    L=len(p)
    for r in range(1,L):
        q=clip(L,r)
        v=Q.get(r,(q[-1],))
        assert r+a not in I
        I[r+a]=(tuple(x+a for x in q),tuple(x+a for x in v))
    F.update({(x+a,y+a) for x,y in E(p)})
    return a+L-1

def finish(lo,hi,I,F,which,arcs):
    old,new=inventory(I,lo,hi)
    assert old-new==F and max(y-x for x,y in old)<=7
    A={x:[] for x in range(lo,hi+1)}
    for a,b in F:
        A[a].append(b);A[b].append(a)
    assert all(len(q)==2 for q in A.values())
    # Independently trace each cycle arc, with the first chosen by its inward edge.
    a=lo if which=="left" else hi
    b=hi if which=="left" else lo
    c=a+1 if which=="left" else a-1
    assert c in A[a]
    seen={a};i=1;x,y=a,c
    while y not in seen:
        seen.add(y)
        if y==b:break
        x,y=y,next(v for v in A[y] if v!=x);i+=1
    assert y==b and i==arcs[0]
    j=1;x,y=b,next(v for v in A[b] if v!=x)
    while y not in seen:
        seen.add(y);x,y=y,next(v for v in A[y] if v!=x);j+=1
    assert y==a and j==arcs[1] and len(seen)==hi-lo+1
    return {r-lo:(tuple(x-lo for x in p),tuple(x-lo for x in q)) for r,(p,q) in I.items()}, {(x-lo,y-lo) for x,y in F}

def G(n,d,how):
    lo,hi,I,F=seed()
    if how=="left":
        assert 2*d<=n<=2*d+1 and n>=4
        a,b=2,2
        for _ in range(n-4):
            left(lo,hi,I,F);lo-=1;a,b=b+1,a
    else:
        assert d>=3 and 2*d<=n<=6*d-2
        p=n
        k=0
        if p>6*d-8:
            k=-2 if 2*d<=p-2<=6*d-8 else -6
            p+=k
        assert 2*d<=p<=6*d-8
        a,b,t=2,2,p-2*d
        for _ in range(d-2):
            j=1+min(4,t);t-=j-1
            hi=right(lo,hi,I,F,j);a,b=a+1,b+j
        assert t==0
        if k:
            hi=right(lo,hi,I,F,k);a,b=b-k,a
    assert min(a,b)==d and a+b==n and hi-lo+1==n
    return finish(lo,hi,I,F,how,(a,b))

def assemble(N,gs):
    assert N>=4 and N%2==0
    F=set();I={}
    for start,L,(tab,H) in gs:
        assert 0<=start<=start+L<=N
        for r,(p,q) in tab.items():
            u=r+start
            assert u not in I
            I[u]=(tuple(x+start for x in p),tuple(x+start for x in q))
        H={(x+start,y+start) for x,y in H}
        assert not F&H;F.update(H)
    C=set();pcount=dual=touch=0
    for r in range(N//2):
        z=tuple(x%N for x in Z(r,N))
        l,p=I.get(r,((z[0],),(z[0],)))
        t,q=I.get(r+N//2,((z[-1],),(z[-1],)))
        a,b=len(l)-1,N-len(t)
        assert l==z[:a+1] and t==tuple(reversed(z[b:])) and a<=b
        if len(l)>1 and len(t)>1:
            dual+=1
            if a==b:touch+=1
        s=p[:-1]+z[a:b+1]+tuple(reversed(q[:-1]))
        X=E(s)
        assert not C&X and not F&X
        C.update(X)
        pcount+=bool(X)
    assert len(C)+len(F)==N*(N-1)//2
    assert pcount==N//2
    return len(C),dual,touch

def main():
    audit_atoms()
    small="--quick" in sys.argv
    C=Counter()
    bank={}
    for l in range(4,181 if small else 641):
        h=G(l,l//2,"left")
        C["left local antipodal"]+=1
        if l<=95:bank[l,l//2]=h
    for l in range(6,65 if small else 181):
        for d in range(max(3,(l+7)//6),l//2+1):
            # ceil((l+2)/6)=floor((l+7)/6).
            h=G(l,d,"right")
            C["right local length-distance pairs"]+=1
            if l<=95:bank[l,d]=h
    def acc(label,N,Gs):
        edges,dual,touch=assemble(N,Gs)
        C[label]+=1; C["surviving edges"]+=edges
        C["rows with two nonempty instructed ends"]+=dual
        C["opposite instructions touching at pin"]+=touch
    for (l,d),h in bank.items():
        if l<= (50 if small else 91):
            acc("full single gadgets",l+l%2,[(0,l,h)])
    rng=Random(5838002)
    choices=[a for a in bank if a[0]<=40]
    for _ in range(100 if small else 640):
        i=rng.randrange(8);gs=[]
        for __ in range(rng.randrange(2,10)):
            l,d=rng.choice(choices);gs.append((i,l,bank[l,d]))
            i+=l+rng.randrange(-1,3)
        s,l,_=gs[-1];n=max(i,s+l)+rng.randrange(8)
        acc("full translated/joined chains",n+n%2,gs)
    for k in sorted(C):
        print(k,C[k])

if __name__=="__main__":
    main()
