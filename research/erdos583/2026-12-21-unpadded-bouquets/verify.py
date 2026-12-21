#!/usr/bin/env python3
"""Exact local and whole modular inventory replay of unpadded odd-petal bouquets."""
from collections import Counter, defaultdict
from itertools import pairwise
from random import Random

def edge(a,b):
    assert a!=b
    return (a,b) if a<b else (b,a)

def edges(p):
    return [edge(a,b) for a,b in pairwise(p)]

def zz(r,n,N=None):
    a=[r+(i//2 if i%2==0 else -(i+1)//2) for i in range(n)]
    return a if N is None else [v%N for v in a]

def full(r,M,L=0):
    assert L<=r<=M
    return zz(r,1+min(2*(r-L),2*(M+1-r)-1))

def clipped_seed(b):
    # Exact six-leaf positive patch with donor 4; index into old P4 after the first edge.
    qs=[(1,), (1,2,3), (2,4,1,5), (3,6,1), (4,6,5,3), (5,)]
    ans={}
    for r, Q in enumerate(qs,1):
        r2=r+b
        p=full(r2,b+6,b+1)
        if r==4:
            assert p[:2]==[b+4,b+3]
            p=p[1:]
        q=[v+b for v in Q]
        if len(p)>1: ans[r2]=(p,q)
    return ans

def make(oddpetals=(), ends=None, pairs=(), anchor=0):
    assert (not oddpetals)==(ends is None)
    assert all(ell>=3 and ell%2==1 for ell in oddpetals)
    assert anchor==0 or (anchor>0 and anchor%2==1)
    requested_arms=([anchor] if anchor else [])+list(ends or ())+[x for pair in pairs for x in pair]
    active=set(); trim={}; patch={}; F=set()
    a=0
    ar=[]
    def path(vv):
        es=edges(vv)
        assert len(es)==len(set(es)) and not F.intersection(es)
        F.update(es)
    def local_trim(r,j=1):
        assert r not in trim and r not in patch
        trim[r]=j
    def corridor(x,y):
        x,y=sorted((x,y))
        for r in range(x+1,y+1):local_trim(r)
    def tilt(x):
        assert x%2==0
        assert x not in active
        active.add(x)
    def build_left(x,a,L):
        assert x==a+L and x%2==1
        corridor(a+1,x)
        path([0]+list(range(x,a,-1)))
        ar.append(L)
    def build_right(y,R):
        assert y%2==0
        end=y+R-1
        corridor(y,end)
        path([0]+list(range(y,end+1)))
        ar.append(R)
        return end
    if anchor:
        r=(anchor+1)//2
        p=zz(r,anchor+1)
        assert p[-1]==0 and set(p)==set(range(anchor+1))
        path(p)
        local_trim(r,anchor)
        ar.append(anchor)
        a=anchor
    if oddpetals:
        L,R=ends
        assert min(L,R)>0 and (a+L)%2==1 and (a+R)%2==1
        x=a+L
        build_left(x,a,L)
        q=x+1
        tilt(q)
        for ell in oddpetals:
            last=q+ell-2
            corridor(q,last)
            path([0]+list(range(q,last+1))+[0])
            q=last+1
            tilt(q)
        a=build_right(q,R)
    for L,R in pairs:
        assert min(L,R)>0 and L%2==R%2
        if (a+L)%2==1:
            x=a+L; y=x+1
            tilt(y)
            build_left(x,a,L)
            a=build_right(y,R)
        else:
            assert a%2==0 and L%2==0 and max(L,R)>=4
            if R==2:L,R=R,L
            b=a+L-2
            assert b%2==0
            tilt(b+4)
            for r, zq in clipped_seed(b).items():
                assert r not in patch and r not in trim
                patch[r]=zq
            corridor(a+1,b+1)
            path([0,b+3,b+1]+list(range(b,a,-1)))
            end=b+R+2
            corridor(b+6,end)
            path([0,b+4,b+5,b+2]+list(range(b+6,end+1)))
            ar.extend([L,R])
            a=end
    n=a+1
    assert n==1+sum(ell-1 for ell in oddpetals)+sum(requested_arms)
    assert all(r not in active for r in trim)
    I={}
    old,new=set(),set()
    for r in range(n):
        p=full(r,n-1)
        cut=int(r in active)
        if cut:assert p[:2]==[r,r-1]
        q=p[cut:]
        if 2*r in active:
            assert p[-3:]==[2*r-1,0,2*r] and len(q)>=3 and q[-3:]==p[-3:]
            q=q[:-2]+q[-1:]
        if r in trim:
            t=trim[r]; assert t>=1 and len(q)>t
            assert q[:t+1]==p[:t+1]
            if t==1:
                assert r>=2 or (anchor==1 and r==1)
            q=q[t:]
        if r in patch:
            J,K=patch[r]
            assert q[:len(J)]==J and J[-1]==K[-1]
            q=K[:-1]+q[len(J)-1:]
        assert len(p)==len(set(p)) and len(q)==len(set(q)) and set(q)<=set(p)
        assert p[-1]==q[-1]
        op,oq=edges(p),edges(q)
        assert not old.intersection(op) and not new.intersection(oq)
        old.update(op); new.update(oq)
        if len(p)>1:I[r]=(p,q)
    assert len(old)==n*(n-1)//2 and new<=old
    assert old-new==F
    # Recover the abstract complement from degrees/components, not construction order.
    adj=defaultdict(set)
    for x,y in F:adj[x].add(y); adj[y].add(x)
    assert set(adj)==set(range(n))
    assert len(adj[0])==len(requested_arms)+2*len(oddpetals)
    assert sum(len(adj[v])==1 for v in range(1,n))==len(requested_arms)
    unused=set(range(1,n)); cycles=[];arms=[]
    while unused:
        c=set(); todo=[min(unused)]
        while todo:
            v=todo.pop()
            if v in c:continue
            c.add(v);todo.extend(adj[v]-{0})
        unused-=c
        ds=sorted(len(adj[v]-{0}) for v in c)
        nbr=[v for v in c if 0 in adj[v]]
        assert all(len(adj[v]-{0})<=1 for v in nbr)
        assert ds==([0] if len(c)==1 else [1,1]+[2]*(len(c)-2))
        if len(nbr)==2: cycles.append(len(c)+1)
        else: assert len(nbr)==1; arms.append(len(c))
    assert sorted(cycles)==sorted(oddpetals) and sorted(arms)==sorted(requested_arms)==sorted(ar)
    odd={i for i in adj if len(adj[i])%2}
    assert len(odd)==len(requested_arms)+bool(anchor)
    if not anchor or anchor>=3:
        assert all(edge(u,v) not in F for u in odd for v in odd if u<v)
    return n,I,F,odd

def global_check(bs,bridges=()):
    # Layout local intervals consecutively, with optional one-vertex overlap;
    # joins[k] means next block is translated to the current right end.
    A,missing,used=set(),set(),{}
    start=0
    for k,(L,I,F,_) in enumerate(bs):
        for r,(p,q) in I.items():
            u=start+r; p=[start+x for x in p]; q=[start+x for x in q]
            es=edges(p)
            assert u not in used and not A.intersection(es)
            used[u]=(p,q); A.update(es)
        ff={edge(x+start,y+start) for x,y in F}
        assert missing.isdisjoint(ff);missing|=ff
        start+=L-(k in bridges)
    n=start + start%2
    actual=set();dual=pin=0
    for r in range(n//2):
        p=zz(r,n,n)
        assert zz(r+n//2,n,n)==p[::-1]
        P,X=used.get(r,([p[0]],[p[0]]));Q,Y=used.get(r+n//2,([p[-1]],[p[-1]]))
        l,h=len(P),len(Q)
        assert P==p[:l] and Q==p[::-1][:h] and l+h<=n+1
        mid=p[l-1:n-h+1]
        q=X[:-1]+mid+Y[:-1][::-1]
        assert len(set(q))==len(q)
        ee=edges(q)
        assert not actual.intersection(ee)
        actual.update(ee)
        dual+=l>1 and h>1
        pin+=l+h==n+1
    assert actual.isdisjoint(missing) and len(actual)+len(missing)==n*(n-1)//2
    return n,actual,missing,dual,pin

def main():
    counts=Counter()
    def sample(*args,**kw):
        t=make(*args,**kw);counts['local']+=1;return t
    def whole(b,join=()):
        n,G,F,d,p=global_check(b,join)
        counts.update({'whole':1,'actual edges':len(G),'dual rows':d,'shared pin':p})
        return n,G,F
    for a in range(1,62,2):
        for b in range(1,16,2):
            sample(pairs=[(a,b)])
    for a in range(2,62,2):
        for b in range(4,24,2):
            sample(pairs=[(a,b)])
    for a in range(2,30,2):
        for b in range(2,30,2):
            sample(pairs=[(a,b)],anchor=1+(a+b)%13*2)
    for ell in range(3,122,2):
        L=[ell,7,3]
        sample(L,(1,3),[(4,2),(5,7)])
        sample(L,(2,4),[(2,2),(4,6)], anchor=3)
    # Uniformly flavored tests; parity, lengths, pin overlap and edge uniqueness.
    r=Random(583141)
    for i in range(120):
        odd=tuple(2*r.randint(1,7)+1 for _ in range(r.randint(1,5)))
        ends=(2*r.randrange(6)+1,2*r.randrange(6)+1)
        pa=[(2*r.randrange(5)+1,2*r.randrange(5)+1) for _ in range(r.randint(0,4))]
        pa += [(2*r.randrange(4)+2,2*r.randrange(4)+4) for _ in range(r.randint(0,3))]
        ba=sample(odd,ends,pa)
        be=sample(odd,(ends[0]+1,ends[1]+1),[(x+x%2,y+y%2) for x,y in pa],anchor=2*r.randrange(7)+3)
        whole([ba,be],(0,) if i%2 else ())
        if i%8==0:
            for b in (ba,be):
                n,G,F=whole([b,b])
                assert n==2*b[0] and n>6
                for x in range(b[0]):
                    assert all(edge(x,y) in G for y in range(b[0],n))
                assert sum(0 in e for e in F)>=3
                even=b[3]|{b[0]+x for x in b[3]}
                assert all(edge(x,y) in G for x in even for y in even if x<y)
                counts['literal mixed even-core witnesses']+=1
    for anchor in (0,1,3,5,7,9):
        pairs=([(3,5),(2,4),(1,7)] if not anchor else [(2,2),(4,2),(6,8)])
        b=sample(pairs=pairs,anchor=anchor)
        n,G,F=whole([b,b])
        assert n==2*b[0] and len(F)==n-2
        assert 2*len(G)>(n-2)*(n-1)
        even=b[3]|{b[0]+x for x in b[3]}
        # The exact exception at anchor=1 is an edge from hub to its anchor tip.
        even_missing={e for e in F if set(e)<=even}
        assert len(even_missing)==(2 if anchor==1 else 0)
        counts['sharp forest instances']+=1
    for anchor in (1,3,5,19):
        sample(anchor=anchor)
    for sz in (1,3,8,20):
        a=sample([5,7],(2,2),[(2,2)]*sz,anchor=3)
        n,G,F=whole([a,a])
        even=a[3]|{a[0]+x for x in a[3]}
        assert len(even)==8+4*sz
        assert all(edge(x,y) in G for x in even for y in even if x<y)
        counts['largest even clique']=max(counts['largest even clique'],len(even))
    print(dict(sorted(counts.items())))

if __name__=='__main__':main()
