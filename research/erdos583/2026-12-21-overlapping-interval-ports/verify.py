
#!/usr/bin/env python3
"""R77 exact constructive certificates: only integer labels, no solver."""
from collections import Counter
from itertools import pairwise
from random import Random
from json import loads

TABLE=loads(r"""[[3,1,[0,2,1],[]],[4,1,[0,3,1,2],[[2,[1,0]],[3,[3,2]]]],[4,2,[0,1,3,2],[[1,[1,2]],[2,[3,0]]]],[5,1,[0,4,1,2,3],[[1,[1,0,2]],[3,[2,4,3,1]]]],[5,2,[0,1,4,2,3],[[2,[1,2,0,4]],[3,[4,3,1]]]],[6,1,[0,5,1,2,3,4],[[2,[3,1,0,2,4]],[3,[1,4,5,3,0]],[4,[5,2]]]],[6,2,[0,1,5,2,3,4],[[2,[3,0,2,1,4]],[3,[1,3,5,0]],[4,[5,4,2]]]],[6,3,[0,1,2,5,3,4],[[2,[1,3,0,2,4]],[3,[4,1,5,0]],[4,[3,2]],[5,[5,4]]]],[7,1,[0,6,1,2,3,4,5],[[2,[1,0,4]],[3,[5,2,0,3,1,4,6]],[4,[4,2,6,3,5,1]],[6,[6,5]]]],[7,2,[0,1,6,2,3,4,5],[[2,[3,0,2,1,4]],[3,[1,3,5,2,4,0,6]],[4,[4,6,5,1]],[5,[6,3]]]],[7,3,[0,1,2,6,3,4,5],[[2,[1,3,0,2,4]],[3,[3,2,5,1,4,0,6]],[4,[6,1]],[5,[4,6,5,3]]]],[8,1,[0,7,1,5,2,6,4,3],[[2,[3,1,2,0,4]],[3,[1,4,5,0,6]],[4,[4,2,7,3,5,6,1,0]],[5,[5,7,6,3,2]],[6,[7,4]]]],[8,2,[0,1,7,2,3,4,5,6],[[2,[3,0,2,1,4]],[3,[1,3,5,0,4,6]],[4,[4,2,5,1,6,7,0]],[5,[7,3,6,2]],[6,[5,7,4]]]],[8,3,[0,1,2,7,3,4,5,6],[[2,[1,3,0,4]],[3,[4,2,0,5,1,6]],[4,[3,5,2,6,4,1,7,0]],[5,[7,6,3,2]],[6,[5,7,4]]]],[8,4,[0,1,2,3,7,4,5,6],[[2,[1,3,0,2,4]],[3,[3,5,0,4,1,6]],[4,[4,3,6,2,5,1,7,0]],[5,[7,2]],[6,[5,7,6,4]]]]]""")

def edge(x,y):
    return (x,y) if x<y else (y,x)

def es(p):
    return [edge(x,y) for x,y in pairwise(p)]

def z(r,n):
    return [r+((j//2) if j%2==0 else -((j+1)//2)) for j in range(n)]

def clip(r,L):
    return z(r,1+min(2*r,2*(L-r)-1))

def oldcycle(L):
    k,s=divmod(L,4)
    if s in (0,3):
        h=L//2
        r,t=h,(h//2 if s==0 else (3*h+1)//2)
        spec=[(z(r,L),z(t,h)),(z(t,h+1),[r])]
    elif s==1:
        r,t=k+1,2*k+1
        spec=[(z(r,2*k+3),z(r,2*k-1)+[2*k+2]),(z(t,4*k),[t,1])]
    else:
        r,t=2*k,2*k+1
        def walk(start,d):
            path=[start]
            for i in range(d):
                path.append(4*k-1+2*(i%2)-path[-1])
            return path
        spec=[(z(r,4*k+1),walk(r,2*k)),(z(t,4*k+2),walk(t,2*k-1))]
    bounds=[(2*k-1,4*k,k,2*k),
            (2*k+1,4*k+2,k+1,2*k),
            (4*k-1,4*k+2,2*k,2*k+1),
            (4*k+1,6*k+4,2*k+1,k+1)][s]
    return spec,bounds

def local_assert(L,spec):
    po=Counter();pq=Counter()
    for P,Q in spec:
        assert P==z(P[0],len(P)) and set(P)<=set(range(L))
        assert Q[-1]==P[-1] and set(Q)<=set(P)
        assert len(set(P))==len(P) and len(set(Q))==len(Q)
        po.update(es(P));pq.update(es(Q))
    assert all(v==1 for v in po.values()) and all(v==1 for v in pq.values()) and pq<=po
    return po,pq

def cyctype(L,F):
    A=[[] for _ in range(L)]
    for i,j in F:
        A[i].append(j);A[j].append(i)
    assert all(len(row)==2 for row in A)
    reached={0}; pending=[0]
    while pending:
        u=pending.pop()
        for v in A[u]:
            if v not in reached:
                reached.add(v);pending.append(v)
    assert len(reached)==L

def exact_fixture(data):
    L,d,C,D=data
    assert sorted(C)==list(range(L)) and C[0]==0
    idx=C.index(L-1)
    assert min(idx,L-idx)==d
    Q=dict(D)
    assert len(Q)==len(D) and 0 not in Q
    spec=[]
    for k in range(1,L):
        P=clip(k,L)
        spec.append((P,Q.get(k,[P[-1]])))
    po,pq=local_assert(L,spec)
    assert len(po)==L*(L-1)//2
    assert set(po-pq)==set(es(C+[C[0]]))
    return spec

def shifted(spec,start):
    return [([x+start for x in p],[x+start for x in q]) for p,q in spec]

def assembly(N,gadgets,require_exact=False,trim_intervals=()):
    assert N%2==0
    allold=set();allq=set();tab={}
    for a,L,S in gadgets:
        assert 0<=a<a+L<=N
        for P,Q in shifted(S,a):
            assert P[0] not in tab
            assert not (allold & set(es(P))) and not (allq & set(es(Q)))
            allold.update(es(P));allq.update(es(Q))
            tab[P[0]]=(P,Q)
    trim_old=set();trims={}
    for a,L in trim_intervals:
        assert 0<=a<a+L<=N
        local=set()
        for r in range(1,L):
            p=[x+a for x in clip(r,L)]
            local.update(es(p))
            key=a+r
            if len(p)>len(trims.get(key,[])):
                trims[key]=p
        assert local=={(x,y) for y in range(a,a+L) for x in range(a,y)}
        trim_old.update(local)
    assert not (allold & trim_old)
    assert not (set(tab) & set(trims))
    active=set(tab)
    tab.update({r:(p,[p[-1]]) for r,p in trims.items()})
    missing=(allold-allq)|trim_old
    output=set();used=0
    for r in range(N//2):
        V=[v%N for v in z(r,N)]
        L,R=tab.get(r,([V[0]],[V[0]])),tab.get(r+N//2,([V[-1]],[V[-1]]))
        lp,lq=L;rp,rq=R
        assert lp==V[:len(lp)] and rp==V[N-len(rp):][::-1]
        low,high=len(lp)-1,N-len(rp)
        if low>high:
            assert r not in active and r+N//2 not in active
            continue
        Q=lq[:-1]+V[low:high+1]+rq[:-1][::-1]
        assert len(Q)==len(set(Q))
        Qes=es(Q)
        used+=bool(Qes)
        assert not (output & set(Qes))
        output.update(Qes)
    assert used<=N//2 and (used==N//2 if require_exact else True)
    assert output.isdisjoint(missing)
    assert len(output)+len(missing)==N*(N-1)//2
    return len(output),missing

def check():
    tests=Counter()
    kit={}
    for L in range(3,401):
        S,(lo,hi,lw,rw)=oldcycle(L)
        po,pq=local_assert(L,S)
        F=po-pq
        cyctype(L,F)
        assert all(lo<=x+y<=hi for x,y in po)
        assert all(x>=lw or y>=lw for x,y in po)
        assert all(x<L-rw or y<L-rw for x,y in po)
        kit[L]=(S,lw,rw)
        tests['analytic local cycles']+=1

    def add(tag,n,g):
        m,F=assembly(n+n%2,g,True)
        tests[tag]+=1; tests['surviving edges']+=m
        return F

    for L in range(3,27):
        S,_,rw=kit[L]
        for M in range(3,27):
            T,lw,_=kit[M]
            for w in range(min(L-1,M-1,max(lw,rw))+1):
                add('all one-sided overlap fixtures',L+M-w,[(0,L,S),(L-w,M,T)])

    for k in range(1,32):
        L=4*k+2; w=2*k
        S,lw,rw=kit[L]
        assert min(lw,rw)>=w
        F=add('unbounded-profile twin fixtures',2*L-w,[(0,L,S),(L-w,L,S)])
        deg=Counter(x for p in F for x in p)
        assert [v for v in range(2*L-w) if deg[v]==4]==list(range(L-w,L))
        assert max(deg.values())==4 and min(deg.values())==2

    for depth in range(1,5):
        E=[(0,4**j,kit[4**j][0]) for j in range(1,depth+1)]
        F=add('nested power-of-four bouquets',4**depth,E)
        assert sum(0 in e for e in F)==2*depth

    rng=Random(58377201)
    def recursively(G,a,L,depth):
        S,lw,rw=kit[L]
        G.append((a,L,S))
        if depth:
            for st,width in [(a,lw),(a+L-rw,rw)]:
                first=min(rng.randrange(1,16),width)
                if first>=3:
                    off=rng.randrange(width-first+1)
                    recursively(G,st+off,first,depth-1)
        return G
    for _ in range(100):
        L=rng.randrange(20,101)
        add('mixed clean-port nesting trees',L,recursively([],0,L,4))

    literal={}
    expected=set((L,d) for L in range(3,9) for d in range(1,L//2+1))
    for dat in TABLE:
        L,d,*_=dat
        assert (L,d) not in literal
        literal[L,d]=exact_fixture(dat)
        tests['endpoint separation certificates']+=1
    assert set(literal)==expected
    for _ in range(160):
        a=0;G=[]
        for _ in range(rng.randrange(2,15)):
            L,d=rng.choice(sorted(literal))
            G.append((a,L,literal[L,d]))
            a+=L-1
        add('arbitrary-port cycle chains',a+1,G)
    def reaches(n,i=0,last=0):
        if i==n:
            yield []
        else:
            for j in range(max(i,last),n):
                for tail in reaches(n,i+1,j):
                    yield [j]+tail
    for n in range(2,11,2):
        for k in reaches(n):
            intervals=[(u,r-u+1) for u,r in enumerate(k) if u<r]
            m,F=assembly(n,[],trim_intervals=intervals)
            assert F=={(u,v) for u,r in enumerate(k) for v in range(u+1,r+1)}
            tests['proper-interval order fixtures']+=1
            tests['surviving edges']+=m

    for _ in range(120):
        L=rng.randrange(20,101)
        S,lw,rw=kit[L]
        I=[]
        for start,width in [(0,lw),(L-rw,rw)]:
            for __ in range(rng.randrange(1,8)):
                first=rng.randrange(width)
                I.append((start+first, rng.randrange(1,width-first+1)))
        m,F=assembly(L+L%2,[(0,L,S)],trim_intervals=I)
        assert len(F)>=L
        tests['mixed overlapping clique trims']+=1
        tests['surviving edges']+=m
    for k,v in sorted(tests.items()):
        print(k,v)
if __name__=='__main__':
    check()
