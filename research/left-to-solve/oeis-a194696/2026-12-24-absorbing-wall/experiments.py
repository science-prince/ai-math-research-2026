"""Coordinate-level replay and large-dyad extrapolation of a finite local window."""
import hashlib
from collections import Counter, defaultdict
from itertools import islice
from literal import grow, canon, mid, count
from moving import cycle, fixture, norm, normal, tick, inside, encode

def folded(h,M):
    """Independent literal undirected-edge update with an absorbing column h."""
    front={((0,0),(-1,0)),((0,0),(0,1))}
    base={((i,-(i%2)),(i+1,-(1-i%2))) for i in range(h+3)}
    edges={canon(*e) for e in front}|base
    mids={mid(*e) for e in edges}
    degree=Counter(a for e in edges for a in e)
    for n in range(1,M+1):
        yield n,front,degree,edges
        offered=defaultdict(set)
        for a,b in front:
            if degree[b]!=1 or b[0]>=h: continue
            x,y=b;u=x-a[0];v=y-a[1]
            k=abs(u)+abs(v)
            for sign in [-1,1]:
                c=(x+(u-sign*v)//k,y+(v+sign*u)//k)
                if c[0]>h or c[1]+2<(-2*c[0]) or mid(b,c) in mids: continue
                offered[mid(b,c)].add((b,c))
        front=set()
        for q,L in offered.items():
            if len({canon(*e) for e in L})!=1: continue
            front.update(L)
            a,b=next(iter(L))
            degree[a]+=1;degree[b]+=1
            mids.add(q);edges.add(canon(a,b))

def edgewindow(F,n,D,E):
    return frozenset(canon(p,q) for a,b in F
        if inside(p:=norm(a,n),D,E) and inside(q:=norm(b,n),D,E))

def fullcmp(M=1024):
    F=iter(grow(M+1));theHash=hashlib.sha256();matched=0
    for n,ff,dd,_ in islice(F,4):
        assert n in range(1,5)
    assert len({b for a,b in ff if dd[b]==1})==2
    for T in (2**k for k in range(2,M.bit_length())):
        h=T//2
        for (_,G,_,_),(n,Fw,_,_) in zip(folded(h,min(T,M+1-T)),F):
            proj=frozenset(canon((a[0]+h,a[1]-T),(b[0]+h,b[1]-T)) for a,b in Fw
                    if max(a[0],b[0])<=0 and not a[0]==b[0]==0)
            assert proj==frozenset(canon(*p) for p in G)
            assert 2*len(proj)==count(Fw)
            matched+=len(proj)
            theHash.update(repr(tuple(sorted(proj))).encode())
        if T==M:
            assert n==M+1 and len(G)==2
        else:
            assert n==2*T and len(G)==T
    print('literal whole strip:',M+1,'total edges in half-generation projections',matched,'digest',theHash.hexdigest())

def nearwall(D=8,E=16,R=10):
    b,S=fixture(D,E)
    j,p,A=cycle(b,S,D,E)
    assert j==b and p==32
    previous=None
    hs=(64,128,256,2**32)
    for h in hs:
        assert h>=j
        S=A[j-b+(h-j)%p]
        Z=S
        ts=[]
        if h!=hs[-1]:
            F=islice(grow(h+R,True),h-1,None)
            G=islice(folded(h,h+R),h-1,None)
            assert normal(*next(F),D,E)==S
            assert normal(*next(G),D,E,wall=h)==Z
        for n in range(h,h+R):
            S,A1=tick(n,S,D,E)
            Z,B1=tick(n,Z,D,E,xwall=h-(n-1))
            if h!=hs[-1]:
                f=next(F);g=next(G)
                assert normal(*f,D,E)==S and normal(*g,D,E,wall=h)==Z
                assert edgewindow(f[1],n+1,D,E)==A1 and edgewindow(g[1],n+1,D,E)==B1
            retained=lambda arc: max(arc[0][0],arc[1][0])<=h-n
            removed=A1-B1;added=B1-A1
            ts.append((len(removed),len(added),sum(map(retained,removed))))
        if previous is not None: assert ts==previous
        previous=ts
        print('local x/u window',D,E,'h',h,'period',p,'offset table (missing/new/missing-retained)',ts)
    print('state at h=2^32+10 (free, folded) sha256',hashlib.sha256(encode(S)+b'\0'+encode(Z)).hexdigest())

def lowerline():
    for h in (8,16,32,64,128,256,512):
        H=h//2
        N=0
        snapshots=0
        for n,F,d,_ in folded(h,2*h+1):
            if n<h+1:continue
            live={b:(a,b) for a,b in F if d[b]==1 and b[0]<h}
            if n==h+1:
                p=(h-1,H-2)
                assert live[p][0]==(h-1,H-1)
                prev={p}
            else:
                prev={b for a,b in live.values() if a in prev}
                snapshots+=1
                if n>=h+H: assert not prev
            if prev:N=n
        assert N==h+H-1
        print('low lineage exact replay',h,'last active',N,'full descendant snapshots',snapshots)

if __name__=='__main__':
    fullcmp()
    lowerline()
    nearwall()
