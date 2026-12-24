from collections import Counter, defaultdict
import hashlib,itertools
from literal import grow

def normedge(a,b): return (a,b) if a<=b else (b,a)
def candidates(a,delta):
    x,y=a; u,v=delta
    q=abs(u)+abs(v)
    for s in (-1,1):
        yield (x+(u-s*v)//q,y+(v+s*u)//q)
def inside(a,D,E):
    return -D<=a[0]<=0 and -E<=a[0]+a[1]<=0
def norm(a,n):return (a[0]-(n-1),a[1]-(n//2+1))
def normal(n,f,d,e,D,E,wall=None):
    occ=frozenset(v for a in d if d[a]>0 and inside(v:=norm(a,n),D,E))
    edges=frozenset(normedge(A,B) for a,b in e if inside(A:=norm(a,n),D,E) and inside(B:=norm(b,n),D,E))
    act=frozenset((B,(b[0]-a[0],b[1]-a[1])) for a,b in f if d[b]==1 and (wall is None or b[0]<wall) and inside(B:=norm(b,n),D,E))
    return occ,edges,act

def tick(n,G,D,E,xwall=None):
    O,H,L=G
    st=(1,int(n%2==1))
    def shift(q):return (q[0]-st[0],q[1]-st[1])
    def keep(q):return inside(shift(q),D,E)
    def allowed(q):return xwall is None or q[0]<=xwall
    def source(q):return xwall is None or q[0]<xwall
    oldmid={(a[0]+b[0],a[1]+b[1]) for a,b in H}
    offers=defaultdict(set)
    for a,d in L:
        if not source(a):continue
        for b in candidates(a,d):
            if not allowed(b):continue
            m=a[0]+b[0],a[1]+b[1]
            if m not in oldmid:offers[m].add(normedge(a,b))
    live={}; bad=set()
    O1=set(shift(a) for a in O if keep(a));H1=set(normedge(shift(a),shift(b)) for a,b in H if keep(a) and keep(b))
    born=set()
    # Anything ending in the following state can only have the old end already present.
    # Exactly one new incident edge gives the direction from that old end to the new.
    for U in offers.values():
        if len(U)!=1:continue
        a,b=next(iter(U))
        if keep(a) and keep(b):
            G1=normedge(shift(a),shift(b));H1.add(G1);born.add(G1)
        for q,p in ((a,b),(b,a)):
            # A previously occupied vertex cannot become a newly born singleton.
            if not keep(q) or q in O:continue
            s=shift(q)
            O1.add(s)
            if s in live:bad.add(s)
            live[s]=(q[0]-p[0],q[1]-p[1])
    L1=frozenset((s,d) for s,d in live.items() if s not in bad and (xwall is None or s[0]<xwall-1))
    return (frozenset(O1),frozenset(H1),L1),frozenset(born)

def cycle(n,S,D,E,N=10000):
    start=n; stages=[]; seen={}
    for _ in range(N):
        key=(n%2,S)
        if key in seen:return seen[key],n-seen[key],stages
        seen[key]=n; stages.append(S)
        S,_=tick(n,S,D,E)
        n+=1
    raise RuntimeError(('no cycle',D,E,start,N))

def encode(s):
    return repr(tuple(tuple(sorted(v)) for v in s)).encode('ascii')
def fixture(D,E):
    b=2*max(D,E)+8
    n,f,d,e=next(itertools.islice(grow(b,True), b-1,None))
    assert n==b
    return b,normal(n,f,d,e,D,E)
if __name__=='__main__':
    import time
    for D,E in [ (4,4),(8,8),(8,16),(12,24),(16,32),(24,48),(32,64),(48,96),(64,128) ]:
        b,S=fixture(D,E)
        j,p,states=cycle(b,S,D,E)
        for n,f,d,e in itertools.islice(grow(b+max(24,p+2),True),b-1,None):
            T=states[n-b if n<j else j-b+(n-j)%p]
            Sa=normal(n,f,d,e,D,E)
            if T!=Sa:
                print('bad',D,E,b,n,j,p)
                for v,w in zip(T,Sa): print('side',len(v-w),len(w-v),list(sorted(v-w))[:3],list(sorted(w-v))[:3])
                raise SystemExit(1)
        print(D,E,b,j,p,'hash',hashlib.sha256(b';'.join(encode(t) for t in states)).hexdigest(),flush=True)
