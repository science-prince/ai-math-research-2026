from itertools import combinations, product
from math import comb
from random import Random
from collections import Counter
rng = Random(58312076)

def cyclecoeff(n,k,d=1):
    if n==0: return int(k==0)
    return 2*n*comb(2*n-k,k)//(2*n-k)*d**k if 0<=k<=n else 0

def arm_cycles(sizes,d):
    es=set(); at=0
    for t in sizes:
        if t==1:
            at+=1
            continue
        for i in range(t):
            u=at+i; v=at+(i+1)%t
            for a in range(d):
                for b in range(d,2*d):
                    es.add(tuple(sorted((2*d*u+a,2*d*v+b))))
        at+=t
    return es

def matching_graphs(V):
    if not V:
        yield frozenset()
        return
    z,*R=V
    yield from matching_graphs(R)
    for y in R:
        if z//2==y//2: continue
        for es in matching_graphs([v for v in R if v!=y]):
            yield es|{(z,y)}

def switch(n,d,es,steps):
    A=sorted(es); E=set(es); m=2*d
    for _ in range(steps):
        p,q=rng.sample(range(len(A)),2)
        a,b=A[p];c,w=A[q]
        if rng.randrange(2): a,b=b,a
        if rng.randrange(2): c,w=w,c
        if len({a,b,c,w})<4 or a//m==w//m or c//m==b//m: continue
        x=tuple(sorted((a,w))); y=tuple(sorted((c,b)))
        if x in E or y in E: continue
        E.remove(A[p]); E.remove(A[q]); A[p]=x;A[q]=y;E.add(x);E.add(y)
    return E

def generated(n,d):
    E=set(); deg=[0]*(2*d*n)
    cand=list(combinations(range(2*d*n),2))
    rng.shuffle(cand)
    take=rng.randrange(1,11)
    for v,w in cand:
        if deg[v]<d and deg[w]<d and rng.randrange(11)<take:
            E.add((v,w)); deg[v]+=1;deg[w]+=1
    return E

record=Counter()
def check(n,d,E,allranks=False,label='random'):
    q=2*d; D=q*n
    adj=[0]*D
    for x,y in E:
        adj[x]|=1<<y; adj[y]|=1<<x
    assert all(z.bit_count()<=d for z in adj)
    maski=[((1<<q)-1)<<(i*q) for i in range(n)]
    adj=[z&~maski[i//q] for i,z in enumerate(adj)]
    nr=[x.bit_count() for x in adj]
    degmap=[[(z&m).bit_count() for m in maski] for z in adj]
    W=sum(sum(x*y for x,y in combinations(a,2)) for a in degmap)
    deficit=n*q*d-sum(nr);M=deficit//2
    assert deficit==2*M
    A=[0]*(n+1);T=0; occ=0; du=0; delta=0; free=0
    lim=n if allranks else min(4,n)
    def rec(i,L,b):
        nonlocal occ,du,delta,free
        if i==n:
            A[len(L)]+=1
            if len(L)==3:
                I=[v//q for v in L]
                inside=sum(maski[j] for j in I)
                avail=(2*d*n-2*d*3)-(b&~inside).bit_count()
                free+=avail
                delta+=sum(d-nr[v] for v in L)
                occ+=sum(degmap[v][j] for v in L for j in I)
                du+=sum((adj[v]&~inside).bit_count() for v in L)-(b&~inside).bit_count()
            return
        rec(i+1,L,b)
        if len(L)==lim: return
        choices=maski[i]&~b
        while choices:
            t=choices&-choices;choices^=t
            v=t.bit_length()-1
            rec(i+1,L+[v],b|adj[v])
    rec(0,[],0)
    for v in range(D):
        for w in range(v+1,D):
            if adj[v]>>w&1:
                T+=((adj[v]&adj[w])>>(w+1)).bit_count()
    assert 3*T<=W
    B=[cyclecoeff(n,k,d) for k in range(lim+1)]
    assert all(A[i+1]*B[i]>=A[i]*B[i+1] for i in range(lim))
    if n>=2:
        assert A[2]==B[2]+M
    if n>=3:
        assert A[3]==B[3]+d*(n-2)*deficit+W-T
    if n>=4:
        S=delta+occ+du
        assert 4*A[4]==free==d*(2*n-9)*A[3]+S
        bnd=2*n*(2*n-5)*d**4+4*d*d*deficit+2*(2*n-7)*d*W
        assert S>=bnd
        scale=2*n-4
        LHS=4*scale*A[4]-(2*n-6)*(2*n-7)*d*A[3]
        gap=scale*d*d*deficit+(scale*2*(2*n-7)-6)*d*W+6*d*T
        assert LHS>=gap
        rig=(deficit==W==0 and all(
            sum(bool(degmap[v][j]) for v in range(q*i,q*(i+1))) in (0,d)
            for i in range(n) for j in range(n) if i!=j))
        assert (LHS==0)==rig
        record['equal3to4']+=rig
        record['literal triples checked']+=A[3]
    record[label]+=1

for n in range(1,6):
    for E in matching_graphs(list(range(2*n))):
        check(n,1,E,True,'exhaustive degree-one graphs')

for d in range(1,5):
    for s in [(3,),(4,),(3,3),(3,4),(4,4),(2,2),(1,3),(1,2,2),(6,)]:
        E=arm_cycles(s,d);n=sum(s)
        check(n,d,E,False,'designed fixtures')
        if E:
            check(n,d,E-{min(E)},False,'single missing edge')
    for n in range(4,8):
        for _ in range(32):
            check(n,d,generated(n,d),False)
            check(n,d,switch(n,d,arm_cycles((n,),d),rng.randrange(0,20)),False,'degree-preserving switch')

def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return r

def path(L):
    return [comb(L+1-k,k) for k in range((L+1)//2+1)]

def cycle(n):
    return [cyclecoeff(n,k) for k in range(n+1)]

def pp(ns):
    if not ns: return {0:1}
    ((n,is_cycle),*R)=ns
    a=pp(R); rem=sum(i for i,_ in R);b={}
    terms=[(0,1)] if is_cycle else [(2*i,1) for i in range(n//2+1)]
    for t,c in a.items():
        for z,v in terms:
            u=rem-t;l=n-z
            b[t+z]=b.get(t+z,0)+c*v
            if min(u,l)>0:
                shift=t+z+2*min(u,l)
                b[shift]=b.get(shift,0)+(1+(u==l))*c*v
    return b

for _ in range(500):
    ns=[(rng.randint(1,6),rng.randrange(2)==0) for j in range(rng.randint(1,8))]
    n=sum(i for i,_ in ns)
    actual=[1]
    for (i,is_cycle) in ns:
        actual=mul(actual,cycle(i) if is_cycle else path(2*i))
    coeff=pp(ns)
    assert all(t%2==0 and 0<=t<=n for t in coeff)
    decomp=[sum(v*cyclecoeff(n-t,k-t) for t,v in coeff.items()) for k in range(n+1)]
    assert decomp==actual and coeff[0]==1
    B=cycle(n)
    assert all(actual[i]*B[i+1]<=actual[i+1]*B[i] for i in range(n))
    record['larger path-cycle decompositions']+=1

for k,v in sorted(record.items()): print(k,v)
