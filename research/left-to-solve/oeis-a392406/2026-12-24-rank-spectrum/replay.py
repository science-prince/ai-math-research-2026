from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import groupby

D=30
N=D+38

@lru_cache(400000)
def enc(s):
    return tuple(sum(1 for _ in g) for _, g in groupby(s))

@lru_cache(400000)
def R(s):
    return 0 if len(s)==1 else 1+R(enc(s))

def good(P):
    s=enc(P)
    if not s or s[-1]!=3:
        return False
    return (R(s+(1,1))!=R(s+(2,)) and R(s+(2,1))==R(s+(2,))
            and R(s+(3,))!=R(s+(2,)) and R(s+(3,1))==R(s+(3,)))

def compositions(n):
    if not n:
        yield ()
        return
    for mask in range(1<<(n-1)):
        cuts=[0]+[i for i in range(1,n) if mask & (1<<(i-1))]+[n]
        yield tuple(b-a for a,b in zip(cuts,cuts[1:]))

def comp2(n):
    if not n:
        yield ()
    else:
        for a in range(1,n+1):
            for s in comp2(n-a):
                yield (a,)+s

def literal(s):
    out=[]; prev=None
    for b in s:
        if b==prev:
            out[-1]+=1
        else:
            out.append(1)
        prev=b
    return tuple(out)

@lru_cache(400000)
def iter_R(w):
    steps=0
    while len(w)>1:
        w=literal(w)
        steps+=1
    return steps

def word_replay(w, last_matches):
    last=1+iter_R(w) if last_matches else -1
    changes=0
    k0=0
    for k in range(1,1024):
        a=1+iter_R(w)
        if a==last:
            if len(w)==1 or w[-1]>w[-2]:
                return k0, changes, last
            w=w[:-1]+(w[-1]+1,)
        else:
            changes+=1
            k0=k
            w=w+(1,)
            last=a
    raise AssertionError(w)

def full_replay(P,d,t):
    W=P+(d,t)
    c=1+iter_R(W)
    s=tuple(v for h,k in enumerate(W) for v in ((c if h==len(W)-1 else 1000+h),)*k)
    assert literal(s)==W
    prev=s[-1]; k0=0; values=[]
    for k in range(1,1024):
        v=iter_R(s)
        W1=literal(s)
        if prev==v and (len(W1)==1 or W1[-1]>W1[-2]):
            return k0, tuple(values)
        if v!=prev:
            k0=k; prev=v
        s+=v,
        values.append(v)
    raise AssertionError(W)

@lru_cache(250000)
def affine_stage(s,in_long_run=True):
    a=iter_R(s); result=None
    for k in range(1,5):
        b=iter_R(s+(k,))
        if b==a:
            break
        a=b
    else: raise AssertionError(s)
    U=(s[:-1]+(s[-1]+1,)) if k==1 else s+(k-1,1)
    if iter_R(U)==a:
        result=0,k,(),k
    elif k==1 and in_long_run:
        A,B,seq,T=affine_stage(U,True)
        result=A+1,B,(k,)+seq,T
    else:
        A,B,seq,T=affine_stage(U,False)
        result=A,B+k+1,(k,)+seq,T
    return result

def symbolic(n,e):
    d=n-e
    for P in comp2(e):
        u,v,_,_=affine_stage(literal(P+(d,)))
        yield P,0,u,u*d+v
    for t in range(1,e+1):
        for P in comp2(e-t):
            q=P+(d,t)
            if iter_R(q)==iter_R(P+(d,d)):
                continue
            u,v,steps,stop=affine_stage(literal(P+(d,d)))
            if u==2:
                assert steps==(1,1) and stop==1 and v==1
            yield P,t,u+1,(u+1)*d+v-t

by_def=defaultdict(set); weighted=defaultdict(Counter)
census=[]
for w in range((D+15)//3+1):
    live=[P for P in compositions(w) if good(P)]
    census.append(len(live))
    for P in live:
        c=2+R(enc(P)+(1,1))
        for t in range(1,(D+19-3*w)//4+1):
            diff=3*w+4*t-19
            assert 0<=diff<=D
            by_def[diff].add((P,t)); weighted[diff][len(P)+1,c]+=1
print("good prefix composition counts by weight:",census)

from_alt=defaultdict(set)
for e in range((D+26)//3+1):
    for P,t,A,score in symbolic(N,e):
        assert A<=3
        if score>=3*N-18-D:
            assert A==3
            from_alt[3*N-18-score].add((P,t))
assert by_def==from_alt
tab=tuple(len(by_def[d]) for d in range(D+1))
assert tab==(1,0,0,1,1,0,3,1,1,3,3,1,9,3,3,18,9,3,40,18,9,76,40,18,155,76,40,306,155,76,618)
print("deficit counts D=0..30:",tab)
print("two model census shared profiles:",sum(tab))
canon=repr([(D1,sorted(weighted[D1].items())) for D1 in range(D+1)])
print("weighted census SHA256:",sha256(canon.encode()).hexdigest())

small=0
for n in (19,20,21,64):
    lead=[]
    for e in range(10):
        d=n-e
        for P,t,A,score in symbolic(n,e):
            W=P+(d,t) if t else P+(d,)
            got,_,_=word_replay(W,bool(t))
            assert got==score
            small+=1
            if score==3*n-18:
                lead.append((W,1+iter_R(W)))
            assert score<=3*n-18
    want=[((2,1,1,1,n-6,1),6)]
    if n==19:
        want.append(((1,1,1,15,1),5))
    assert sorted(lead)==sorted(want)
    print("extrema",n,sorted(lead))

literal_tests=0
for dd in range(D+1):
    for P,t in sorted(by_def[dd]):
        for n in (N,N+7):
            d=n-sum(P)-t
            got,changes,_=word_replay(P+(d,t),True)
            assert got==3*n-18-dd and changes==3
            literal_tests+=1
        if dd<=12:
            d=N-sum(P)-t
            s=enc(P); a=2+R(s+(1,1)); b=2+R(s+(2,)); c=2+R(s+(3,))
            got,seq=full_replay(P,d,t)
            assert got==3*N-18-dd
            assert seq[:got]==(a,)*(d-t)+(b,)*d+(c,)*d+(b,)
            literal_tests+=1
print("literal dynamic checks, small/profile:",small,literal_tests)

for W in ((1,9,9),(10,10),(11,11)):
    a = word_replay(W,True)[0]
    d=sum(W)
    assert a < (39 if d==19 else max(2*d+1,3*d-21) if d==20 else 3*d-22)
    print("leaving equality exception",W,a)

for n in (20,21,22,23,24,29,47,68):
    hist={}
    for e in range(10):
        for P,t,A,a in symbolic(n,e):
            W=P+(n-e,t) if t else P+(n-e,)
            hist.setdefault(a,set()).add((W, bool(t)))
    order=sorted(hist,reverse=True)
    H=((1,1,1,n-4,1),True)
    S=((3,1,1,1,n-7,1),True)
    J=((2,1,1,1,n-7,2),True)
    assert order[:2]==[3*n-18,max(2*n+1,3*n-21)]
    assert hist[order[1]]==({H} if n<22 else {H,S} if n==22 else {S})
    if n>=22:
        assert order[2]==3*n-22
        assert hist[order[2]]==({J,H} if n==23 else {J})
print("runner-up crossover, third-rank crossover checks: 8 and 6")
