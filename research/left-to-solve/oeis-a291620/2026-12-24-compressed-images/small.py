from collections import Counter
from math import gcd,lcm
from random import Random
R=Random(291620)
def odd(n):
    while n%2==0:
        n//=2
    return n
def step(m,t):
    return t+(gcd(m,2*t+1)-1)//2
def image(S,P,m):
    Q=lcm(P,m)
    return {step(m,t)%Q for t in range(Q) if t%P in S},Q
def f(k,t):
    for m in range(3,k+1):
        t=step(m,t)
    return t
def base_and_survivors(k):
    P=lcm(*(odd(m) for m in range(3,k+1)))
    rep={}
    for t in range(P):
        u=f(k,t)
        v=u%P
        rep[v]=max(rep.get(v,-1),u-t)
    return P,rep
for i in range(2,42):
    b=2*i
    for k in range(2,82):
        b+=gcd(k,b)
        assert b==2*f(k,i-1)+k+2,(i,k,b)
print('literal row normalization checks',40*80,flush=True)
for k in [3,7,11,13,17]:
    P,V=base_and_survivors(k)
    assert (P,len(V))=={3:(3,2),7:(105,50),11:(3465,1554),13:(45045,18420),17:(765765,299931)}[k]
    D=sum((odd(j)-1)//2 for j in range(3,k+1))
    for _ in range(1000):
        t=R.randrange(D+1,D+5*P+2)
        u=f(k,t)
        t0=u-V[u%P]
        assert 1<=t0<=t
        assert f(k,t0)==u
    print('first-preimage checks',k,P,len(V),D,flush=True)

def fresh(S,P,p):
    A,Q=image(S,P,p)
    h=(p-1)//2
    corr=sum((x-h)%P in S for x in S)
    assert len(A)==p*len(S)-corr
    assert all(
        (v in A)==(
            False if v%p==h else
            ((v%P in S) or ((v-h)%P in S)) if v%p==p-1 else
            (v%P in S)
        ) for v in range(Q)
    )
    return A,Q

def occupancy(A,M,P):
    ans=Counter(x%M for x in A)
    return lambda x: ans[x]

for k in range(18):
    M=15*(1+2*(k%3))
    S={x for x in range(M) if R.randrange(3)}
    A,P=fresh(S,M,29)
    B,Q=image(A,P,15)
    assert Q==P
    T={step(15,x)%M for x in S}
    h=14
    offsets=[0,1,2,7]
    # Occupancy threshold and difference in Step 30 derived by direct fibre count.
    occ=occupancy(B,M,P)
    uni=uni1=extras=0
    for x in range(M):
        g=[z for z in offsets if step(15,x-z)==x]
        base=[z for z in g if (x-z)%M in S]
        add=[z for z in g if (x-z-h)%M in S]
        if len(base)>=2:
            assert occ(x)==29
        elif len(base)==1:
            assert occ(x)==28
        else:
            assert occ(x)==len(add)
            extras+=len(add)
        uni+=bool(base);uni1+=len(base)==1
    assert len(B)==29*uni-uni1+extras
    C,Q=fresh(B,P,31)
    assert Q==M*29*31
    o=occupancy(C,M,Q)
    assert all(o(x)>=840 for x in T)
print('full two-prime CRT fixtures',18,flush=True)

for M,P,k in [(45,45*7,15),(45,45*7,35),(21,21*5,49),(27,27*5,81),(15,15*29,29),
              (77,77*3,49),(315,315*13,125),(15,15*29,31),(105,105*13,39),
              (45,45*11,18),(135,135*7,15),(27,27*5*7,25),(21,21*5*7,81)]:
    F=P//M
    for z in range(12):
        H=F-R.randrange(0,F//4+1)
        S={x for x in range(M) if R.randrange(3)}
        old={}
        for x in range(M):
            m=H if x in S else R.randrange(F+1)
            old[x]=R.sample(range(F),m)
        A={x+M*j for x,J in old.items() for j in J}
        e=odd(k);d=gcd(e,M)
        B,Q=image(A,P,e);lift=Q//P
        T={step(d,x)%M for x in S}
        G=H*lift;loss=0
        if lift==e and e in [29,31]:
            G=(e-1)*H
            h=(e-1)//2
            loss=max(0,2*H-F)*sum((x-h)%M in S for x in S)
        else:
            primes=[p for p in range(2,e+1) if e%p==0 and all(p%j for j in range(2,p))]
            if lift>1 and len(primes)==1 and lift==primes[0] and d==e//lift:
                G=(lift-1)*H
            else:
                for p in primes:
                    power=p
                    while e%(power*p)==0:
                        power*=p
                    if d%power:
                        G-=Q//M//p
            loss=max(0,2*G-Q//M)*(len(S)-len(T))
        o=occupancy(B,M,Q)
        assert all(o(x)>=G for x in T),(M,P,k,z,H,G)
        assert len(B)<=lift*len(A)-loss,(M,P,k,z,H,G,loss)
print('literal coverage transfer fixtures',13*12,flush=True)
