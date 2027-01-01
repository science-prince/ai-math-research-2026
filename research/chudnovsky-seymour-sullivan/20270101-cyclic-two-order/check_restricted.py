"""Exact rational audit of the restricted cyclic feedback-arc bound."""
from itertools import combinations_with_replacement, combinations
from fractions import Fraction as F
from random import Random

def bound_components(p,S):
    n=(p-1)//2;k=len(S);x=max(S,default=0);w=sum(S);g=p*(n-k)
    assert 3*k<=p-1
    assert w>=0 and g>0
    # c0=(14-2sqrt(19))/15 < 361/1025, by an exact square.
    C=F(361,1025)
    assert (F(7)-15*C/2)**2<19
    assert min(w,k*p-2*w)<=C*g+(1-C)*g/p
    if p>=83:assert min(w,k*p-2*w)<F(9,25)*g
    if k*4>p-1:
        P=2*n
        if 3*x<=P:
            f=F(k*P,3)-F(k*k,2)
            assert w<=f+F(k,2)
        else:
            h=F(3*x-P,2); q=k-h;free=P-2*x
            assert 0<=q<=free
            assert h>=0
            fx=(F(x*x)-F(P-x,2)**2+free*free-(free-q)**2)/2
            f=max(F(k*P,3)-F(k*k,2),F(19*k*k-12*P*k+2*P*P,2))
            assert w<=fx+F(k,2)<=f+F(k,2)
    return F(min(w,k*p-2*w),g)

def literal_restricted(n):
    p=2*n+1
    masks=[0]*n
    for a,b,c in combinations_with_replacement(range(1,n+1),3):
        if a+b+c==p:
            masks[c-1]|=1<<(a-1)
    # Enumerate configurations via incremental pair-sum masks, inclusive repetitions.
    def extend(selected,nexts,pairs):
        yield selected
        for q,x in enumerate(nexts):
            if pairs>>(p-x)&1 or selected>>(p-2*x)&1 or 3*x==p:continue
            newp=pairs|1<<(2*x)
            tails=selected
            while tails:
                y=(tails&-tails).bit_length()-1;tails^=1<<y
                newp|=1<<(x+y)
            yield from extend(selected|1<<x,nexts[q+1:],newp)
    for mask in extend(0,list(range(1,n+1)),0):
        yield [v for v in range(1,n+1) if (mask>>v)&1]

def no_zero(p,S):
    U=set(S);Q={(a+b)%p for a in U for b in U}
    return 0 not in U and 0 not in Q and all((-a)%p not in Q for a in U)

def exact_feedback(p,S):
    S=set(S);A=[sum(1<<y for y in range(p) if (y-x)%p in S) for x in range(p)]
    dp=[0]*(1<<p)
    for m in range(1,1<<p):
        t=m;best=p*p
        while t:
            x=(t&-t).bit_length()-1;t^=1<<x
            q=m^(1<<x)
            best=min(best,dp[q]+(A[x]&q).bit_count())
        dp[m]=best
    return dp[-1]

if __name__=='__main__':
    count=0; dense=0; worst=(F(0),None)
    for n in range(2,18):
        p=2*n+1
        for S in literal_restricted(n):
            assert no_zero(p,S)
            if len(S)*2>n:dense+=1
            q=bound_components(p,S);count+=1
            if q>worst[0]:worst=(q,(p,S))
    rng=Random(91127)
    samples=0; minus2=0
    for p in (83,85,97,101,127,199,201,237,337,499,1001):
        n=(p-1)//2
        for _ in range(43):
            seq=list(range(1,n+1));rng.shuffle(seq)
            S=set(); Q=set()
            for s in seq:
                if p-s in Q or p-2*s in S or 3*s==p:continue
                Q.update(s+t for t in S);Q.add(2*s);S.add(s)
            assert no_zero(p,S)
            bound_components(p,S);samples+=1
            minus2+=len(S)*p-2*sum(S)<sum(S)
    endpoints=[]
    for p in (7,9,13,15,19):
        k=(p-1)//3
        S=list(range(1,k+1));cycles=exact_feedback(p,S)
        assert cycles==k*(k+1)//2
        endpoints.append((p,k,cycles))
    print(dict(exhaustive_restricted=count,strict_dense_cases=dense,
      sampled_larger_restricted=samples,samples_using_minus_two=minus2,
      exact_dp_endpoints=endpoints,worst_sample=(str(worst[0]),worst[1])))

