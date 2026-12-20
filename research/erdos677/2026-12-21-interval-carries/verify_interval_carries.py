from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt,lcm,prod
from functools import lru_cache

def primes(k):
    return [p for p in range(2,k) if not any(p%i==0 for i in range(2,1+isqrt(p)))]

def direct(k,d,p,Q):
    qs=[]
    q=p
    while q<=Q:
        qs.append(q);q*=p
    def count(n):
        return sum((n+k)//q-n//q for q in qs)
    return Counter(count(n+d)-count(n) for n in range(Q))

def local(k,d,p):
    dd=Counter({(0,0,0,0):1})
    q=1
    while q*p<k:
        qnew=q*p
        c=int(k%qnew+d%qnew>=qnew)
        f=((k+d)//q%p,k//q%p,d//q%p)
        new=Counter()
        for (u,v,w,e),weight in dd.items():
            thresholds=tuple(p-fi-x for fi,x in zip(f,(u,v,w)))
            cuts=sorted(set((0,p,*thresholds)))
            for lo,hi in zip(cuts,cuts[1:]):
                t,g,h=(int(lo>=val) for val in thresholds)
                new[t,g,h,e+t+c-g-h]+=weight*(hi-lo)
        dd=new;q=qnew
    out=Counter()
    for (_,_,_,e),w in dd.items():out[e]+=w
    assert sum(out.values())==q and all(out[e]==out[-e] for e in out)
    return q,out

def rates(k,d):
    states=[[(p**max(e,0),p**max(-e,0)) for e in local(k,d,p)[1]] for p in primes(k)]
    for rr in product(*states):
        a=prod(t[0] for t in rr)
        b=prod(t[1] for t in rr)
        if a>b: yield (a,b)

@lru_cache(maxsize=131072)
def P(k,n):
    return prod(range(n+1,n+k+1))

def compare(k,d,n,a,b):
    return b*P(k,n+d)-a*P(k,n)

def checkgap(k,d):
    count=hit=0
    for a,b in rates(k,d):
        count+=1
        hi=k*d*a//(a-b)+1
        assert compare(k,d,hi,a,b)<0  # explicit paper upper bound
        lo=0
        while lo<hi:
            mid=(lo+hi)//2
            if compare(k,d,mid,a,b)>0:lo=mid+1
            else:hi=mid
        if compare(k,d,lo,a,b)==0:
            hit+=1
            assert lcm(*range(lo+1,lo+k+1))!=lcm(*range(lo+d+1,lo+d+k+1)),(k,d,lo)
    return count,hit

checks=0; cases=0; trials=0; rawhits=0
for k in range(5,29):
    for d in range(0,2*k+1):
        for p in primes(k):
            q,out=local(k,d,p)
            assert out==direct(k,d,p,q)
            checks+=1
    for d in range(k,2*k+1):
        a,b=checkgap(k,d)
        cases+=1;trials+=a;rawhits+=b
print("prime carry distributions",checks)
print("all-start fixed-gap certificates",cases,"positive-ratio trials",trials,"raw product hits (LCM unequal)",rawhits)
for k,d in [(7,8),(7,10),(7,17),(17,18),(28,29),(28,56)]:
    r=[Fraction(a,b) for a,b in rates(k,d)]
    print(k,d,len(r),min(r,default=None),max(r,default=None))
