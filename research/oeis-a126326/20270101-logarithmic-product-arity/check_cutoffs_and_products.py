"""Arithmetic audits for product-count bound and exact bounded-tail-factor exclusion."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import permutations
from math import gcd,prod
from os import environ

SEED=[1,2,5,9,13,31,35,92,118,280,516,752,1618,1968,5090,6594]
K=[66+9*r+(349+76*r)*(6**r-1)//5 for r in range(5)]
MAX_R = int(environ.get('A126326_MAX_FACTORS','4'))
assert 1<=MAX_R<=4
FIRST = lambda r:349+76*r

def T(v):
    e,h,d=v
    return 2*e+2*h-d,2*e,h

def candidates(k):
    out=[]
    st=(6594,3936,1504)
    for _ in range(k+1):
        e,h,d=st
        out += [2*e+h-d,2*e+2*h-d]
        st=T(st)
    return out

def mul(a,b):
    p=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    for i in (4,3):
        x=p[i];p[i-1]+=2*x;p[i-2]+=4*x;p[i-3]-=2*x
    return tuple(p[:3])

def norm(a):
    m=[mul(a,tuple(int(j==i) for j in range(3))) for i in range(3)]
    return sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*
               prod(m[i][p[i]] for i in range(3)) for p in permutations(range(3)))

def interval_add(a,b):return (a[0]+b[0],a[1]+b[1])
def interval_mul(a,b):
    z=[i*j for i in a for j in b]
    return min(z),max(z)
def eval_poly(p,t):
    z=(Q(0),Q(0))
    for c in reversed(p):
        z=interval_add(interval_mul(z,t),(c,c))
    return z
def interval_div(a,b):
    assert not b[0]<=0<=b[1]
    return interval_mul(a,(1/b[1],1/b[0]))

def verify_constants():
    V=(-4,-4,3)
    f=(2,-4,-2,1)
    assert norm((0,1,0))==-2 and norm(V)==-564
    assert all(sum(c*r**i for i,c in enumerate(f)) for r in (-2,-1,1,2))
    values=candidates(2)
    U=[]
    for a,b,c in [values[::2],values[1::2]]:
        U.append((c-2*b-4*a,b-2*a,a))
    assert [norm(u) for u in U]==[-604342208,604342208]
    assert [Q(norm(u),norm(V)) for u in U]==[Q(151085552,141),Q(-151085552,141)]
    assert gcd(9442847,2*141)==1
    for i,t in enumerate([(-1515,-1514),(428,429),(3086,3087)]):
        z=tuple(Q(j,1000) for j in t)
        assert eval_poly(f,(z[0],z[0]))[0]*eval_poly(f,(z[1],z[1]))[0]<0
        for u in U:
            a,b=interval_div(eval_poly(u,z),eval_poly(V,z))
            assert (-1000<a<b<1000) if i!=2 else (15000<a<b<21000)
    assert Q(1515,3086)<Q(1,2) and Q(429,3086)<Q(1,2)
    assert Q(3086,1000)**9>24000 and Q(3087,1000)**3<32
    assert prod(SEED)<Q(3086,1000)**66 and 9*42000<2**19 and 564*10**6<2**30
    assert Q(309,100)**7 < 6000 and Q(308,100)**76 > 48000*prod(SEED)
    assert K==[66,500,3591,24904,169229]
    print("constant audit: norm, three root intervals, exact inequality cutoffs verified")

def run():
    verify_constants()
    seedprods={1}
    for x in SEED:seedprods |= {x*y for y in seedprods}
    P=max(seedprods)
    prefix=candidates(min(K[MAX_R],8192))
    initial=[prefix[:6:2],prefix[1:6:2]]
    pw=[(0,1,0)]
    for _ in range(K[MAX_R].bit_length()-1):pw.append(mul(pw[-1],pw[-1]))
    @lru_cache(maxsize=384)
    def on_demand(k):
        d=(1,0,0)
        for j,a in enumerate(pw):
            if k>>j&1:d=mul(d,a)
        return tuple(sum(x*y for x,y in zip(d,a)) for a in initial)
    def value(i):
        return prefix[i] if i<len(prefix) else on_demand(i//2)[i%2]
    for k in (0,1,2,3,7,19,411,8192):
        if 2*k+1<len(prefix):assert on_demand(k)==tuple(prefix[2*k:2*k+2])
    assert all(x not in seedprods for x in prefix[:2*(K[0]+1)])
    print("bounded memory, index ceiling:",K[MAX_R],"prefix pairs:",len(prefix)//2,flush=True)

    lag={}
    for r in range(1,MAX_R+1):
        lo=next(d for d in range(120) if Q(309,100)**d>=Q(12000**r,24000))
        hi=next(d for d in range(120) if Q(308,100)**d>Q(P*24000**r,12000))-1
        lag[r]=lo,hi
    assert lag[1]==(0,66)
    if MAX_R>=2:assert lag[2]==(8,75)
    modstates=0
    raw=0
    eligible=[0]*(MAX_R+1)
    attempts=[0]*(MAX_R+1)
    divides=[0]*(MAX_R+1)

    def tails(total,target,q,prev,S,j):
        rem=total-j
        k=target//2
        d0,d1=lag[total]
        if rem==0:
            assert q not in seedprods,(total,target,prev,S,q)
            return
        i0=0 if rem>1 else k-S-d1
        i1=min(FIRST(total)-31*j+5*S,(k-S-d0)//rem)
        lo=max(prev+1,2*i0)
        hi=min(target,2*(i1+1))
        for i in range(max(0,lo),hi):
            f=value(i)
            if f>q or rem==1 and f*P<q:continue
            attempts[total]+=1
            a,b=divmod(q,f)
            if b==0:
                divides[total]+=1
                tails(total,target,a,i,S+i//2,j+1)

    for first in range(2*(FIRST(MAX_R)+1)):
        i=first//2;f=value(first)
        e,h,d=(x%f for x in (6594,3936,1504))
        for k in range(K[MAX_R]+1):
            x=(e<<1)+h-d
            if x>=f:
                x-=f
                if x>=f:x-=f
            elif x<0:x+=f
            y=x+h
            if y>=f:y-=f
            twice=e<<1
            if twice>=f:twice-=f
            e,h,d=y,twice,h
            if x and y:continue
            for τ,z in enumerate((x,y)):
                target=2*k+τ
                if z or target<=first:continue
                raw+=1
                q,v=divmod(value(target),f)
                assert v==0
                for r in range(1,MAX_R+1):
                    if k>K[r] or i>FIRST(r) or k<r*i+lag[r][0]:continue
                    if r==1 and k-i>lag[r][1]:continue
                    eligible[r]+=1
                    tails(r,target,q,first,i,1)
        modstates+=K[MAX_R]+1
    print("seed subset products (incl 1):",len(seedprods))
    print("pair-index ceilings:",K,"differences by factor count:",lag)
    print("modular recurrence states:",modstates,"raw first exact divisions:",raw)
    print("eligible first divisions:",eligible[1:],"more candidates:",attempts[1:],
          "more exact divisions:",divides[1:])
    print(f"no product with <= {MAX_R} nonseed factors; Python EXIT0")

if __name__=="__main__":run()
