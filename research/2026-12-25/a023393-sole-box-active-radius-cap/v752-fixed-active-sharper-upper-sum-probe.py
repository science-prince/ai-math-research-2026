# V752 two fixed extreme endpoints for a genuinely active box0 sum budget.
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json,math,re,sys,time

CERT="da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14"
SRC="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
PRIOR="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
O=5013; T=1_000_000; P=Fraction(3141592654,10**9); K=3013
TARGET={((1,4),("end_lower_strict",2,2750)):4861,((4,4),("end_lower_strict",2,2750)):4861,
        ((14,0),("end_upper_strict",4,3050)):2108,((17,0),("end_upper_strict",4,3050)):2108}
SAMPLES=0

def q(x,y):
    return Fraction(x*x+y*y-4_000_000,2*x*y)

def lc(k):
    x=P*k/T
    return sum(Fraction((-1)**j,math.factorial(2*j))*x**(2*j) for j in range(8))

def tick(c):
    assert c>=0
    if c>=1:return 0
    if c==0:return 500000
    lo,hi=0,500001
    while lo+1<hi:
        m=(lo+hi)//2
        if lc(m)>=c:lo=m
        else:hi=m
    assert lc(lo)>=c
    return lo

def valid_pi():
    def at(k,n):
        return sum(Fraction((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n))
    x=Fraction(1,5);y=Fraction(1,239)
    d=2*x/(1-x*x)
    e=2*d/(1-d*d)
    assert (e-y)/(1+e*y)==1 and 0<4*x<1
    assert 3<16*at(5,10)-4*at(239,5)<16*at(5,9)-4*at(239,4)<P<4

C720="06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175"
C719="83a1edbb593be1faf4649b8b8cd49976fd06e60c30b82af34e73ef8fb6c036de"
wins={(1,(14,0)):27571,(1,(17,0)):27429,(2,(4,0)):1612,
      (3,(14,0)):1117,(3,(14,4)):1117,(3,(17,0)):1117}
S=4*10**6; Kroot=10**6
from functools import lru_cache
tick=lru_cache(None)(tick)

def low_corners(lo,hi):
    x=[lo[0]**2,hi[0]**2];y=[lo[1]**2,hi[1]**2]
    assert 0<x[0]<=x[1]<y[0]<=y[1]
    v={(a,b) for a,b in product(x,y) if a+b>=S}
    v|={(a,S-a) for a in x if y[0]<=S-a<=y[1]}
    v|={(S-b,b) for b in y if x[0]<=S-b<=x[1]}
    assert 1<=len(v)<=5
    return sorted(v)

def media_corners(lo,hi):
    E=sorted({n for i in (2,3,4,5) for n in (lo[i],hi[i])})
    A=[[x for x in E if lo[i]<=x<=hi[i]] for i in (2,3,4,5)]
    v=[z for z in product(*A) if z[0]<=z[1]<=z[2]<=z[3]]
    assert 1<=len(v)<=54
    return v


C722="178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81"
C730="dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d"
TGT={(3,4,4,2):(3,2521),(3,12,0,1):(2,2521)}

def sqangle(P,R):
    t=math.isqrt(P*Kroot*Kroot)
    assert 0<t and t*t<=P*Kroot*Kroot<(t+1)**2
    return tick(Fraction((P+R*R-S)*Kroot,2*t*R))


C737="bb42af5cac89a27f5784acb0586b9e5fa19d59bce9ef6ea2ae5a190f91e9c426"
C745="936c5f35df494c173bb8e049dceb98b5cccb66cf2974c416156772fac8cf9e91"


TARGET=(6375,6376)
def main():
    st=time.perf_counter();valid_pi()
    d=sys.stdin.buffer.read();assert sha256(d).hexdigest()==C745
    C=json.loads(d)
    assert C["commonStrictR4"]==3188 and C["extendedStrictShape12R4"]==3108
    assert len(C["verifiedModePieces"])==16 and C["wholeModesClosed"]==0
    h=tick(q(3740,O));g=tick(q(3195,O));v=tick(q(O,O))
    assert [g,h,v]==C["roots"]==[66421,114006,127851]
    assert 3195**2+S<O**2 and 3740**2+S<O**2
    rows=[]
    for s in TARGET:
        a=s-3195
        assert K<=a and 2*a<=s<=2*3195
        b=tick(q(a,O));qsum=2*(b+g+h)+4*v-T
        rows.append({"sum":s,"extremePair":[a,3195],"ticks":[b,g,h,v],"margin":qsum})
    qmin=min((x["sum"] for x in rows if x["margin"]>0),default=None)
    oddSafe=6376 if qmin is not None else None
    if oddSafe is not None:assert oddSafe%2==0 and oddSafe<3188+3195
    print(json.dumps({"scope":"One analytical raw sum cap from two fixed extreme endpoints, no mode closures.",
       "strictSumCap":qmin,"evenClosedCap":oddSafe,"endpointRows":rows,"sourceBudget":C745,
       "elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
