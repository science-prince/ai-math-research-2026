# V750 independent V745 coupled outer fence replay, no new geometry/search.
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

def main():
    st=time.perf_counter();valid_pi()
    B=Path(sys.argv[1]).read_bytes();assert sha256(B).hexdigest()==SRC
    v=B.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    chart=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",v)]
    assert len(chart)==18
    f=sys.stdin.buffer.read().splitlines(keepends=True)
    assert len(f)==3 and [sha256(x).hexdigest() for x in f]==[C730,C737,C745]
    H,A,J=map(json.loads,f)
    assert H["remainingWhole"]==8 and A["sharperThresholdStrict"]==3108
    assert J["wholeModesClosed"]==0
    V={(r["mode"][0],r["mode"][1],w["k"]):w for r in H["rows"] if r["box"]==0
       for w in r["parts"] if w["closure"] is None}
    assert len(V)==16
    for R in J["verifiedModePieces"]:
        sh,s,k=R["mode"];row=V.pop((sh,s,k))
        m,Slo=chart[sh]
        assert m[0]==6 and Slo[1:]==R["occupiedSlots"]==[0,2,3,5]
        assert min(row["lo"][4:6])>=2613 and max(row["hi"][4:6])<=3195
        frame=[6]
        slots=dict(zip(Slo[1:],m[1:]))
        for i in range(7):
            frame.append(7+i)
            if i in slots:frame.append(slots[i])
        path=[i for i in frame if i>=4]
        assert path==R["actualR4R5OuterWalk"] and len(path)==10
        edges=list(zip(path,path[1:]+path[:1]))
        assert sum(frame.index(x)>frame.index(y) for x,y in edges)==1
        kinds=[tuple(sorted((0 if x==6 else 1 if x in (4,5) else 2,
                             0 if y==6 else 1 if y in (4,5) else 2))) for x,y in edges]
        assert kinds.count((0,2))==2 and kinds.count((1,2))==4 and kinds.count((2,2))==4
        if sh==12:
            assert m[2:4]==[4,2] and Slo[2:4]==[2,3] and R["extendedAAdjacentFence"]==3108
        else:assert R["extendedAAdjacentFence"] is None
    assert not V
    g,h,d=(tick(q(i,j)) for i,j in ((3195,O),(3740,O),(O,O)))
    Smax=Fraction(6026*g+91*(T-2*h-4*d),g)
    assert [g,h,d]==J["roots"] and Smax==Fraction(423966090,66421)<6384
    r4=[[r,4*tick(q(r,O))+2*h+4*d-T] for r in (3188,3190)]
    assert r4==J["r4TestMargins"]==[[3188,448],[3190,1788]]
    rlo=2613;rhi=3195
    c=Fraction(1000*(rhi*rhi-rlo*rlo+S),2*rlo*3013**2)
    assert c==Fraction(J["derivativeUpper"])<Fraction(4,25)
    assert rlo*rlo+S>rhi*rhi and q(rhi,O)>Fraction(31,32)
    hi=max(q(x,y) for x,y in product((rlo,rhi),repeat=2));assert hi==Fraction(J["maximumCapForMedia"])<Fraction(9,10)
    actual=[tick(q(3108,O)),tick(q(K,O)),tick(q(3108,K)),2*h,4*d]
    assert A["endpointEvidence"][0]==[3108,actual,263] and sum(actual)-T==263
    assert J["commonStrictR4"]==3188 and J["extendedStrictShape12R4"]==3108
    print(json.dumps({"verifiedBox0Pieces":16,"coupledRawCapExact":str(Smax),"closedRelaxation":6384,
       "actualStrictR4All":3188,"actualStrictR4Shape12":3108,"radiusEndpointMargins":[448,1788,263],
       "anyWholeClosure":False,"elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
