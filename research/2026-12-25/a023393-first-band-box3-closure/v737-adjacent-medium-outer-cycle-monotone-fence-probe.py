# V737 rational endpoint test for continuous adjacent-medium monotone radius fence.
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


C735="14f4d5eaf038d8ba3eef00796b3153da820e52bcecac18710d198f5807cfba25"
C733="8b6cca80b8630830e764aa495663ec7cb2ff31a37a81c174a0cbda38c2af48e4"
LIMITS=(3108,3113)
TARGET={(4,4,0),(4,4,1),(12,0,0)}

def main():
    st=time.perf_counter();valid_pi()
    raw=Path(sys.argv[1]).read_bytes();assert sha256(raw).hexdigest()==SRC
    v=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    chart=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",v)]
    assert len(chart)==18
    inp=sys.stdin.buffer.read().split(b"\n",2);assert len(inp)==3
    inp=[inp[0]+b"\n",inp[1]+b"\n",inp[2]]
    assert [sha256(x).hexdigest() for x in inp]==[C730,C735,C733]
    C,P,R=map(json.loads,inp)
    assert P["stats"]=={"exact-point-excluded":36} and P["inputs"][0]==C730 and R["exit_code"]==0
    assert C["positiveParts"]==2 and C["remainingParts"]==19
    Q=3195;J=3013;H=3740
    outerDerivative=Fraction(1000*(O*O-Q*Q-S), 2*O*Q*Q)
    pairDerivative=Fraction(1000*(Q*Q-J*J+S), 2*J**3)
    qOuter=q(Q,O);qPair=max(q(x,y) for x,y in product((J,Q),repeat=2))
    assert outerDerivative>Fraction(1,10) and qOuter>Fraction(31,32)
    assert pairDerivative<Fraction(1,10) and qPair<Fraction(9,10)
    assert Fraction(1,16)>1-Fraction(31,32)**2 and Fraction(4,25)<1-Fraction(9,10)**2
    assert H*H+S<O*O and 3785**2+S<O*O and O-H<=2000
    observed=[]
    for w in C["rows"]:
        if w["box"]!=3:continue
        sh,side=w["mode"]
        m,s=chart[sh]
        assert s[2:4]==[2,3] and m[0]==6
        X,Y=m[2:4]
        assert X==4 and Y in (2,3)
        for p in w["parts"]:
            if p["closure"] is not None:continue
            key=(sh,side,p["k"]);assert key in TARGET and key not in [tuple(e["mode"]) for e in observed]
            L,U=p["lo"],p["hi"]
            assert J<=L[X]<=U[X]<=Q and J<=L[Y]<=U[Y]<=Q
            assert L[6]>=H and U[6]<=3785
            actualOrder=[6,7,m[1],8,9,X,10,Y,11,12,m[4],13]
            assert len(set(actualOrder))==12
            path=[X,Y,11,12,13,6,7,8,9]
            arcs=list(zip(path,path[1:]+path[:1]))
            assert sum(actualOrder.index(x)>actualOrder.index(y) for x,y in arcs)==1
            observed.append({"mode":key,"lo":L,"hi":U,"cycle":path})
    assert {tuple(r["mode"]) for r in observed}==TARGET
    Ticks=[]
    const=[2*tick(q(H,O)),4*tick(q(O,O))]
    for a in LIMITS:
        z=[tick(q(a,O)),tick(q(J,O)),tick(q(a,J))]+const
        Ticks.append([a,z,sum(z)-T])
    good=[a for a,_,m in Ticks if m>0]
    cut=min(good) if good else None
    print(json.dumps({"scope":"Continuous monotone adjacent-medium A-tail fence on three remaining box3 pieces only.",
      "sharperThresholdStrict":cut,"endpointEvidence":Ticks,"derivativeChecks":[str(outerDerivative),str(pairDerivative),str(qOuter),str(qPair)],
      "certifiedPieces":observed if cut is not None else [],"newWholeClosures":0,"elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
