# V733 exact replay of the two V730 four-ray low-arc certificates and common rectangle.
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

def gates(L,U,x,y):
    assert U[0]**2+U[1]**2-S<=2*L[0]*L[1]
    for i,j in ((0,x),(1,y),(x,y)):
        assert 2*10**3>=max(U[i]-L[j],U[j]-L[i]) and L[i]**2+L[j]**2>=S
        if i<2:assert U[i]**2<=3*(L[j]**2-S)
    assert U[x]<L[y]

def score(low,x,y,L):
    P,Q=low
    z=Fraction(P+Q-S,2*L[0]*L[1]);assert 0<=z<=1
    return sqangle(P,x)+tick(q(x,y))+sqangle(Q,y)+tick(z)-T

def main():
    st=time.perf_counter();valid_pi()
    raw=Path(sys.argv[1]).read_bytes();assert sha256(raw).hexdigest()==SRC
    v=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    chart=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",v)]
    assert len(chart)==18
    docs=sys.stdin.buffer.read().splitlines(keepends=True)
    assert len(docs)==2 and [sha256(x).hexdigest() for x in docs]==[C722,C730]
    A,B=map(json.loads,docs)
    assert A["sourceBasis"]==SRC and B["inputs"][0]==C722 and B["inputs"][-1]==SRC
    prior={(w["box"],*w["mode"],u["k"]):u for w in A["rows"] for u in w["parts"] if u["closure"] is None}
    assert len(prior)==21 and B["positiveParts"]==2 and B["remainingParts"]==19 and B["wholeNew"]==0
    count=0;V=[]
    for m in B["rows"]:
        root,sh,g=m["box"],*m["mode"]
        for r in m["parts"]:
            key=(root,sh,g,r["k"]);p=prior.pop(key)
            assert [p["lo"],p["hi"]]==[r["lo"],r["hi"]]
            if r["closure"] is None:
                assert key not in TGT
                continue
            x,margin=TGT[key];y=5; a,b,c,d=chart[sh][0][1:]
            assert d==y and c==x and g in (0,4)
            phase=[6,1,a,b,0,c,d] if g==0 else [6,a,b,0,c,d,1]
            cyc=[0,x,y,1]
            E=list(zip(cyc,cyc[1:]+cyc[:1]))
            assert sum(phase.index(i)>phase.index(j) for i,j in E)==1
            Z=r["closure"]
            assert Z["kind"]=="single" and Z["recipes"]==[[cyc,[]]] and Z["weights"]==[1]
            L,U=r["lo"],r["hi"];gates(L,U,x,y)
            Lo=low_corners(L,U);Hi=media_corners(L,U)
            scorelist=[score(lo,h[x-2],h[y-2],L) for lo,H,h in product(Lo,(L[6],U[6]),Hi)]
            assert [scorelist]==Z["scores"] and min(scorelist)==Z["minimumTicks"]==margin>0
            V.append([root,sh,g,r["k"],len(scorelist),margin]);count+=len(scorelist)
    assert not prior and len(V)==2 and count==490
    # One enlarged two-medium rectangle proves both cycles: no assumption on the two omitted media or H.
    L=[1200,1550,2613,2613,2613,3113,3740]
    U=[1420,1700,3013,3013,3013,3195,3785]
    gates(L,U,2,5)
    shared=[score(lo,x,y,L) for lo,x,y in product(low_corners(L,U),(L[2],U[2]),(L[5],U[5]))]
    assert len(shared)==20 and min(shared)==2521
    print(json.dumps({"verifiedPartProofs":V,"matchingRecordedScores":count,"commonContinuousRectangle":
      {"smallerMedium":[2613,3013],"largerMedium":[3113,3195],"vertices":len(shared),"minimumTicks":min(shared)},
      "remainingParts":19,"remainingWholeModes":8,"elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
