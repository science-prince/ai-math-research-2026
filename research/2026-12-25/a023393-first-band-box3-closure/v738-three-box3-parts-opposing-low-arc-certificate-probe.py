# V738 three exact endpoint groups for complete fixed box3 cut and two opposite low arcs.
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


C733="8b6cca80b8630830e764aa495663ec7cb2ff31a37a81c174a0cbda38c2af48e4"
C737="bb42af5cac89a27f5784acb0586b9e5fa19d59bce9ef6ea2ae5a190f91e9c426"
KNOT=3018
ACAP=3070
DCAP=3195
H=3740
KEYS={(4,4,0),(4,4,1),(12,0,0)}

def low_lower(lo,hi):
    V=low_corners(lo,hi)
    x=min(p*q for p,q in V);w=math.isqrt(x*Kroot*Kroot)
    assert w*w<=x*Kroot*Kroot<(w+1)**2 and w>0
    assert Fraction((hi[0]**2+hi[1]**2-S)*Kroot,2*w)<=1
    return V,w,x

def arc(L,U,ux,uy,V,w):
    assert 2613<=min(ux,uy)<=max(ux,uy)<=3195
    assert U[0]**2<=3*(ux**2-S) and U[1]**2<=3*(uy**2-S)
    assert max(ux-L[0],uy-L[1])<=2000 and min(ux,uy)>max(U[0],U[1])
    assert L[0]**2+ux*ux>=S and L[1]**2+uy*uy>=S
    W=[]
    for p,qv in V:
        g=Fraction((p+qv-S)*Kroot,2*w);assert 0<=g<=1
        v=[sqangle(p,ux),tick(q(ux,uy)),sqangle(qv,uy),tick(g)]
        W.append([p,qv,v,sum(v)-T])
    return {"caps":[ux,uy],"rows":W,"min":min(r[-1] for r in W)}

def main():
    start=time.perf_counter();valid_pi()
    B=Path(sys.argv[1]).read_bytes();assert sha256(B).hexdigest()==SRC
    u=B.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    chart=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in
           re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",u)]
    assert len(chart)==18
    inp=sys.stdin.buffer.read().split(b"\n",2);assert len(inp)==3
    inp=[inp[0]+b"\n",inp[1]+b"\n",inp[2]]
    assert [sha256(x).hexdigest() for x in inp]==[C730,C737,C733]
    old,Fence,oldCheck=map(json.loads,inp)
    assert oldCheck["exit_code"]==0 and Fence["sharperThresholdStrict"]==3108
    rail={(r["mode"][0],r["mode"][1],w["k"]):w for r in old["rows"] if r["box"]==3
            for w in r["parts"] if w["closure"] is None}
    assert set(rail)==KEYS
    Fe={tuple(x["mode"]):x for x in Fence["certifiedPieces"]};assert set(Fe)==KEYS
    assert 2613**2+S>3195**2
    L=[1200,1550];U=[1420,1700]
    V,w,pmin=low_lower(L,U)
    right=arc(L,U,KNOT,DCAP,V,w);left=arc(L,U,ACAP,ACAP,V,w)
    ou=[tick(q(ACAP,O)),tick(q(KNOT,O)),tick(q(ACAP,KNOT)),2*tick(q(H,O)),4*tick(q(O,O))]
    om=sum(ou)-T
    checked=[]
    for (sh,g,k),d in rail.items():
        l,h=d["lo"],d["hi"];f=Fe[(sh,g,k)]
        assert [l,h]==[f["lo"],f["hi"]] and l[:2]==L and h[:2]==U
        A,Slo=chart[sh];v,c,a,b,d=A
        assert v==6 and (Slo[2],Slo[3])==(2,3) and a==4 and 2<=b<a and 2<=c<a and d==5
        assert h[d]==DCAP and l[6]>=H and 3013<=l[a]<=h[a]<=3195 and 3013<=l[b]<=h[b]<=3195
        phase=[6,1,c,a,0,b,d] if g==0 else [6,c,a,0,b,d,1]
        for w1 in ([0,b,d,1],[1,c,a,0]):
            assert sum(phase.index(i)>phase.index(j) for i,j in zip(w1,w1[1:]+w1[:1]))==1
        assert f["cycle"]==[a,b,11,12,13,6,7,8,9]
        checked.append({"mode":[sh,g,k],"rightCycle":[0,b,d,1],"leftCycle":[1,c,a,0],"outerCycle":f["cycle"]})
    go=right["min"]>0 and left["min"]>0 and om>0
    print(json.dumps({"scope":"One fixed B knot on final three box3 parts only; no recursive choice. Distinguish actual verdict.",
      "right":right,"left":left,"outerTicks":ou,"outerMarginTicks":om,"bKnot":KNOT,"forcedACap":ACAP,
      "lowProductSquareMin":pmin,"scaledProductRootLo":w,"exactPrior":[C730,C737,C733],
      "threeCheckedPieces":checked,"allThreePartsClosed":go,"remainingFirstBandParts":16 if go else 19,
      "remainingFirstBandModes":6 if go else 8,"elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))
if __name__=="__main__":
    main()
