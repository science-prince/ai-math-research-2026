# V719: replay exactly the four strongest first-band V716 fences, without optimizers.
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

def end_score(L,U,ax):
    global SAMPLES
    a,z=L[ax],U[ax];b,c=L[1],U[1]
    assert 2000<a<=z and 0<b<=c<=a and z-b<=2000 and a*a+b*b>=4_000_000
    X=sorted({a,z}|({K} if a<=K<=z else set()))
    S=sorted(set([b,c]))
    out=[[x,y,tick(q(x,O))+tick(q(x,y))] for x,y in product(X,S)]
    SAMPLES+=len(out)
    return [min(a[2] for a in out),out]

def main():
    started=time.perf_counter();valid_pi()
    raw=Path(sys.argv[1]).read_bytes()
    assert sha256(raw).hexdigest()==SRC
    clip=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    shapes=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in
            re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",clip)]
    assert len(shapes)==18
    e=sys.stdin.buffer.read().splitlines(keepends=True)
    assert len(e)==2 and sha256(e[0]).hexdigest()==CERT and sha256(e[1]).hexdigest()==PRIOR
    D,R=map(json.loads,e);assert D["basisSHA"]==R["sourceBasis"]==SRC and D["priorSHA"]==PRIOR
    old=[r for r in R["proof"] if r["band"]==0]
    assert len(old)==4 and sum(len(x["residual"]) for x in old)==25
    got={}
    for e in D["positive"]:
        k=(tuple(e["mode"]),tuple(e["rule"]))
        if k not in TARGET:continue
        assert k not in got and e["form"]=="through-b"
        ((sh,g),(d,axis,n))=k
        rows=[r for r in old if r["lo"]==e["baseLo"] and r["hi"]==e["baseHi"]]
        assert len(rows)==1 and [sh,g] in [a[:2] for a in rows[0]["residual"]]
        L0,U0=rows[0]["lo"],rows[0]["hi"]
        L,U=L0[:],U0[:];assert L0[axis]<n<U0[axis]
        if d=="end_lower_strict":U[axis]=n
        else:
            assert d=="end_upper_strict"
            L[axis]=n
        assert [L,U]==[e["lo"],e["hi"]]
        h,c,a,b,z=shapes[sh][0]; flag,first,second,third,last=shapes[sh][1]
        assert h==6 and first==0 and last==5 and axis in (c,z)
        cyc=[c,8,9,10,11,12,z,1]
        assert cyc==e["cycle"] and len(set(cyc))==len(cyc)
        assert c in (2,4) and z==5
        backbone=[6,7,c,8,9,10,11,12,z,13]
        assert all(backbone.index(x)<backbone.index(y) for x,y in zip(cyc[:-2],cyc[1:-1]))
        inner=[6,1,c,a,0,b,z] if g==0 else [6,c,a,0,b,z,1]
        wraps=sum(inner.index(x)>inner.index(y) for x,y in ((z,1),(1,c)))
        assert wraps==1
        left=end_score(L,U,c);right=end_score(L,U,z);dlo=4*tick(q(O,O))
        assert [left,right]==e["endpointTables"] and e["constants"]==[dlo,0,0]
        score=left[0]+right[0]+dlo-T
        assert score==TARGET[k]==e["scoreTicks"]>0
        got[k]={"mode":[sh,g],"excludedClosedTail":[d,axis,n],"signedWraps":wraps,"scoreTicks":score}
    assert set(got)==set(TARGET)
    print(json.dumps({"verifiedStrongestFences":list(got.values()),"exactEndpointCalculations":SAMPLES,"newWholeClosures":0,
       "provenance":[CERT,PRIOR,SRC],"elapsedSeconds":round(time.perf_counter()-started,6)},sort_keys=True))
if __name__=="__main__":
    main()
