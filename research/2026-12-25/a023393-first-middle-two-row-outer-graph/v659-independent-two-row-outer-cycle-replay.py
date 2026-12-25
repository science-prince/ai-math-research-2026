# Independent V656 certificate check: validates arcs and exact signs, never runs graph search.
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import hashlib
import itertools
import json
import re
import sys
import time

CERT_SHA="45e409b14fc198f8280aa692791bcb874749595e75c3ce7db906e59ca157ca47"
SRC_SHA="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
T=1000000
PI_UP=F(3141592654,10**9)
LAYOUTS={(l,g) for l in range(18) for g in (0,4)}

def sumatan(x,n):
    return sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n)),F(0))

def pi_check():
    x,y=F(1,5),F(1,239)
    a=sorted((sumatan(x,9),sumatan(x,10)))
    b=sorted((sumatan(y,4),sumatan(y,5)))
    u=2*x/(1-x*x);v=2*u/(1-u*u)
    assert (v-y)/(1+v*y)==1 and 4*x<1
    return 3<16*a[0]-4*b[1]<16*a[1]-4*b[0]<PI_UP<4

def q(a,b):
    x,y=F(a,1000),F(b,1000)
    return (x/y+y/x)/2-2/(x*y)

def qc(i,j,lo,hi):
    a,b=sorted((i,j))
    return max(q(lo[a],hi[b]),q(hi[a],hi[b]))

def cert_tick(angle,cap):
    assert 0<=angle<=T//2
    if angle==0 or cap<=0:
        return True
    x=F(angle,T)*PI_UP
    coslower=sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(4)),F(0))
    return cap<=coslower

def shapes(raw):
    p=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    arr=[]
    for m,s in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",p):
        h,*a=tuple(map(int,m.split(","))); zero,*b=tuple(map(int,s.split(",")))
        assert h==6 and zero==0 and sorted(a)==[2,3,4,5]
        assert tuple(b) in {(0,1,3,5),(0,2,3,5),(0,2,4,5)}
        arr.append((a,b))
    assert len(arr)==18
    return arr

def ordered(a,b,ms,slots,b_side):
    if {a,b}&{0,1}:
        assert a<7 and b<7
        inn={6:0,0:5,1:1 if b_side==0 else 9,**{m:2+2*i for i,m in enumerate(ms)}}
        return inn[a]<inn[b]
    rank={6:0,**{i:2*(i-7)+1 for i in range(7,14)},**{m:2*k+2 for m,k in zip(ms,slots)}}
    return rank[a]<rank[b]

def main():
    start=time.perf_counter()
    cert=sys.stdin.buffer.read(); src=Path(sys.argv[1]).read_bytes()
    assert len(cert)==23300 and hashlib.sha256(cert).hexdigest()==CERT_SHA
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SRC_SHA
    assert pi_check()
    d=json.loads(cert)
    assert d["version"]=="V656" and d["basisProofSourceSha"]==SRC_SHA and d["phaseScale"]==T
    assert d["lowAddresses"]==[[2,0],[2,4]]
    cs=shapes(src); expected=set()
    for k,(hl,hH,r2H,r3H,r5H) in enumerate(((3740,3785,3034,3107,3195),(3785,3793,3031,3090,3183))):
        for (a,A),(b,B) in itertools.product(((1000,1200),(1200,1420)),((1414,1550),(1550,1700),(1700,1850))):
            expected.add((k,(a,b,2193,2635,2828,3113,hl),(A,B,r2H,r3H,r5H,r5H,hH)))
    cells=d["finiteData"]
    seen={(x["band"],tuple(x["lo"]),tuple(x["hi"])) for x in cells}
    assert len(cells)==len(seen)==len(expected)==12 and seen==expected
    counts=[{"band":k,"boxes":6,"cycleClosed":0,"radiallyClosed":0,"survivors":0} for k in range(2)]
    minmargin=T; arcs=0
    for row in cells:
        b=row["band"];lo=row["lo"]+[5013]*7;hi=row["hi"]+[5013]*7
        if "radial" in row:
            i,j,qtext=row["radial"]
            assert i!=j and 0<=i<14 and 0<=j<14 and qc(i,j,lo,hi)==F(qtext)<0
            assert not row["survivors"] and not row["witnesses"] and row["closed"]==36
            counts[b]["radiallyClosed"]+=36
            continue
        seen_layout=set()
        for index,g,cycle,weights,margin in row["witnesses"]:
            assert (index,g) in LAYOUTS-seen_layout
            seen_layout.add((index,g))
            assert 2<=len(cycle)==len(weights)==len(set(cycle))<=14 and all(0<=x<14 for x in cycle)
            mid,slot=cs[index]
            for i,a in enumerate(cycle):
                j=cycle[(i+1)%len(cycle)]; w=weights[i]
                angle=w if ordered(a,j,mid,slot,g) else w+T
                assert cert_tick(angle,qc(a,j,lo,hi))
                arcs+=1
            assert margin==sum(weights)>0
            minmargin=min(minmargin,margin)
        m=len(seen_layout)
        assert row["closed"]==m
        remaining={tuple(x) for x in row["survivors"]}
        assert len(remaining)==len(row["survivors"]) and remaining==LAYOUTS-seen_layout
        counts[b]["cycleClosed"]+=m
        counts[b]["survivors"]+=len(remaining)
    assert d["counts"]==counts
    assert minmargin==d["minimumCycleMarginTicks"]==201
    print(json.dumps({"certificateSha256":CERT_SHA,"counts":counts,"positiveCycleEdgesChecked":arcs,
      "minimumCycleMarginTicks":minmargin,"elapsedSeconds":round(time.perf_counter()-start,6),
      "scope":"Exclusions independently replayed from given witnesses; remaining dispositions not solutions; no Lean/official verdict."},sort_keys=True))

if __name__=="__main__":
    main()
