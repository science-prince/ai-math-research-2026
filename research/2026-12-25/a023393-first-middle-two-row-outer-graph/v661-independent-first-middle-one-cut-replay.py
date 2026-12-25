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


from math import isqrt

V660_SHA="70f6328bf54a273a05e5011e995e7154c968b752716bffe815af1b5d182da2f2"
V660_SOURCE="079210ef4751047abf70f9e6e69f40fc5894c79d35b5a5a2f68b940b22dbc7c2"

def shrink(oldL,oldU):
    assert len(oldL)==len(oldU)==7
    U=[min(oldU[j:]) for j in range(7)]
    rails=list(oldL)
    for i,j in ((0,1),(1,0)):
        k=max(0,4_000_000-U[j]**2)
        f=isqrt(k)
        assert f*f<=k<(f+1)**2
        rails[i]=max(rails[i],f)
    L=[max(rails[:j+1]) for j in range(7)]
    return L,U

def verify_cell(cell,L,U,modes,charts,stats):
    L,U=shrink(L,U)
    assert cell["lo"]==L and cell["hi"]==U
    low=[j for j in range(7) if L[j]>U[j]]
    survivors={tuple(m) for m in cell["survivors"]}
    assert survivors<=modes and len(survivors)==len(cell["survivors"])
    if low:
        assert cell["closedOrdered"]==low and "closedRadial" not in cell
        assert not cell["survivors"] and not cell["witnesses"]
        stats["orderedDomains"]+=1
        return set()
    assert "closedOrdered" not in cell
    L=L+[5013]*7
    U=U+[5013]*7
    if "closedRadial" in cell:
        i,j,s=cell["closedRadial"]
        assert 0<=i<j<14 and qc(i,j,L,U)==F(s)<0
        assert not survivors and not cell["witnesses"]
        stats["radialDomains"]+=1
        return set()
    excluded=set()
    for m,g,cy,ws,num in cell["witnesses"]:
        assert (m,g) in modes-excluded
        excluded.add((m,g))
        assert 2<=len(cy)==len(ws)==len(set(cy))<=14
        assert all(0<=j<14 for j in cy)
        for i,j,w in zip(cy,cy[1:]+cy[:1],ws):
            angle=w+(0 if ordered(i,j,*charts[m],g) else T)
            assert cert_tick(angle,qc(i,j,L,U))
            stats["edgeChecks"]+=1
        assert num==sum(ws)>0
        stats["cycleWitnesses"]+=1
        stats["minimumMargin"]=min(stats["minimumMargin"],num)
    assert not (survivors&excluded) and survivors|excluded==modes
    return survivors

def main():
    start=time.perf_counter()
    p,q=sys.stdin.buffer.readlines()
    raw=Path(sys.argv[1]).read_bytes()
    assert len(p)==23300 and hashlib.sha256(p).hexdigest()==CERT_SHA
    assert len(q)==14489 and hashlib.sha256(q).hexdigest()==V660_SHA
    assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SRC_SHA
    assert pi_check()
    p,q=json.loads(p),json.loads(q)
    assert p["version"]=="V656" and q["version"]=="V660"
    assert q["sourceSHA256"]==V660_SOURCE and q["sourceBasis"]==SRC_SHA and q["priorCertificateSha256"]==CERT_SHA
    parent={(r["band"],tuple(r["lo"]),tuple(r["hi"])):{tuple(m) for m in r["survivors"]}
            for r in p["finiteData"] if r["survivors"]}
    assert len(parent)==8 and sum(map(len,parent.values()))==94
    charts=shapes(raw)
    counts=[{k:0 for k in ("roots","inputModes","remainingBranches","remainingBranchModes","originalModesStillUnresolved")} for _ in range(2)]
    stats={"edgeChecks":0,"cycleWitnesses":0,"minimumMargin":T,"orderedDomains":0,"radialDomains":0}
    for row in q["newProofRows"]:
        b,L,U=row["band"],row["inputLo"],row["inputHi"]
        modes=parent.pop((b,tuple(L),tuple(U)))
        assert row["inputModes"]==len(modes)>0
        I=row["baselineNormalization"]; rem=verify_cell(I,L,U,modes,charts,stats)
        step=row["best"]; branches=[]
        if step is not None:
            a,m=step["axis"],step["cut"]
            x,y=I["lo"],I["hi"]
            assert 0<=a<7 and x[a]<m<y[a] and m==(x[a]+y[a])//2
            lhi=y[:];lhi[a]=m
            rlo=x[:];rlo[a]=m
            branches=[verify_cell(step["left"],x,lhi,rem,charts,stats),verify_cell(step["right"],rlo,y,rem,charts,stats)]
        elif rem:
            assert max(v-u for u,v in zip(I["lo"],I["hi"]))<2
            branches=[rem]
        distinct=set().union(*branches)
        pending=sum(bool(s) for s in branches)
        modes_with_multiplicity=sum(map(len,branches))
        assert row["pendingLeaves"]==pending and row["pendingModeLeaves"]==modes_with_multiplicity
        assert row["stillGloballyUnresolved"]==len(distinct)
        for key,value in (("roots",1),("inputModes",len(modes)),("remainingBranches",pending),
             ("remainingBranchModes",modes_with_multiplicity),("originalModesStillUnresolved",len(distinct))):
            counts[b][key]+=value
    assert not parent
    assert [{"band":b,**r} for b,r in enumerate(counts)]==q["counts"]
    assert [sum(d[k] for d in counts) for k in ("inputModes","remainingBranches","remainingBranchModes","originalModesStillUnresolved")]==[94,9,61,59]
    print(json.dumps({"scope":"Exact arithmetic verification of selected closed partition and exclusions only; no graph search, recurrence or Lean check.",
       "counts":q["counts"],"statistics":stats,"priorCertificateSha256":CERT_SHA,"newCertificateSha256":V660_SHA,
       "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
