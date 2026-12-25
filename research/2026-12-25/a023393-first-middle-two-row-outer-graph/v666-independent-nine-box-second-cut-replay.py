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


V662_SHA="41af098214586e7de84fa821600b59c27ee72d5d7115f488b966d790aa2a4ae0"
V662_SOURCE="b67faee344e1b5a90599e247c29b3a057d560c8422a13e984e52acbe2e5b3f17"

def key(b,L,U,leg):
    return b,tuple(L),tuple(U),leg

def main():
    t=time.perf_counter()
    old,new=sys.stdin.buffer.readlines()
    assert len(old)==14489 and hashlib.sha256(old).hexdigest()==V660_SHA
    assert len(new)==13975 and hashlib.sha256(new).hexdigest()==V662_SHA
    raw=Path(sys.argv[1]).read_bytes()
    assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SRC_SHA
    assert pi_check()
    p,q=json.loads(old),json.loads(new)
    assert p["version"]=="V660" and q["version"]=="V662"
    assert q["sourceSha256"]==V662_SOURCE and q["sourceBasis"]==SRC_SHA and q["priorCertificateSha256"]==V660_SHA
    prev={key(x["band"],x["inputLo"],x["inputHi"],leg):x["best"][leg]
          for x in p["newProofRows"] if x["best"] is not None
          for leg in ("left","right") if x["best"][leg]["survivors"]}
    assert len(prev)==9 and sum(len(z["survivors"]) for z in prev.values())==61
    C=shapes(raw)
    stats={"edgeChecks":0,"cycleWitnesses":0,"minimumMargin":T,"orderedDomains":0,"radialDomains":0}
    counts=[{k:0 for k in ("inputBranches","inputBranchModes","remainingBranches",
                             "remainingBranchModes","originalModesStillUnresolved")} for _ in range(2)]
    rem_orig=[set(),set()]
    for row in q["proofRows"]:
        b,L,U,leg=row["band"],row["ancestorLo"],row["ancestorHi"],row["priorLeg"]
        k=key(b,L,U,leg); z=prev.pop(k)
        lo,hi=row["inputLo"],row["inputHi"]
        assert (lo,hi)==(z["lo"],z["hi"])
        modes={tuple(m) for m in z["survivors"]}
        assert row["inputModes"]==len(modes)
        A=row["baselineNormalization"]
        todo=verify_cell(A,lo,hi,modes,C,stats)
        split=row["best"]
        if split is None:
            branches=[todo]
        else:
            ax,cut=split["axis"],split["cut"]
            x,y=A["lo"],A["hi"]
            assert 0<=ax<7 and x[ax]<cut<y[ax] and cut==(x[ax]+y[ax])//2
            lhi=y[:];lhi[ax]=cut
            rlo=x[:];rlo[ax]=cut
            branches=[verify_cell(split["left"],x,lhi,todo,C,stats),
                      verify_cell(split["right"],rlo,y,todo,C,stats)]
        pending=sum(bool(x) for x in branches)
        retained=sum(map(len,branches))
        assert row["pendingLeaves"]==pending and row["pendingModeLeaves"]==retained
        dedup=set().union(*branches)
        assert set(map(tuple,row["retainedModes"]))==dedup and len(row["retainedModes"])==len(dedup)
        rem_orig[b].update((tuple(L),tuple(U),*m) for m in dedup)
        for field,amount in (("inputBranches",1),("inputBranchModes",len(modes)),
              ("remainingBranches",pending),("remainingBranchModes",retained)):
            counts[b][field]+=amount
    assert not prev
    for b in range(2):
        counts[b]["originalModesStillUnresolved"]=len(rem_orig[b])
    assert [{"band":i,**c} for i,c in enumerate(counts)]==q["counts"]
    assert [sum(c[k] for c in counts) for k in ("inputBranchModes","remainingBranches","remainingBranchModes","originalModesStillUnresolved")]==[61,8,53,53]
    print(json.dumps({"scope":"V662 selected arithmetic partition replay; no search, no Lean.", 
       "counts":q["counts"],"statistics":stats,"sourceBasis":SRC_SHA,"priorCertificateSha256":V660_SHA,
       "newCertificateSha256":V662_SHA,"elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))

if __name__=="__main__":
    main()
