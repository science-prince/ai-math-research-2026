from functools import cache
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

@cache
def lower_cos(t):
    u=F(t,T)*PI_UP
    y=u*u
    return 1+y*(-F(1,2)+y*(F(1,24)-y/720))

@cache
def angle_ticks(z):
    if z<=0:return T//2
    if z>=1:return 0
    a,b=0,1+T//2
    while a+1<b:
        k=(a+b)//2
        if lower_cos(k)>=z:a=k
        else:b=k
    assert cert_tick(a,z)
    return a

def identity(b,L,U,x,y):
    return (b,tuple(L),tuple(U),x,y)

def registered(row):
    if row["best"] is None:
        yield "base",row["baselineNormalization"]
    else:
        for e in ("left","right"):
            yield e,row["best"][e]

def verify_recipe(cycle,corners,L,U,chart,g):
    assert 2<=len(cycle)==len(set(cycle))<=14 and all(0<=n<14 for n in cycle)
    pairlist=list(zip(cycle,cycle[1:]+cycle[:1]))
    shifts=sum(not ordered(a,b,*chart,g) for a,b in pairlist)
    tagged=[(a,b,all(abs(x-y)<=2000 for x in (L[a],U[a]) for y in (L[b],U[b]))) for a,b in pairlist]
    u=sum(angle_ticks(qc(a,b,L,U)) for a,b,k in tagged if not k)-T*shifts
    safe=[(a,b) for a,b,k in tagged if k]
    return [u+sum(angle_ticks(q(r[a],r[b])) for a,b in safe) for r in corners]


C669="666f3064101817e2a653141fb0dbf80dbc8c0d3a710f29bd31ba98785a000447"
C671="919ce9dcb2d0089994c0b6ba7d1c63d303b9b52bee41466f2b97784d42260a33"
P671="32b5406e879a1c01295d0909b82f1d96edc74e0a797aced4d8220d3b78d9f2ad"
ATLAS413="da369757e8ffeac85fd8fdcfb8d3044a7b0cc96292ac1b1bac04889ef5c44847"

def row_recipe(row,L,U,C,stats):
    i,g,cyc,W,interval,weighted_min,*simple=row
    assert 1<=len(cyc)==len(W)<=2 and all(isinstance(w,int) and w>0 for w in W)
    lo,hi=L+[5013]*7,U+[5013]*7
    verts=list(itertools.product(*((a,) if a==b else (a,b) for a,b in zip(lo,hi))))
    assert 1<=len(verts)<=128
    v=[verify_recipe(c,verts,lo,hi,C[i],g) for c in cyc]
    wscore=[sum(w*x for w,x in zip(W,terms)) for terms in zip(*v)]
    assert min(wscore)==weighted_min>0
    if len(cyc)==1:
        assert W==[1] and interval is None and not simple
    else:
        assert len(simple)==1 and interval is not None
        X,Y=v
        assert min(X)<=0 and min(Y)<=0
        assert all(a>0 for a,b in zip(X,Y) if a==b)
        lo=max([F(0)]+[F(-b,a-b) for a,b in zip(X,Y) if a>b])
        hi=min([F(1)]+[F(-b,a-b) for a,b in zip(X,Y) if a<b])
        assert list(map(F,interval))==[lo,hi]
        assert lo<F(W[0],sum(W))<hi
        if simple[0] is not None:
            A,B=simple[0]
            assert A>0 and B>0 and lo<F(A,A+B)<hi
            assert min(A*a+B*b for a,b in zip(X,Y))>0
        stats["pairedRecipeModes"]+=1
    stats["recipeModes"]+=1
    stats["vertexRecipeAudits"]+=len(verts)*len(cyc)
    stats["vertexEdges"]+=len(verts)*sum(map(len,cyc))
    stats["minimumNormalizedWeightedTicks"]=min(stats["minimumNormalizedWeightedTicks"],F(weighted_min,sum(W)))
    return i,g,len(verts)

def main():
    start=time.perf_counter()
    prior,exact=sys.stdin.buffer.readline(),sys.stdin.buffer.readline()
    assert len(prior)==28680 and hashlib.sha256(prior).hexdigest()==C669
    assert len(exact)==43886 and hashlib.sha256(exact).hexdigest()==C671
    if len(sys.argv)==2:
        raw=Path(sys.argv[1]).read_bytes()
        assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SRC_SHA
        atlas_basis="exact full V638"
    else:
        raw=sys.stdin.buffer.read()
        assert len(raw)==27233 and hashlib.sha256(raw).hexdigest()==ATLAS413
        atlas_basis="exact V413 atlas fixture; use only after equality of its 18 chart rows with V638 is independently confirmed"
    Z=json.loads(prior);D=json.loads(exact)
    assert Z["version"]=="V669" and D["version"]=="V671"
    assert D["sourceBasis"]==SRC_SHA and D["priorCertificateSha256"]==C669 and D["sourceSha256"]==P671
    assert pi_check()
    C=shapes(raw)
    roots=Z["pending"]
    assert len(roots)==5 and sum(len(x["modes"]) for x in roots)==14
    assert {(z["root"],*m) for z in roots for m in z["modes"]}=={(0,14,0),(0,14,4),(0,17,0),(0,17,4)}
    frontier={(i,""):(r["lo"],r["hi"],{tuple(m) for m in r["modes"]}) for i,r in enumerate(roots)}
    pending={(x["root"],x["path"]):x for x in D["pending"]}
    assert len(pending)==len(D["pending"])
    stats={"edgeChecks":0,"cycleWitnesses":0,"minimumMargin":T,"orderedDomains":0,"radialDomains":0,
          "recipeModes":0,"pairedRecipeModes":0,"vertexRecipeAudits":0,"vertexEdges":0,
          "minimumNormalizedWeightedTicks":F(T),"splits":0,"processed":0,"thresholdSplits":0}
    all_pending_cases=set();remaining_branch=0
    def check_pending(at,L,U,modes):
        nonlocal remaining_branch
        p=pending.pop(at)
        assert p["lo"]==L and p["hi"]==U and len(p["modes"])==len(modes)>0
        assert {tuple(m) for m in p["modes"]}==modes
        assert p["stoppedBy"] in ("depth-or-flat-cap","integer-unit-width","global-nodes","soft-time")
        if p["stoppedBy"]=="depth-or-flat-cap":
            assert len(at[1])>=7 or D["caseCaps"]["flatEvaluations"]+14>1380
        all_pending_cases.update((roots[at[0]]["root"],*m) for m in modes)
        remaining_branch+=len(modes)
    for row in D["rows"]:
        rid,route=row["root"],row["path"]; at=(rid,route)
        L,U,modes=frontier.pop(at)
        assert len(route)<=7 and set(route)<=set("LR") and modes
        assert row["incomingLo"]==L and row["incomingHi"]==U
        p=row["flat"]; left=verify_cell(p,L,U,modes,C,stats)
        L,U=p["lo"],p["hi"]
        z=set()
        for record in row["correlated"]:
            i,g,n=row_recipe(record,L,U,C,stats)
            assert n==row["corners"] and (i,g) in left-z
            z.add((i,g))
        remaining=left-z
        assert set(map(tuple,row["retained"]))==remaining and len(row["retained"])==len(remaining)
        stats["processed"]+=1
        if row["split"] is not None:
            assert remaining and not row.get("pending",False)
            ax,cut=row["split"]
            assert 0<=ax<7 and L[ax]<cut<U[ax]
            if row["rule"]=="outer-buffer-kink":
                assert ax in (2,3) and cut==5013-2000
                stats["thresholdSplits"]+=1
            else:
                assert row["rule"]=="midpoint" and cut==(L[ax]+U[ax])//2
            assert len(route)<7
            lhi=U[:];lhi[ax]=cut
            rlo=L[:];rlo[ax]=cut
            assert (rid,route+"L") not in frontier and (rid,route+"R") not in frontier
            frontier[rid,route+"L"]=(L,lhi,remaining)
            frontier[rid,route+"R"]=(rlo,U,remaining)
            stats["splits"]+=1
        elif remaining:
            assert row.get("pending") is True
            check_pending(at,L,U,remaining)
        else:
            assert not row.get("pending",False)
    for at,(L,U,modes) in frontier.items():
        check_pending(at,L,U,modes)
    assert not pending
    actual={"originalRootModes":4,"remainingOriginalRootModes":len(all_pending_cases),
            "remainingBranchModes":remaining_branch,"remainingLeaves":len(D["pending"]),
            "completeMiddleConditionalAtlas":not D["pending"]}
    assert actual==D["count"]
    assert stats["processed"]==D["caseCaps"]["processed"]<=96
    assert stats["splits"]==D["caseCaps"]["splits"]<=96
    assert stats["thresholdSplits"]==D["caseCaps"]["thresholdSplits"]==8
    assert stats["recipeModes"]==D["caseCaps"]["resolvedByCorrelation"]<=560
    assert D["caseCaps"]["flatEvaluations"]<=1380 and D["caseCaps"]["correlatedGraphCalls"]<=1120
    stats["minimumNormalizedWeightedTicks"]=str(stats["minimumNormalizedWeightedTicks"])
    print(json.dumps({"scope":"Exact replay of V671 selected kink-aware split tree, positive flat/weighted witness terms and pending cover only; no new search or Lean.", 
          "atlasSource":atlas_basis,"counts":actual,"statistics":stats,
          "pendingDistinctModes":[list(x) for x in sorted(all_pending_cases)],
          "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
