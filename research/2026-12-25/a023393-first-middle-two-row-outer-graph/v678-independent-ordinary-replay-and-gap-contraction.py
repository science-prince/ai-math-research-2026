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


C676="e35c71ef31b5cd497fde3fe7b899f89693c5187ef17adf826bbdc597b269779b"

def contraction(L,U):
    a,x,y,C,D,H=0,2,3,4,5,6
    R=5013
    assert U[a]<=1200 and L[x]>=2926 and L[y]>=2926 and U[H]**2+4*10**6<=R*R
    assert all(0<L[j]<=U[j]<R for j in (a,x,y,C,D,H))
    # On these rails the two low-medium arccos bounds increase in a and decrease in the medium radius.
    # The high/medium-to-outer angle increases in the smaller radius.
    assert U[a]**2+4*10**6<L[x]**2 and U[a]**2+4*10**6<L[y]**2
    def outer(j):
        return angle_ticks(q(L[j],R))
    delta=angle_ticks(q(R,R))
    K=max(5*delta,2*outer(H)+2*delta+max(delta,2*outer(C))+max(delta,2*outer(D)))
    lower=outer(x)+outer(y)+K
    pair=angle_ticks(qc(x,y,L,U))+lower-T
    def margin(t):
        return angle_ticks(q(t,U[x]))+angle_ticks(q(t,U[y]))+lower-T
    assert margin(L[a])<=margin(U[a])
    A=None; marginAt=None; prior=None
    bFloor=L[1]
    if margin(U[a])>0:
        l,h=L[a]-1,U[a]
        while l+1<h:
            m=(l+h)//2
            if margin(m)>0:h=m
            else:l=m
        A=h; marginAt=margin(h); prior=None if h==L[a] else margin(h-1)
        assert marginAt>0 and (prior is None or prior<=0)
        bFloor=max(bFloor,isqrt(max(0,4*10**6-A*A)))
    closed=pair>0 or (A is not None and (A==L[a] or A*A+U[1]*U[1]<=4*10**6))
    return {"upperAExclusive":A,"oldARail":[L[a],U[a]],"positiveAtCutTicks":marginAt,
            "nonpositivePrecedingTicks":prior,"newLowerBFloor":bFloor,"oldBRail":[L[1],U[1]],
            "pairOnlyMarginTicks":pair,"minimumOtherTermsTicks":lower,"closed":closed}

def main():
    t=time.perf_counter()
    p,c=sys.stdin.buffer.readlines()
    assert len(p)==43886 and hashlib.sha256(p).hexdigest()==C671
    assert len(c)==9656 and hashlib.sha256(c).hexdigest()==C676
    src=Path(sys.argv[1]).read_bytes()
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SRC_SHA and pi_check()
    C=shapes(src)
    assert C[14]==([4,2,3,5],[0,2,3,5]) and C[17]==([4,3,2,5],[0,2,3,5])
    # Independently inspect all 49 index pairs for each of the 25 maxima.
    slots=(-1,0,2,3,5)
    expected=[[(6,1),(0,0),(2,0),(3,0),(5,0)],[(5,1),(6,1),(1,0),(2,0),(4,0)],
               [(3,1),(4,1),(6,1),(0,0),(2,0)],[(2,1),(3,1),(5,1),(6,1),(1,0)],
               [(0,1),(1,1),(3,1),(4,1),(6,1)]]
    for iu,u in enumerate(slots):
        for iv,v in enumerate(slots):
            scores=[((j-i)%7,(j<i)+(i<=u)+1-(j<=v)) for i in range(7) for j in range(7)]
            assert min(scores,key=lambda z:(z[1],-z[0]))==expected[iu][iv]
    A,B=json.loads(p),json.loads(c)
    assert A["version"]=="V671" and B["version"]=="V676" and B["sourceBasis"]==SRC_SHA and B["priorCertificateSha256"]==C671
    old={(r["root"],r["path"]):r for r in A["pending"]}; assert len(old)==20
    stats={"recipeModes":0,"pairedRecipeModes":0,"vertexRecipeAudits":0,"vertexEdges":0,
           "minimumNormalizedWeightedTicks":F(T)}
    alt=[]
    for row in B["rows"]:
        k=(row["root"],row["path"]); prior=old.pop(k)
        assert all(row[j]==prior[j] for j in ("lo","hi","modes","stoppedBy"))
        L,U=shrink(prior["lo"],prior["hi"])
        assert L==row["normalizedLo"] and U==row["normalizedHi"]
        assert all(a<=b for a,b in zip(L,U)) and "orderedFlag" not in row and "arithmeticFlag" not in row
        mm=set(map(tuple,prior["modes"]));seen=set()
        for sh,g,recipes,W,R,new,old_min in row["certified"]:
            assert (sh,g) in mm-seen
            seen.add((sh,g)); assert all(not mask for cy,mask in recipes) and new==old_min
            cs=[cy for cy,_ in recipes]
            rec=[sh,g,cs,W,R,new]+([None] if len(cs)==2 else [])
            _,_,n=row_recipe(rec,L,U,C,stats)
            assert n==row["cornerCount"]
        residues={tuple(x[:2]) for x in row["residual"]}
        assert seen.isdisjoint(residues) and seen|residues==mm
        if residues:
            assert residues<={(14,0),(14,4),(17,0),(17,4)}
            alt.append({"root":k[0],"path":k[1],"modes":len(residues),**contraction(L,U)})
    assert not old
    assert stats["recipeModes"]==13 and sum(r["modes"] for r in alt)==37
    stats["minimumNormalizedWeightedTicks"]=str(stats["minimumNormalizedWeightedTicks"])
    result={"radiusBoxesTested":len(alt),"incomingModes":37,
       "tightenA":sum(r["upperAExclusive"] is not None for r in alt),
       "tightenB":sum(r["newLowerBFloor"]>r["oldBRail"][0] for r in alt),
       "newExclusions":sum(r["modes"] for r in alt if r["closed"])}
    print(json.dumps({"scope":"Exact ordinary V676 certificate replay and analytical single-variable radius contraction for V677; no subdivision or Lean.",
                    "statistics":stats,"contract":result,"rows":alt,
                    "elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))

if __name__=="__main__":
    main()
