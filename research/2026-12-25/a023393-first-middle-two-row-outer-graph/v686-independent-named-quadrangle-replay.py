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


C665="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
C669="666f3064101817e2a653141fb0dbf80dbc8c0d3a710f29bd31ba98785a000447"
P669="d0fef4b5cba1701e94477ffbf9e5880751b8dd10785cb967dab0fd2232c3645f"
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


C680="ebb5a6d4b2895b497ae25b4033b5cf18dd22ed31ffaead5bdb5c8ecaabe42add"
C685="6b50d88e6f1f1bf71eaead62774873bd50d52bbcd4f659259532909b688b7dc3"
P685="90903aa8cc7006228a59935440dd9a13f34052659c66e391b67230d4aad28859"

def quadrangle(sh,name,charts):
    c,a,b,d=charts[sh][0]
    if name=="left-inner":
        return [c,a,0,1]
    assert name=="right-inner"
    return [b,d,1,0]

def main():
    t=time.perf_counter()
    p,k=sys.stdin.buffer.readlines()
    assert len(p)==8338 and hashlib.sha256(p).hexdigest()==C680
    assert len(k)==2545 and hashlib.sha256(k).hexdigest()==C685
    raw=Path(sys.argv[1]).read_bytes()
    assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SRC_SHA and pi_check()
    O,Z=json.loads(p),json.loads(k)
    assert O["version"]=="V680" and Z["version"]=="V685"
    assert Z["sourceBasis"]==SRC_SHA and Z["sourceSha256"]==P685 and Z["priorCertificateSha256"]==C680
    C=shapes(raw)
    assert C[14]==([4,2,3,5],[0,2,3,5]) and C[17]==([4,3,2,5],[0,2,3,5])
    rows={(p["root"],p["path"]):p for p in O["rows"] if p["unresolved"]}
    assert len(rows)==8 and sum(len(x["unresolved"]) for x in rows.values())==21
    done=[];Remain=set();left=0;corners_seen=0
    for z in Z["rows"]:
        r=rows.pop((z["root"],z["path"]))
        L,U=z["lo"],z["hi"]
        assert (L,U)==(r["lo"],r["hi"])
        inp=set(map(tuple,r["unresolved"]))
        remain={tuple(x[:2]) for x in z["unresolved"]}
        assert remain<=inp and len(remain)==len(z["unresolved"])
        accepted=set()
        l=L+[5013]*7;u=U+[5013]*7
        verts=list(itertools.product(*((a,) if a==b else (a,b) for a,b in zip(l,u))))
        assert len(verts)==z["cornerCount"]==128
        for sh,g,n,w,ratio,val in z["certified"]:
            assert (sh,g) in inp-(accepted|remain)
            assert len(n)==1 and w==[1] and ratio is None
            cy=quadrangle(sh,n[0],C)
            # This verifies true orientation independently of the named sums.
            assert sum(not ordered(i,j,*C[sh],g) for i,j in zip(cy,cy[1:]+cy[:1]))==1
            exact=verify_recipe(cy,verts,l,u,C[sh],g)
            assert min(exact)==val>0
            accepted.add((sh,g));done.append([sh,g,n[0],val]);corners_seen+=len(verts)
        assert remain|accepted==inp
        Remain.update(remain);left+=len(remain)
    assert not rows
    assert len(done)==Z["counts"]["closedIncidences"]==4
    assert left==Z["counts"]["remainingIncidences"]==17
    assert len(Remain)==Z["counts"]["remainingOriginalModes"]==4
    print(json.dumps({"scope":"Independent sign/order and exact corner replay for the four named quadrangle positives only.",
       "closures":done,"cornerAudits":corners_seen,"edgeTerms":4*corners_seen,
       "remainingIncidences":left,"remainingOriginalModes":len(Remain),
       "elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))

if __name__=="__main__":
    main()
