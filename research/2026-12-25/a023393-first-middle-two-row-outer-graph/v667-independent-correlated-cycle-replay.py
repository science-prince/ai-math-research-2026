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


from functools import cache

C662="41af098214586e7de84fa821600b59c27ee72d5d7115f488b966d790aa2a4ae0"
C665="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
P665="90d839ac097662886fec453c7bd4185442cbbc6164e49fabfb8e102370f56b4c"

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

def main():
    start=time.perf_counter()
    origin,data=sys.stdin.buffer.readlines()
    src=Path(sys.argv[1]).read_bytes()
    assert len(origin)==13975 and hashlib.sha256(origin).hexdigest()==C662
    assert len(data)==16167 and hashlib.sha256(data).hexdigest()==C665
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SRC_SHA
    assert pi_check()
    p,z=json.loads(origin),json.loads(data)
    assert p["version"]=="V662" and z["version"]=="V665"
    assert z["sourceSha256"]==P665 and z["sourceBasis"]==SRC_SHA and z["priorCertificateSha256"]==C662
    prev={identity(r["band"],r["ancestorLo"],r["ancestorHi"],r["priorLeg"],e):box
          for r in p["proofRows"] for e,box in registered(r) if box["survivors"]}
    assert len(prev)==8 and sum(len(v["survivors"]) for v in prev.values())==53
    charts=shapes(src);pairs=[];counts=[{"closed":0,"paired":0,"recipeCalls":0,"residual":0} for b in range(2)]
    tests=vertices=edges=0;min_margin=F(T)
    for row in z["proof"]:
        b=row["band"]
        ident=identity(b,row["ancestorLo"],row["ancestorHi"],row["firstLeg"],row["secondLeg"])
        inp=prev.pop(ident)
        assert inp["lo"]==row["lo"] and inp["hi"]==row["hi"]
        L=inp["lo"]+[5013]*7;U=inp["hi"]+[5013]*7
        assert all(0<x<=y for x,y in zip(L,U)) and all(L[i]<=L[i+1] and U[i]<=U[i+1] for i in range(13))
        corners=list(itertools.product(*((p,) if p==q else (p,q) for p,q in zip(L,U))))
        assert len(corners)==row["cornerCount"]==128
        allm=set(map(tuple,inp["survivors"])); seen=set()
        for k,g,*_ in row["residual"]:
            assert (k,g) in allm-seen; seen.add((k,g))
        for k,g,cyc,W,interval,score in row["certified"]:
            assert (k,g) in allm-seen; seen.add((k,g))
            assert 1<=len(cyc)==len(W)<=2 and all(isinstance(n,int) and n>0 for n in W)
            vectors=[verify_recipe(y,corners,L,U,charts[k],g) for y in cyc]
            recomputed=[sum(w*s for w,s in zip(W,terms)) for terms in zip(*vectors)]
            assert recomputed==score and min(score)>0
            min_margin=min(min_margin,F(min(score),sum(W)))
            if len(cyc)==2:
                X,Y=vectors
                assert min(X)<=0 and min(Y)<=0
                lows=[F(0)]+[F(-v,u-v) for u,v in zip(X,Y) if u>v]
                highs=[F(1)]+[F(-v,u-v) for u,v in zip(X,Y) if u<v]
                assert all(u>0 for u,v in zip(X,Y) if u==v)
                l,h=max(lows),min(highs)
                assert list(map(F,interval))==[l,h]
                assert l<F(W[0],sum(W))<h
                assert l<F(3,4)<h
                short=min(3*u+v for u,v in zip(X,Y))
                assert short>0
                pairs.append({"band":b,"shape":k,"bside":g,"easyWeights":[3,1],"minimumEasyTicks":short,
                             "separateMinima":[min(X),min(Y)]})
            else:
                assert interval is None and W==[1]
            tests+=len(cyc)
            vertices+=len(corners)*len(cyc)
            edges+=len(corners)*sum(map(len,cyc))
        assert seen==allm
        counts[b]["closed"]+=len(row["certified"])
        counts[b]["residual"]+=len(row["residual"])
        counts[b]["paired"]+=sum(len(q[3])==2 for q in row["certified"])
        counts[b]["recipeCalls"]+=row["counts"]["candidateCalls"]
    assert not prev
    assert [{"band":i,**c} for i,c in enumerate(counts)]==z["counts"]
    assert [sum(d[k] for d in counts) for k in ("closed","residual","paired")]==[12,41,2]
    print(json.dumps({"scope":"Independent exact arithmetic replay of common weighted cycle corner scores; no candidates searched, no Lean verification.",
      "bandCounts":z["counts"],"recipeAudits":tests,"vertexRecipeAudits":vertices,"vertexEdges":edges,
      "thirdAndFourthWeights":pairs,"minimumNormalizedMarginTicks":str(min_margin),
      "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
