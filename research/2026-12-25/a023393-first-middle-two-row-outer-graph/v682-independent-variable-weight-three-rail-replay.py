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


C676="e35c71ef31b5cd497fde3fe7b899f89693c5187ef17adf826bbdc597b269779b"
C680="ebb5a6d4b2895b497ae25b4033b5cf18dd22ed31ffaead5bdb5c8ecaabe42add"
P680="4ef58b9f5f42ba164725cf2a7dad4b5c932481afa635598803c92c75050b0f95"

def exact_min(A,B,C):
    assert A>0 and C>0
    assert B>=0 or B*B<4*A*C
    a=A-B+C
    Z=[F(A),F(C)]
    if a>0 and 0<2*A-B<2*a:
        Z.append(F(A)-F((2*A-B)**2,4*a))
    m=min(Z)
    assert m>0
    return m

def main():
    start=time.perf_counter()
    p,r=sys.stdin.buffer.readlines()
    assert len(p)==9656 and hashlib.sha256(p).hexdigest()==C676
    assert len(r)==8338 and hashlib.sha256(r).hexdigest()==C680
    raw=Path(sys.argv[1]).read_bytes()
    assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SRC_SHA and pi_check()
    O,K=json.loads(p),json.loads(r)
    assert O["version"]=="V676" and K["version"]=="V680"
    assert K["sourceBasis"]==SRC_SHA and K["priorCertificateSha256"]==C676 and K["sourceSha256"]==P680
    assert exact_min(1,-1,1)==F(1,4) and K["toyExactVariableWeightMin"]=="1/4"
    prev={(z["root"],z["path"]):z for z in O["rows"] if z["residual"]}
    assert len(prev)==17 and sum(len(z["residual"]) for z in prev.values())==37
    charts=shapes(raw)
    stats={"single":0,"variable":0,"variableOnly":0,"vertexRecipes":0,"edgeTerms":0,"quadratics":0}
    allm=set();incidences=0;min_margin=F(T)
    for row in K["rows"]:
        item=prev.pop((row["root"],row["path"]))
        L,U=row["lo"],row["hi"]
        assert L==item["normalizedLo"] and U==item["normalizedHi"]
        X=L+[5013]*7;Y=U+[5013]*7
        corners=list(itertools.product(*((a,) if a==b else (a,b) for a,b in zip(X,Y))))
        assert len(corners)==row["corners"]
        members={tuple(m[:2]) for m in item["residual"]}
        U0=set(map(tuple,row["unresolved"]));seen=set(U0)
        assert len(U0)==len(row["unresolved"]) and U0<=members
        allm.update(U0);incidences+=len(U0)
        for i,g,kind,P,P0,W,*terms in row["certified"]:
            assert (i,g) in members-seen
            seen.add((i,g))
            V=[] 
            for recipe,reported_min in P:
                S=verify_recipe(recipe,corners,X,Y,charts[i],g)
                assert min(S)==reported_min
                stats["vertexRecipes"]+=len(corners)
                stats["edgeTerms"]+=len(corners)*len(recipe)
                V.append(S)
            if kind=="single":
                assert len(V)==1 and min(V[0])>0 and not terms and P0 is None and W is None
                min_margin=min(min_margin,min(V[0]))
                stats["single"]+=1
                continue
            assert kind=="variable" and len(V)==2 and len(terms)==1
            Axis,scores=terms[0]
            assert Axis in (0,2,3) and X[Axis]<Y[Axis]
            A,B=V
            assert min(A)<=0 and min(B)<=0
            m={x:i for i,x in enumerate(corners)}
            ans=[]
            for i,z in enumerate(corners):
                if z[Axis]!=X[Axis]:continue
                u=list(z);u[Axis]=Y[Axis];j=m[tuple(u)]
                ans.append([A[i],A[j]+B[i],B[j]])
            assert ans==scores and len(scores)*2==len(corners)
            margin=min(exact_min(*w) for w in ans)
            assert margin==F(P0)>0
            min_margin=min(min_margin,margin)
            stats["quadratics"]+=len(ans)
            stats["variable"]+=1
            lo=max([F(0)]+[F(-b,a-b) for a,b in zip(A,B) if a>b])
            hi=min([F(1)]+[F(-b,a-b) for a,b in zip(A,B) if a<b])
            impossible=lo>=hi or any(a==b and a<=0 for a,b in zip(A,B))
            if W is None:
                assert impossible
                stats["variableOnly"]+=1
            else:
                a,b,l,h=W
                assert not impossible and a>0 and b>0 and [F(l),F(h)]==[lo,hi] and lo<F(a,a+b)<hi
                assert min(a*u+b*v for u,v in zip(A,B))>0
        assert seen==members
    assert not prev
    D=K["counts"]
    assert stats["single"]==D["simpleClosures"]==13 and stats["variable"]+stats["single"]==D["closures"]==16
    assert stats["variableOnly"]==D["genuineVariableWeightClosures"]==0
    assert incidences==D["remainingBranchModes"]==21 and len(allm)==D["remainingOriginalModes"]==4
    print(json.dumps({"scope":"Independent exact arithmetic replay of V680 13 single and 3 variable/comparable common-cycle witnesses, no graph search or Lean.",
       "remainingBranchModes":incidences,"remainingOriginalModes":len(allm),"audits":stats,
       "minimumNormalizedMarginTicks":str(min_margin),"elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
