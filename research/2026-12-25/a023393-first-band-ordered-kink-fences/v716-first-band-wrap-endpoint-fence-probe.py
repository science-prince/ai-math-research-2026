# Fixed V716: all first-band outer wrap endpoint fences, no graph search or adaptive subdivision.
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
from math import isqrt

@cache
def cos14_lower(t):
    x=(F(t,T)*PI_UP)**2
    y=F(0)
    for j in range(7,-1,-1):
        y=F((-1)**j,factorial(2*j))+x*y
    return y

@cache
def angle(z):
    assert z>=0
    if z==0:return T//2
    if z>=1:return 0
    a,b=0,T//2+1
    while b-a>1:
        j=(a+b)//2
        if z<=cos14_lower(j):a=j
        else:b=j
    assert a==0 or z<=cos14_lower(a)
    return a

V665="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
O=5013
K=3013
RADIUS_CUTS=(2750,2828,2900,2950,3000,3013,3050,3090,3113,3140,3162,3183)
B_CUTS=(1550,1600,1642,1700,1750,1800)
SQ=4*10**6

@cache
def g(x):
    return angle(q(x,O))

@cache
def f(a,z,tag,JL,JU):
    assert 2000<a<=z<O
    if tag=="H":
        assert z<=JL and JU-a<=2000
        ss=(JU,)
    elif tag=="b":
        assert JU<=a and z-JL<=2000
        ss=(JL,JU)
    else:
        assert tag=="O"
        ss=(O,)
    X=sorted({a,z}|({K} if a<=K<=z else set()))
    cells=[]
    for x,y in itertools.product(X,ss):
        assert x*x+y*y>=SQ
        k=g(x)+angle(q(x,y))
        cells.append([x,y,k])
    return [min(u[2] for u in cells),cells]

def route_words(c,d,bside):
    mid=[c,8,9,10,11,12,d]
    routes=[("through-high","H","H",0,0,[6]),("outer-high-prefix","H","O",1,0,[13,6]),
       ("outer-high-suffix","O","H",1,0,[6,7]),("outer-high-both","O","O",2,0,[13,6,7]),
       ("through-b","b","b",0,0,[1])]
    if bside==0:
        routes += [("early-b","b","H",0,1,[6,1]),
                   ("early-b-with-outer","b","O",1,1,[13,6,1])]
    else:
        assert bside==4
        routes += [("late-b","H","b",0,1,[1,6]),
                   ("late-b-with-outer","O","b",1,1,[1,6,7])]
    return [(name,ct,dt,h,lh,mid+tail) for name,ct,dt,h,lh,tail in routes]

def signed_wrap_probe(lo,hi,chart,bside):
    ms,slots=chart;c,d=ms[0],ms[-1]
    assert slots[0]==0 and slots[-1]==5
    assert 3740<=lo[6]<=hi[6]<=3785 and hi[6]*hi[6]+SQ<O*O and O-lo[6]<=2000
    G=g(lo[6]);delta=g(O)
    B=min(angle(q(lo[1],hi[6])),angle(q(hi[1],hi[6])))
    bounds=[0]*7;best=None
    for i,(name,ct,dt,h,lb,w) in enumerate(route_words(c,d,bside)):
        assert len(w)==len(set(w)) and sum(not ordered(i,j,ms,slots,bside) for i,j in zip(w,w[1:]+w[:1]))==1
        C=f(lo[c],hi[c],ct,lo[6],hi[6]) if ct=="H" else f(lo[c],hi[c],ct,lo[1],hi[1])
        D=f(lo[d],hi[d],dt,lo[6],hi[6]) if dt=="H" else f(lo[d],hi[d],dt,lo[1],hi[1])
        score=C[0]+D[0]+4*delta+h*G+lb*B-T
        bounds[i]=score
        if best is None or score>best[0]:best=(score,name,w,C,D,4*delta,h*G,lb*B)
    return bounds,best

def main():
    start=time.perf_counter()
    assert pi_check()
    src=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(src).hexdigest()==SRC_SHA
    C=sys.stdin.buffer.read();assert hashlib.sha256(C).hexdigest()==V665
    X=json.loads(C);assert X["sourceBasis"]==SRC_SHA
    chart=shapes(src)
    todo=[r for r in X["proof"] if r["band"]==0]
    assert len(todo)==4 and sum(len(r["residual"]) for r in todo)==25
    positive=[];rows=[];calls=0
    def run(L,U,Lj,Uj,shape,side,rule):
        nonlocal calls
        calls+=1;assert calls<=1400
        allscores,witness=signed_wrap_probe(Lj,Uj,chart[shape],side)
        if witness[0]>0:
            positive.append({"rule":rule,"scoreTicks":witness[0],"cycle":witness[2],"form":witness[1],
                  "endpointTables":witness[3:5],"constants":witness[5:],"lo":Lj,"hi":Uj,"baseLo":L,"baseHi":U,
                  "mode":[shape,side]})
        return max(allscores)
    for i,r in enumerate(todo):
      L=r["lo"];U=r["hi"]
      for shape,side,*_ in r["residual"]:
        c,d=chart[shape][0][0],chart[shape][0][-1]
        pre=len(positive)
        base=run(L,U,L,U,shape,side,["whole"])
        if base<=0:
            for x in B_CUTS:
                if L[1]<x<U[1]:
                    new=L[:];new[1]=x
                    run(L,U,new,U,shape,side,["b_upper_strict",x])
            for ax in (c,d):
                for x in RADIUS_CUTS:
                    if L[ax]<x<U[ax]:
                        new=U[:];new[ax]=x
                        run(L,U,L,new,shape,side,["end_lower_strict",ax,x])
                        new=L[:];new[ax]=x
                        run(L,U,new,U,shape,side,["end_upper_strict",ax,x])
        rows.append({"box":i,"shape":shape,"bside":side,"mediumEnds":[c,d],"baseScore":base,
                    "newFences":len(positive)-pre})
    print(json.dumps({"version":"V716","scope":"Exact first band: four fixed boxes and 25 residual modes, no new subdivision or witness graph search.",
       "priorSHA":V665,"basisSHA":SRC_SHA,"fixedRadii":RADIUS_CUTS,"fixedLargerLowCuts":B_CUTS,"calls":calls,
       "delta":g(O),"wholeClosures":sum(z["rule"][0]=="whole" for z in positive),
       "nonemptyContractionModes":sum(z["newFences"]>0 for z in rows),"rows":rows,"positive":positive,
       "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
