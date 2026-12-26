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
from math import isqrt

C685="6b50d88e6f1f1bf71eaead62774873bd50d52bbcd4f659259532909b688b7dc3"
C700="eeb8f26d72df502271d3b25e87f39929195e89360c41e784d2decb247cffd273"
P700="52244c8abfd9bd857837d6c77f70e85a01f656541fec8606a1f4373212c2ade0"
S0=4*10**6
K=10**6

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

def ratios(A,B,eq):
    lo=max([F(0)]+[F(-v,u-v) for u,v in zip(A,B) if u>v])
    hi=min([F(1)]+[F(-v,u-v) for u,v in zip(A,B) if u<v])
    assert all(u>0 for u,v in zip(A,B) if u==v)
    assert lo<eq<hi
    for d in range(2,129):
        n=(lo*d).__floor__()+1
        if 0<n<d and F(n,d)<hi:
            z=min(n*u+(d-n)*v for u,v in zip(A,B))
            assert z>0
            return {"weights":[n,d-n],"minimumUnnormalizedTicks":z,"openRange":[str(lo),str(hi)]}
    return None

def low_endpoints(L,U):
    a,b=L[0]**2,U[0]**2;c,d=L[1]**2,U[1]**2
    if a+c>=S0:return [(a,c)]
    H=sorted({(x,y) for x,y in [(a,S0-a),(b,S0-b),(S0-c,c),(S0-d,d)]
               if a<=x<=b and c<=y<=d})
    assert 1<=len(H)<=2
    return H

def ordered_high(a,b,c,d):
    z={(x,y) for x,y in itertools.product((a,b),(c,d)) if x<=y}
    z.update((k,k) for k in (a,b,c,d) if a<=k<=b and c<=k<=d)
    assert 0<len(z)<=5
    return sorted(z)

def signed_eval(cycle,chart,g,point,L,U):
    pq,hh=point
    def tick_pair(i,j):
        a,b=sorted((i,j))
        if a<2:
            p=pq[a];R=hh[b]
            assert b in (2,3,4,5)
            assert U[a]**2+S0<L[b]**2 and U[a]**2<=3*(L[b]**2-S0)
            assert L[a]**2+L[b]**2>=S0 and max(U[b]-L[a],U[a]-L[b])<=2000
            r=isqrt(p*K*K)
            assert r*r<=p*K*K<(r+1)**2
            z=F(p+R*R-S0)/(2*R*F(r,K))
            return angle(z)
        if b>=7 and a<7 and L[a]<3013:return 0
        assert L[a]**2+L[b]**2>=S0 and max(U[b]-L[a],U[a]-L[b])<=2000
        x,y=hh[a],hh[b]
        if a==2 and b==3 and x==y:
            x=y=min(U[a],U[b])
        return angle(q(x,y))
    edges=list(zip(cycle,cycle[1:]+cycle[:1]))
    s=sum(not ordered(i,j,*chart,g) for i,j in edges)
    assert s==1
    return sum(tick_pair(a,b) for a,b in edges)-T

def word(choice,chart):
    C,A,B,D=chart[0]
    assert chart[1]==[0,2,3,5]
    assert len(choice)==3 and choice[0] in "01" and choice[1] in "012" and choice[2] in "01"
    left=[C]+([8,9] if choice[0]=="1" else [])+[A]
    m=[] if choice[1]=="0" else [0] if choice[1]=="1" else [10]
    edge=[11,12] if choice[2]=="1" else []
    ret=left+m+[B]+edge+[D,1]
    assert len(ret)==len(set(ret))
    return ret


C705="bfda9f5d94a1d5bc45806d0fc00179bf814cb972f902c9d7886fd9495af6c5c0"
C707="d25451d302b4b9ee4467aaad9aac10e28871df3f0360926bacc3fbff4112f4f1"
P707="5e3d4cb2f6a04e6f195e756bc0e11005c26072b7032ff69c1d9e51d1b4717557"

@cache
def tangent(z,R):
    assert 1000<z<=R
    N=(R*R-10**6)*K*K
    n=isqrt(N)
    c=n if n*n==N else n+1
    assert (c-1)**2<N<=c*c
    h=F(2000*K,c)/PI_UP
    assert 0<h and (h*PI_UP)**2*(R*R-10**6)<=4*10**6
    u=F(R-z,R+z)
    L=2*(u+u**3/3+u**5/5+u**7/7)
    S=angle(q(R,R))+(h*T*L).__floor__()
    assert S>=angle(q(R,R))
    return S

def evaluate_word(cycle,chart,g,spec,L,U,R):
    pq,h,diag=spec
    arcs=list(zip(cycle,cycle[1:]+cycle[:1]))
    assert sum(not ordered(a,b,*chart,g) for a,b in arcs)==1
    def tick(i,j):
        a,b=sorted((i,j))
        if a<2:
            P=pq[a];z=h[b]
            assert b in (2,3,4,5)
            assert U[a]**2+S0<L[b]**2 and L[a]**2+L[b]**2>=S0
            assert U[a]**2<=3*(L[b]**2-S0) and max(U[b]-L[a],U[a]-L[b])<=2000
            root=F(isqrt(P*K*K),K)
            assert 0<root and root*root<=P<(root+F(1,K))**2
            return angle(F(P+z*z-S0)/(2*z*root))
        assert L[a]*L[a]+L[b]*L[b]>=S0 and max(U[b]-L[a],U[a]-L[b])<=2000
        if (a,b)==(2,3) and diag:
            assert h[2]==h[3]<=R
            return tangent(h[2],R)
        return angle(q(h[a],h[b]))
    return sum(tick(a,b) for a,b in arcs)-T

def main():
    started=time.perf_counter()
    old,new=sys.stdin.buffer.readlines()
    src=Path(sys.argv[1]).read_bytes()
    assert len(old)==6204 and hashlib.sha256(old).hexdigest()==C705
    assert len(new)==17589 and hashlib.sha256(new).hexdigest()==C707
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SRC_SHA and pi_check()
    P,Q=json.loads(old),json.loads(new)
    assert P["version"]=="V705" and Q["version"]=="V707" and Q["sourceSha256"]==P707
    assert Q["priorCertificateSha256"]==C705 and P["sourceBasis"]==Q["sourceBasis"]==SRC_SHA
    prev={(p["root"],p["path"]):p for p in P["rows"]}
    assert len(prev)==4
    count={"wholeIncidences":0,"halfOnlyIncidences":0,"remaining":0,"segmentShapeMixtures":0,
           "segmentIncidences":0,"vertexRecipeChecks":0,"directedEdgeChecks":0}
    margins=[];out=[];Charts=shapes(src)
    for row in Q["rows"]:
        p=prev.pop((row["root"],row["path"]))
        assert p["lo"]==row["lo"] and p["hi"]==row["hi"] 
        L=row["lo"]+[5013]*7;U=row["hi"]+[5013]*7
        diag=(L[3]==L[2])
        lo=low_endpoints(L,U);Z=ordered_high(L[4],U[4],L[5],U[5])
        tags=list(itertools.product(lo,Z,(0,1)))
        assert L[2:3]==[3013] and U[2:3]==[3031] and L[3]<=U[3]
        assert (diag or U[2]<=L[3]) and U[2]<=U[3] and U[3]<=L[4]
        assert list(map(list,lo))==row["lowParetoVertices"] and list(map(list,Z))==row["ordered45Vertices"]
        assert diag==row["diagonalAsLowerR3Endpoint"] and len(tags)==row["matchedOtherVertices"]>0
        incoming={m["shape"]:m["bsides"] for m in p["modes"] if m["closed"] is None}
        dims={m["shape"]:m["bsides"] for m in row["modes"]}
        assert incoming==dims and len(dims)==len(row["modes"])
        for m in row["modes"]:
            sh=m["shape"];C=Charts[sh];offsets=m["bsides"]
            assert m["nameOrder"]==[str(i)+str(j)+str(k) for i,j,k in itertools.product(range(2),range(3),range(2))]
            P0,P1=m["parts"]
            assert [P0["r2Interval"],P1["r2Interval"]]==[[3013,3022],[3022,3031]]
            proven=[z for z in (P0,P1) if z["closed"] is not None]
            assert m["whole"]==(len(proven)==2)
            if m["whole"]:count["wholeIncidences"]+=len(offsets)
            else:count["remaining"]+=len(offsets)
            if len(proven)==1:count["halfOnlyIncidences"]+=len(offsets)
            for seg in proven:
                G=seg["wholeSegmentGame"];proof=seg["closed"]
                assert G["kind"]=="primal" and proof["kind"]=="constant-on-fixed-segment"
                a,b=seg["r2Interval"]
                w=[(m["nameOrder"][r],F(x)) for r,x in G["rawRecipeSupport"]]
                den=sum(x for _,x in w)
                assert den==F(G["scale"]) and all(x>0 for _,x in w)
                W=[(word(name,C),x/den) for name,x in w]
                pts=[]
                for x in (a,b):
                    for pq,(y4,y5),branch in tags:
                        tied=diag and branch==0
                        y=x if tied else (L[3] if branch==0 else U[3])
                        assert x<=y and L[3]<=y<=U[3]
                        h=[0,0,x,y,y4,y5,L[6],*([5013]*7)]
                        pts.append((pq,h,tied))
                s0=F(proof["minimumTicks"]);assert s0>0 and s0==F(G["minimumNormalizedTicks"])
                for g in offsets:
                    s=[sum(w*evaluate_word(c,C,g,x,L,U,b) for c,w in W) for x in pts]
                    assert list(map(str,s))==proof["cornerValues"] and min(s)==s0
                    count["vertexRecipeChecks"]+=len(pts)*len(W)
                    count["directedEdgeChecks"]+=len(pts)*sum(len(c) for c,_ in W)
                    count["segmentIncidences"]+=1
                count["segmentShapeMixtures"]+=1
                margins.append(s0)
                out.append({"path":row["path"],"shape":sh,"bSides":offsets,"r2Interval":seg["r2Interval"],
                    "minimumTicks":str(s0),"vertices":len(pts),"wordWeights":[[c,str(w)] for c,w in W]})
    assert not prev
    assert count["wholeIncidences"]==Q["counts"]["closedIncidences"]==10
    assert count["remaining"]==Q["counts"]["remainingWholeIncidences"]==4
    assert count["halfOnlyIncidences"]==Q["counts"]["onlyOneSegmentIncidences"]==0
    print(json.dumps({"scope":"Independent signed 14-label and exact low-acute/r3-branch/diagonal tangent replay of all V707 positive segments.",
                    "counts":count,"minimumSegmentTicks":str(min(margins)),"certified":out,
                    "elapsedSeconds":round(time.perf_counter()-started,6)},sort_keys=True))

if __name__=="__main__":
    main()
