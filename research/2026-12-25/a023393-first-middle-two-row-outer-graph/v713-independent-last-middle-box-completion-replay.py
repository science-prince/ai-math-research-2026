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


C712="d7060363a1c73b2f6a7d907e9ff4181cd13d78fcb1bdf627462623cac5e927e9"
P712="610aa7d97ff908405a773510edb62ed1865dc28f38eea1d1249735bb2c523fac"
NEW="b-outer-four-gap"

def check_cut(a,p,L,U):
    b=a["bContraction"]
    assert b["found"] and a["oldLo"]==a["newLo"]==p["lo"]
    assert a["oldHi"]==p["hi"] and a["oldHi"][1]==b["oldBUpper"]
    cutoff=b["bUpperExclusive"]
    j=U[:];j[1]=cutoff;assert a["newClosedHi"]==j[:7] and L[1]<=cutoff<=U[1]
    assert (L[4],U[4])==(L[5],U[5])==(3162,3183) and L[7]==U[7]==5013
    assert max(U[7]-L[4],U[4]-L[7])<=2000
    assert max(U[4]-L[1],U[1]-L[4])<=2000 and U[1]**2+S0<L[4]**2
    assert L[4]**2+L[1]**2>=S0
    delta=angle(q(5013,5013));assert delta==b["outerTick"]==127851
    def at(x):
        y=[angle(q(5013,k))+angle(q(k,x)) for k in (L[4],U[4])]
        return y,2*min(y)+4*delta-T
    for row in b["trace"]:
        y,s=at(row["b"])
        assert y==row["individualEndpointTicks"] and s==row["marginTicks"]
    y,m=at(cutoff)
    assert m==b["strictMarginTicks"]==4 and at(cutoff-1)[1]==-236
    assert cutoff==1642 and y==[244792,244300]
    assert b["acuteALowerSquare"]==S0-cutoff*cutoff==1303836
    return j,{"bUpperExclusive":cutoff,"oldBUpper":U[1],"acuteALowerSquare":S0-cutoff*cutoff,
              "angleMarginTicks":m,"deltaTicks":delta,"endpointGammaPlusLowTicks":y}

def route_word(name,chart):
    if name==NEW:
        c,_,_,d=chart[0]
        return [c,8,9,10,11,12,d,1]
    return word(name,chart)

def main():
    t=time.perf_counter()
    o,z=sys.stdin.buffer.readlines()
    src=Path(sys.argv[1]).read_bytes()
    assert len(o)==17589 and hashlib.sha256(o).hexdigest()==C707
    assert len(z)==3231 and hashlib.sha256(z).hexdigest()==C712
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SRC_SHA and pi_check()
    O,D=json.loads(o),json.loads(z)
    assert O["version"]=="V707" and D["version"]=="V712"
    assert D["sourceSha256"]==P712 and D["sourceBasis"]==SRC_SHA and D["priorCertificateSha256"]==C707
    orig=[r for r in O["rows"] if any(not x["whole"] for x in r["modes"])]
    assert len(orig)==1 and orig[0]["path"]=="RRLRRLR" and orig[0]["root"]==3
    p=orig[0];a=D["packet"]
    L=p["lo"]+[5013]*7;U0=p["hi"]+[5013]*7
    U,cut=check_cut(a,p,L,U0)
    K=shapes(src)
    for s in (14,17):
        for g in (0,4):
            W=route_word(NEW,K[s])
            assert len(W)==len(set(W))==8
            assert sum(not ordered(i,j,*K[s],g) for i,j in zip(W,W[1:]+W[:1]))==1
    low=low_endpoints(L,U);H=ordered_high(L[4],U[4],L[5],U[5])
    assert list(map(list,low))==a["acuteLowVertices"] and list(map(list,H))==a["ordered45Vertices"]
    assert low==[(1303836,2696164),(1352569,2647431)]
    diag=L[2]==L[3]
    assert diag and (L[2],U[2])==(3013,3031) and U[2]<=U[3] and U[3]<=L[4]
    tags=list(itertools.product(low,H,(0,1)))
    assert len(tags)==a["matchedOtherVertices"]==12
    V=[]
    for x in (L[2],U[2]):
        for r,(r4,r5),b in tags:
            y=x if b==0 else U[3]
            assert L[3]<=y<=U[3] and x<=y
            V.append((r,[0,0,x,y,r4,r5,L[6],*([5013]*7)],b==0))
    old={x["shape"]:x["bsides"] for x in p["modes"] if not x["whole"]}
    if any(not m["whole"] for m in a["modes"]):raise AssertionError("not entire")
    scores=[];checks=edges=n=0
    names=[str(i)+str(j)+str(k) for i,j,k in itertools.product(range(2),range(3),range(2))]+[NEW]
    for m in a["modes"]:
        sh=m["shape"];side=old.pop(sh);R=m["single"];c=R["certificate"];G=R["rawGame"]
        assert m["bsides"]==side==[0,4] and m["parts"]==[]
        assert R["r2Interval"]==[L[2],U[2]] and G["kind"]=="primal"
        W=[(nm,F(w)) for nm,w in c["weightsByName"]]
        assert [[names[i],w] for i,w in G["rawRecipeSupport"]]==c["weightsByName"]
        s=sum(w for _,w in W);assert s==F(G["scale"])>0 and all(w>0 for _,w in W)
        ww=[route_word(nm,K[sh]) for nm,_ in W]
        m0=F(c["minimumTicks"])
        assert m0==F(G["minimumNormalizedTicks"])>0
        for g in side:
            vec=[[evaluate_word(w,K[sh],g,g0,L,U,U[2]) for g0 in V] for w in ww]
            point=[sum(w*x for (_,w),x in zip(W,v))/s for v in zip(*vec)]
            assert list(map(str,point))==c["cornerValues"] and min(point)==m0
            small=None
            if len(W)==2:
                for k,r in enumerate(vec):
                    if min(r)>0:
                        small={"single":W[k][0],"minimumTicks":min(r)}
                        break
                if small is None:
                    small=ratios(*vec,W[0][1]/s)
            checks+=len(V)*len(W);edges+=len(V)*sum(map(len,ww));n+=1
            scores.append({"shape":sh,"bside":g,"signedWords":ww,"minimumTicks":str(m0),
                           "normalizedWordWeights":[str(w/s) for _,w in W],"simplification":small})
    assert not old and n==a["closedIncidences"]==4 and a["remainingIncidences"]==0
    print(json.dumps({"scope":"Independent exact sign/P14/ordered-acute full branch replay of the final middle box plus proven upper b cutoff.",
        "cutoff":cut,"remainingIncidences":0,"closedIncidences":n,"verifiedVertexRecipes":checks,
        "verifiedDirectedEdges":edges,"exactLowParetoVertices":low,"claimMargins":scores,
        "elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))

if __name__=="__main__":
    main()
