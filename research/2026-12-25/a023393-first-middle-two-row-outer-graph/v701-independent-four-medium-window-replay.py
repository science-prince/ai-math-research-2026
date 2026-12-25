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

def main():
    t=time.perf_counter()
    p,d=sys.stdin.buffer.readlines()
    s=Path(sys.argv[1]).read_bytes()
    assert len(p)==2545 and hashlib.sha256(p).hexdigest()==C685
    assert len(d)==4399 and hashlib.sha256(d).hexdigest()==C700
    assert len(s)==521116 and hashlib.sha256(s).hexdigest()==SRC_SHA
    assert pi_check()
    I,V=json.loads(p),json.loads(d)
    assert I["version"]=="V685" and V["version"]=="V700"
    assert V["sourceSha256"]==P700 and V["sourceBasis"]==SRC_SHA and V["priorCertificateSha256"]==C685
    A=shapes(s)
    old={(x["root"],x["path"]):x for x in I["rows"] if x["unresolved"]}
    assert len(old)==6
    remain=[];D=[];edges=audits=0
    for r in V["rows"]:
        q=old.pop((r["root"],r["path"]))
        assert r["lo"]==q["lo"] and r["hi"]==q["hi"]
        L=r["lo"]+[5013]*7;U=r["hi"]+[5013]*7
        low=low_endpoints(L,U)
        a=ordered_high(L[2],U[2],L[3],U[3]);b=ordered_high(L[4],U[4],L[5],U[5])
        assert list(map(list,low))==r["lowParetoVertices"]
        assert list(map(list,a))==r["physical23Vertices"] and list(map(list,b))==r["physical45Vertices"]
        points=[(pq,[0,0,*h0,*h1,L[6],*([5013]*7)]) for pq,h0,h1 in itertools.product(low,a,b)]
        assert len(points)==r["vertices"]
        inp={tuple(x[:2]) for x in q["unresolved"]}
        marked={(m["shape"],g) for m in r["unresolved"] for g in m["bsides"]}
        remain.extend(sorted(marked))
        for m in r["certified"]:
            sh=m["shape"];names=m["certificate"]["names"];weights=m["certificate"]["weights"]
            assert 1<=len(names)==len(weights)<=2 and all(w>0 for w in weights)
            W=[word(k,A[sh]) for k in names]
            for g in m["bsides"]:
                assert (sh,g) in inp-marked;marked.add((sh,g))
                vec=[[signed_eval(w,A[sh],g,x,L,U) for x in points] for w in W]
                y=[sum(w*z for w,z in zip(weights,bits)) for bits in zip(*vec)]
                assert y==m["certificate"]["scores"] and min(y)>0
                assert F(min(y),sum(weights))==F(m["marginNormalizedTicks"])
                easy=None if len(W)==1 else ratios(*vec,F(weights[0],sum(weights)))
                D.append({"path":r["path"],"shape":sh,"bside":g,"named":names,"exactWords":W,
                    "minNormalizedTicks":m["marginNormalizedTicks"],"simpleWeights":easy})
                audits+=len(points)*len(W)
                edges+=len(points)*sum(map(len,W))
        assert marked==inp
    assert not old and len(D)==V["counts"]["closedIncidences"]==3
    assert len(remain)==V["counts"]["remainingIncidences"]==14 and len(set(remain))==4
    print(json.dumps({"scope":"Independent physical sign and exact ordered-acute corner replay of V700 accepted witnesses only.",
       "vertexRecipeChecks":audits,"directedEdgeChecks":edges,"accepted":D,
       "remainingIncidences":len(remain),"remainingOriginalModes":len(set(remain)),
       "elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))

if __name__=="__main__":
    main()
