# V735 bounded first-band box3 physical point diagnostic (not a continuous proof).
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

C730="dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d"
C733="8b6cca80b8630830e764aa495663ec7cb2ff31a37a81c174a0cbda38c2af48e4"
PI_LO=F(3141592653,10**9)
TARGET={(4,4,0),(4,4,1),(12,0,0)}
# Fixed low-b fraction, low-a residual fraction, four media fractions, actual H fraction.
SEEDS=(
(0,0,(0,0,0,0),0),(4,0,(4,4,4,4),4),(1,0,(1,1,1,1),1),
(2,0,(2,2,2,2),2),(3,0,(3,3,3,3),3),(2,0,(4,0,3,1),2),
(3,0,(0,4,1,3),2),(1,0,(2,4,3,0),4),(2,2,(0,3,4,1),0),
(2,1,(1,4,0,3),2),(3,1,(4,2,2,4),3),(1,2,(3,1,4,2),1))
N=14

@cache
def poly(k,last,U):
    v=F(k,T)*(PI_UP if U else PI_LO)
    assert 0<=v<=2
    return sum(((-1)**j*v**(2*j)/factorial(2*j) for j in range(last+1)),F(0))

@cache
def enclose(z):
    assert z>=0
    if z>=1:return (0,0)
    if z==0:return (T//2,T//2)
    a,b=0,1+T//2
    while a+1<b:
        m=(a+b)//2
        if poly(m,7,True)>=z:a=m
        else:b=m
    assert a==0 or poly(a,7,True)>=z
    c,d=-1,T//2
    if poly(d,6,False)<=z:
        while c+1<d:
            m=(c+d)//2
            if poly(m,6,False)<=z:d=m
            else:c=m
    else:
        assert d==T//2 # cos(pi/2)=0, independently
    assert 0<=a<=d<=T//2
    return (a,d)

def chart_rank(m,slots,g):
    inner=[6,1,m[0],m[1],0,m[2],m[3]] if g==0 else [6,m[0],m[1],0,m[2],m[3],1]
    chron=[6]
    for k in range(7):
        chron.append(7+k)
        chron.extend(x for x,s in zip(m,slots) if s==k)
    assert len(chron)==12 and len(inner)==7 and len(set(chron))==12 and len(set(inner))==7
    return inner,chron

def graph(m,s,g,tab):
    inner,chron=chart_rank(m,s,g)
    D={}
    for rows in (inner,chron):
        for i,j in itertools.combinations(rows,2):
            f=tab[i][j]
            if (i,j) in D:assert D[i,j]==f and D[j,i]==f-T
            else:
                assert (j,i) not in D
                D[i,j]=f;D[j,i]=f-T
    assert len(D)==154 # 91 unordered pairs minus 14 low/outer contacts
    return D

def assess(D,reverse):
    P=[None]*N;H=[0]*N;arcs=sorted(D.items(),reverse=reverse)
    for _ in range(N):
        done=None
        for (i,j),w in arcs:
            if H[i]+w>H[j]:
                H[j]=H[i]+w
                P[j]=i
                done=j
        if done is None:
            assert all(H[i]+w<=H[j] for (i,j),w in arcs)
            return None,[v-H[6] for v in H]
    a=done
    for _ in range(N):
        a=P[a];assert a is not None
    v=[a];t=P[a]
    while t!=a:
        assert t is not None and t not in v and len(v)<N
        v.append(t);t=P[t]
    v.reverse()
    w=[D[i,j] for i,j in zip(v,v[1:]+v[:1])]
    assert sum(w)>0
    return [v,w,sum(w)],None

def verified_model(r,θ,Z,m,s,g):
    assert θ[6]==0 and all(0<=x<=T for x in θ)
    for O in chart_rank(m,s,g):
        assert all(θ[i]<=θ[j] for i,j in zip(O,O[1:]))
    checks=[];slack=[]
    for i,j in itertools.combinations(range(14),2):
        gap=min(abs(θ[i]-θ[j]),T-abs(θ[i]-θ[j]))
        z=q(r[i],r[j]);require=Z[i][j]
        assert gap>=require and 0<=gap<=T//2
        if z<1:
            if gap==T//2:assert z>=0
            else:assert poly(gap,6,False)<=z
        checks.append((i,j,gap))
        slack.append(gap-require)
    assert len(checks)==91
    return {"angleTicks":θ,"verifiedPairs":len(checks),"minimumLowerGapSlackTicks":min(slack)}

def sample(L,U,Fseed):
    f,beta,coords,H=Fseed
    b=L[1]+(U[1]-L[1])*f//4
    p=max(0,S0-b*b);a=isqrt(p);a+=a*a<p
    a=max(L[0],a);assert a<=U[0]
    a+=(U[0]-a)*beta//4
    A=[a,b]
    for i,k in zip(range(2,6),coords):
        A.append(max(A[-1],L[i]+(U[i]-L[i])*k//4))
    Hupper=min(U[6],3784)
    A.append(L[6]+(Hupper-L[6])*H//4)
    assert all(x<=v<=y for v,x,y in zip(A,L,U)) and A==sorted(A) and 3740<=A[6]<3785
    assert a*a+b*b>=S0 and O-b>=2000
    return A

S0=4*10**6;O=5013

def main():
    beg=time.perf_counter();assert pi_check()
    assert (16*sumatan(F(1,5),10)-4*sumatan(F(1,239),5))>PI_LO
    f=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(f).hexdigest()==SRC_SHA
    chart=shapes(f)
    inp=sys.stdin.buffer.read().split(b"\n",1);assert len(inp)==2
    inp=[inp[0]+b"\n",inp[1]]
    assert [hashlib.sha256(z).hexdigest() for z in inp]==[C730,C733]
    D,V=map(json.loads,inp);assert V["exit_code"]==0 and D["inputs"][-1]==SRC_SHA
    met=json.loads(V["output"].splitlines()[1])
    assert met["remainingParts"]==19 and met["remainingWholeModes"]==8
    todo={(w["mode"][0],w["mode"][1],p["k"]):p for w in D["rows"] if w["box"]==3
           for p in w["parts"] if p["closure"] is None}
    assert set(todo)==TARGET
    rows=[];stats={};calls=0;replayPairs=0
    for (sh,g,k),B in todo.items():
        used=set()
        for seed in SEEDS:
            r=sample(B["lo"],B["hi"],seed)
            if tuple(r) in used:continue
            used.add(tuple(r))
            R=r+[O]*7
            tau=[[[0]*N for i in range(N)] for w in range(2)]
            for i,j in itertools.combinations(range(N),2):
                z=q(R[i],R[j]);assert z>=0
                for j0,a in enumerate(enclose(z)):
                    tau[j0][i][j]=tau[j0][j][i]=a
            L=graph(*chart[sh],g,tau[0]);U=graph(*chart[sh],g,tau[1])
            cert,_=assess(L,False);calls+=1;model=None;extra=None
            if cert is not None:
                extra,_=assess(L,True);calls+=1;assert extra is not None
                status="exact-point-excluded"
            else:
                high,p=assess(U,False);calls+=1
                if high is not None:status="unresolved-angle-rounding"
                else:
                    model=verified_model(R,p,tau[1],*chart[sh],g)
                    replayPairs+=model["verifiedPairs"]
                    status="actual-point-feasible"
                extra=high
            stats[status]=stats.get(status,0)+1
            rows.append({"role":[sh,g,k],"radii":r,"status":status,
                         "lowerCycle":cert,"secondExactRecipeOrUpper":extra,"actualPointModel":model})
    assert 1<=len(rows)<=36 and calls<=72
    print(json.dumps({"scope":"Fixed exactly sampled physical radii of three box3 parts only, no universal conclusion.",
       "inputs":[C730,C733,SRC_SHA],"stats":stats,"graphCalls":calls,"validatedModelPairs":replayPairs,
       "observedPoints":len(rows),"rows":rows,"elapsedSeconds":round(time.perf_counter()-beg,6)},sort_keys=True))
if __name__=="__main__":
    main()
