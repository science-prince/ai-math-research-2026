# Fixed nonadaptive signed-angle graph test for first/middle high-shell roots.
from fractions import Fraction as F
from functools import cache
import json
import time
from itertools import combinations
from pathlib import Path
import re
import hashlib
import sys

E,K,BASE=3195,3796,2000
L,U,STEP=1420,1960,40
T,P,D=10**6,3141592654,10**15
D2,D4,D6=D**2,D**4,D**6
assert BASE*E>=E*E-4*10**6 and BASE>U

def atan_bounds(z,n):
    lo=sum(((-1)**j*z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    hi=lo+(-1)**n*z**(2*n+1)/F(2*n+1)
    return min(lo,hi),max(lo,hi)

def pi_cert():
    x,y=F(1,5),F(1,239)
    z=2*x/(1-x*x); z=2*z/(1-z*z)
    assert (z-y)/(1+z*y)==1 and 4*x<1
    a,b=atan_bounds(x,12); c,d=atan_bounds(y,6)
    lo,hi=16*a-4*d,16*b-4*c
    assert F(3141592653,10**9)<lo<hi<F(P,10**9)<4

def q(x,y):
    return F(x*x+y*y-4*10**6,2*x*y)

def over(L,H,Y):
    assert 0<L<=H<=Y
    return max(q(L,Y),q(H,Y))

@cache
def cos_low(m):
    assert 0<=m<=T//2
    x=(P*m)**2
    return F(720*D6-360*D4*x+30*D2*x*x-x*x*x,720*D6)

@cache
def tick(z):
    if z<=0:return T//2
    if z>=1:return 0
    l,h=0,T//2+1
    while l+1<h:
        m=(l+h)//2
        if cos_low(m)>=z:l=m
        else:h=m
    return l

SOURCE_SHA="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
ACTUAL_BANDS=((3740,3785,3034,3107,3195),(3785,3793,3031,3090,3183))
LOW_A=((1000,1200),(1200,1420))
LOW_B=((1414,1550),(1550,1700),(1700,1850))
TAGS=((2,0),(2,4))
N=14

def charts(raw):
    text=raw.decode("utf8")
    assert text.count("def shapeAtlas : List (List Nat × List Nat) :=")==1
    shapes=text.split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    cs=re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",shapes)
    records=[]
    for lab,slots in cs:
        p=tuple(map(int,lab.split(","))); s=tuple(map(int,slots.split(",")))
        assert p[0]==6 and sorted(p[1:])==[2,3,4,5] and s[0]==0
        z=s[1:]; assert z in [(0,1,3,5),(0,2,3,5),(0,2,4,5)]
        records.append((p[1:],z))
    assert len(records)==len(set(records))==18
    return records

def cap_box(lo,hi):
    assert len(lo)==len(hi)==N
    assert all(lo[i]<=lo[i+1] and hi[i]<=hi[i+1] for i in range(N-1))
    z=[[-1]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            x=over(lo[i],hi[i],hi[j])
            if x<0:
                return None,[i,j,str(x)]
            z[i][j]=z[j][i]=tick(x)
    return z,None

def edge_set(m,slot,bside,z):
    # No arbitrary comparisons between low and outer phases are imposed.
    inn=[6,1,m[0],m[1],0,m[2],m[3]] if bside==0 else [6,m[0],m[1],0,m[2],m[3],1]
    backbone=[6]
    for j in range(7):
        backbone.append(7+j)
        backbone.extend(x for x,s in zip(m,slot) if s==j)
    assert len(set(backbone))==12 and len(set(inn))==7
    d={}
    for ordering in (inn,backbone):
        for i,j in combinations(ordering,2):
            a,b=z[i][j],z[i][j]-T
            if (i,j) in d:
                assert d[i,j]==a and d[j,i]==b
            else:
                d[i,j]=a
                d[j,i]=b
    return d

def positive_cycle(edges):
    dist=[0]*N; pred=[None]*N
    for phase in range(N):
        changed=None
        for (i,j),w in edges.items():
            if dist[j]<dist[i]+w:
                dist[j]=dist[i]+w;pred[j]=i;changed=j
        if changed is None:return None
    p=changed
    for _ in range(N):
        p=pred[p];assert p is not None
    q=[p]; v=pred[p]
    while v!=p:
        assert v is not None and v not in q and len(q)<N
        q.append(v);v=pred[v]
    q.reverse()
    ws=[edges[q[i],q[(i+1)%len(q)]] for i in range(len(q))]
    margin=sum(ws)
    assert margin>0
    return [q,ws,margin]

def actual_cells():
    for place,(r6lo,r6hi,r2hi,r3hi,r5hi) in enumerate(ACTUAL_BANDS):
        for a0,a1 in LOW_A:
            for b0,b1 in LOW_B:
                # Adjust to closed sorted radius rectangle without losing any ordered point.
                lo=[a0,max(a0,b0),2193,2635,2828,3113,r6lo]+[5013]*7
                hi=[min(a1,b1),b1,r2hi,r3hi,r5hi,r5hi,r6hi]+[5013]*7
                assert all(x<=y for x,y in zip(lo,hi))
                yield place,lo,hi

from math import isqrt
CERT_SHA="45e409b14fc198f8280aa692791bcb874749595e75c3ce7db906e59ca157ca47"

def normalized(lo,hi):
    a,b=list(lo),list(hi)
    for i in range(1,N):
        a[i]=max(a[i],a[i-1])
    for i in range(N-2,-1,-1):
        b[i]=min(b[i],b[i+1])
    a[0]=max(a[0],isqrt(max(0,4*10**6-b[1]**2)))
    a[1]=max(a[1],isqrt(max(0,4*10**6-b[0]**2)))
    for i in range(1,N):
        a[i]=max(a[i],a[i-1])
    empties=[i for i in range(N) if a[i]>b[i]]
    return a,b,empties

def evaluate(lo,hi,modes,cc):
    lo,hi,empty=normalized(lo,hi)
    if empty:
        return {"lo":lo[:7],"hi":hi[:7],"closedOrdered":empty,"witnesses":[],"survivors":[]}
    z,rad=cap_box(lo,hi)
    if rad:
        return {"lo":lo[:7],"hi":hi[:7],"closedRadial":rad,"witnesses":[],"survivors":[]}
    passes=[]; unresolved=[]
    for i,g in modes:
        mm,ss=cc[i]
        result=positive_cycle(edge_set(mm,ss,g,z))
        if result:passes.append([i,g,*result])
        else:unresolved.append([i,g])
    return {"lo":lo[:7],"hi":hi[:7],"witnesses":passes,"survivors":unresolved}



from itertools import product
V662_SHA="41af098214586e7de84fa821600b59c27ee72d5d7115f488b966d790aa2a4ae0"
MAX_BOXES,MAX_MODES,MAX_CORNERS,MAX_RECIPES=8,53,128,2

def flat_and_safe(L,U):
    base,rad=cap_box(L,U)
    assert rad is None
    safe={(i,j) for i,j in combinations(range(N),2) if max(U[i]-L[j],U[j]-L[i])<=2000}
    return base,safe

def edgeangles(r,flat,safe):
    z=[list(row) for row in flat]
    for a,b in safe:
        z[a][b]=z[b][a]=tick(q(r[a],r[b]))
    return z

def scorevector(cycle,C,rs,flat,safe):
    phase=[(a,cycle[(i+1)%len(cycle)]) for i,a in enumerate(cycle)]
    flat_edges=[(a,b) for a,b in phase if tuple(sorted((a,b))) not in safe]
    curved=[(a,b) for a,b in phase if tuple(sorted((a,b))) in safe]
    offsets=sum(C[a,b] < 0 for a,b in phase)
    o=sum(flat[a][b] for a,b in flat_edges)-T*offsets
    return [o+sum(az[a][b] for a,b in curved) for az in rs]

def feasible_ratio(A,B):
    low,high=F(0),F(1)
    for a,b in zip(A,B):
        delta=a-b
        if delta>0:low=max(low,F(-b,delta))
        elif delta<0:high=min(high,F(-b,delta))
        elif b<=0:return None
    if low>=high:return None
    w=(low+high)/2
    aa,bb=w.numerator,w.denominator-w.numerator
    v=[aa*a+bb*b for a,b in zip(A,B)]
    assert aa>0 and bb>0 and min(v)>0
    return [aa,bb,F(low).__str__(),F(high).__str__()]

def probe(L,U,modes,atlas):
    flat,safe=flat_and_safe(L,U)
    xs=[tuple(dict.fromkeys((x,y))) for x,y in zip(L,U)]
    pts=list(product(*xs))
    assert 1<=len(pts)<=MAX_CORNERS and pts[-1]==tuple(U)
    arr=[edgeangles(r,flat,safe) for r in pts]
    fixed_ones=[[1 if i!=j else -1 for j in range(N)] for i in range(N)]
    mid=[(a+b)//2 for a,b in zip(L,U)]
    B=edgeangles(mid,flat,safe)
    cert=[]; residual=[]
    counters={"candidateCalls":0,"midCycle":0,"alternateCycle":0,"single":0,"paired":0}
    for sh,g in modes:
        m,s=atlas[sh]
        orient=edge_set(m,s,g,fixed_ones)
        recipes=[];vectors=[]
        old=positive_cycle(edge_set(m,s,g,B))
        counters["candidateCalls"]+=1
        if old is None:
            worst=len(pts)-1
        else:
            c,_,_=old
            v=scorevector(c,orient,arr,flat,safe)
            recipes.append(c);vectors.append(v)
            counters["midCycle"]+=1
            worst=min(range(len(pts)),key=v.__getitem__)
            if v[worst]>0:
                counters["single"]+=1
                cert.append([sh,g,[c],[1],None,v])
                continue
        nxt=positive_cycle(edge_set(m,s,g,arr[worst]))
        counters["candidateCalls"]+=1
        if nxt:
            c,_,_=nxt
            v=scorevector(c,orient,arr,flat,safe)
            recipes.append(c);vectors.append(v)
            counters["alternateCycle"]+=1
            if min(v)>0:
                counters["single"]+=1
                cert.append([sh,g,[c],[1],None,v])
                continue
        assert len(vectors)<=MAX_RECIPES
        if len(vectors)==2:
            mixture=feasible_ratio(*vectors)
            if mixture:
                a,b,lo,hi=mixture
                vals=[a*u+b*v for u,v in zip(*vectors)]
                assert min(vals)>0
                counters["paired"]+=1
                cert.append([sh,g,recipes,[a,b],[lo,hi],vals])
                continue
        # The selected sample/candidate failures say nothing about geometry.
        residual.append([sh,g,[min(v) for v in vectors],worst])
    assert len(cert)+len(residual)==len(modes) and counters["candidateCalls"]<=MAX_RECIPES*len(modes)
    return {"certified":cert,"residual":residual,"cornerCount":len(pts),"safePairs":len(safe),
            "counts":counters}



CUT671_SHA="919ce9dcb2d0089994c0b6ba7d1c63d303b9b52bee41466f2b97784d42260a33"
DEN_C=10**10
MAX_FILL=4

@cache
def log_low(x,A):
    u=F(x-A,x+A)
    S=2*sum((u**(2*j+1)/F(2*j+1) for j in range(4)),F(0))
    R=2*abs(u)**9/(9*(1-u*u))
    return S-R

def minorant_param(a,b,L,U):
    al,bl,au,bu=L[a],L[b],U[a],U[b]
    if al*al+bl*bl<4*10**6 or au+2000<=bl:
        return None
    largest=2000+au-bl
    dl=max(0,bl-au)
    Pupper=F(P,10**9)
    Q=F((2000+dl)*DEN_C**2,au*bu*largest)/(Pupper**2)
    n=isqrt(Q.numerator//Q.denominator)
    c=F(n,DEN_C)
    assert (Pupper*c)**2*au*bu*largest<=2000+dl
    assert (Pupper*F(n+1,DEN_C))**2*au*bu*largest>2000+dl
    A=(al+au)//2
    return None if n==0 else (n,A)

@cache
def affine_tick(a,b,n,A):
    q=F(n,DEN_C)*(2000+A*(1+log_low(a,A))-b)*T
    return q.__floor__()

def candidate(r,flat,safe,pairs):
    out=edgeangles(r,flat,safe)
    for (a,b),(n,A) in pairs.items():
        out[a][b]=out[b][a]=max(flat[a][b],affine_tick(r[a],r[b],n,A))
    return out

def fixed_recipe(cy,orientation,matrix,flat,safe,pars,pts,sample):
    xy=list(zip(cy,cy[1:]+cy[:1]))
    v=scorevector(cy,orientation,matrix,flat,safe)
    use=sorted({tuple(sorted(ab)) for ab in xy if tuple(sorted(ab)) in pars},
               key=lambda t:(-affine_tick(sample[t[0]],sample[t[1]],*pars[t])+flat[t[0]][t[1]],t))[:MAX_FILL]
    diffs=[]
    for a,b in use:
        occurrences=sum(tuple(sorted(z))==(a,b) for z in xy)
        d=[occurrences*(affine_tick(r[a],r[b],*pars[a,b])-flat[a][b]) for r in pts]
        diffs.append(d)
    best=None;seen=0
    for mask in range(1<<len(use)):
        added=[d for j,d in enumerate(diffs) if (mask>>j)&1]
        vv=[old+sum(a[at] for a in added) for at,old in enumerate(v)]
        used=[list(q) for j,q in enumerate(use) if (mask>>j)&1]
        value=(min(vv),sum(vv),-len(used))
        if best is None or value>best[0]:best=(value,cy,used,vv,v)
        seen+=1
    return best,seen

def closure(cell,atlas):
    L=cell["lo"]+[5013]*7;U=cell["hi"]+[5013]*7
    L,U,empty=normalized(L,U)
    if empty:
        return {"orderedFlag":empty,"normalizedLo":L[:7],"normalizedHi":U[:7],
                "certified":[],"residual":[],"graphCalls":0,"representationTrials":0,"affinePairs":0}
    base,flag=cap_box(L,U)
    if flag:
        return {"arithmeticFlag":flag,"normalizedLo":L[:7],"normalizedHi":U[:7],
                "certified":[],"residual":[],"graphCalls":0,"representationTrials":0,"affinePairs":0}
    safe={(a,b) for a,b in combinations(range(N),2) if max(U[a]-L[b],U[b]-L[a])<=2000}
    pars={(a,b):p for a,b in combinations(range(N),2) if (a,b) not in safe
          and (p:=minorant_param(a,b,L,U)) is not None}
    pts=list(product(*[tuple(dict.fromkeys((a,b))) for a,b in zip(L,U)]))
    assert 1<=len(pts)<=128
    mat=[edgeangles(r,base,safe) for r in pts]
    mid=[(a+b)//2 for a,b in zip(L,U)]
    initial=candidate(mid,base,safe,pars)
    ones=[[1 if a!=b else -1 for b in range(N)] for a in range(N)]
    cert=[];pending=[];calls=trials=0
    for sh,g in cell["modes"]:
        mm,ss=atlas[sh];orientation=edge_set(mm,ss,g,ones)
        A=positive_cycle(edge_set(mm,ss,g,initial));calls+=1
        if A is not None:
            first,trial=fixed_recipe(A[0],orientation,mat,base,safe,pars,pts,mid)
            trials+=trial
            worst=min(range(len(pts)),key=first[3].__getitem__)
            if first[0][0]>0:
                cert.append([sh,g,[[first[1],first[2]]],[1],None,first[0][0],min(first[4])]);continue
        else:
            first=None;worst=len(pts)-1
        r=pts[worst]
        B=positive_cycle(edge_set(mm,ss,g,candidate(r,base,safe,pars)));calls+=1
        if B is not None:
            second,trial=fixed_recipe(B[0],orientation,mat,base,safe,pars,pts,r)
            trials+=trial
            if second[0][0]>0:
                cert.append([sh,g,[[second[1],second[2]]],[1],None,second[0][0],min(second[4])]);continue
        else:second=None
        if first is not None and second is not None:
            W=feasible_ratio(first[3],second[3])
            if W:
                a,b,l,h=W
                new=min(a*u+b*v for u,v in zip(first[3],second[3]))
                old=min(a*u+b*v for u,v in zip(first[4],second[4]))
                assert new>0
                cert.append([sh,g,[[first[1],first[2]],[second[1],second[2]]],[a,b],[l,h],new,old])
                continue
        pending.append([sh,g,None if first is None else first[0][0],None if second is None else second[0][0]])
    return {"certified":cert,"residual":pending,"graphCalls":calls,"cornerCount":len(pts),
            "representationTrials":trials,"affinePairs":len(pars),"normalizedLo":L[:7],"normalizedHi":U[:7]}

def diagnostic_control():
    L=[1000]*N; U=[1000]*N
    L[2],U[2]=2969,3031
    L[7]=U[7]=5013
    n,A=minorant_param(2,7,L,U)
    bad,good=(affine_tick(k,5013,n,A) for k in (2969,3031))
    assert bad<0<good<=tick(q(3031,5013))
    return {"smallRadiusEndpoints":[2969,3031],"outerRadius":5013,"cNumerator":n,"cDenominator":DEN_C,
            "tangentAnchor":A,"minorantLowerTicks":[bad,good],"exactUpperEndLowerTick":tick(q(3031,5013))}

def main():
    t=time.perf_counter()
    p=sys.stdin.buffer.read();s=Path(sys.argv[1]).read_bytes()
    assert len(p)==43886 and hashlib.sha256(p).hexdigest()==CUT671_SHA
    assert len(s)==521116 and hashlib.sha256(s).hexdigest()==SOURCE_SHA
    z=json.loads(p)
    assert z["version"]=="V671" and z["sourceBasis"]==SOURCE_SHA
    cells=z["pending"]
    assert len(cells)==20 and sum(len(x["modes"]) for x in cells)==50
    pi_cert();C=charts(s);one=diagnostic_control()
    allrows=[]
    for box in cells:
        R=closure(box,C)
        allrows.append({**box,**R})
    gp=sum(x["graphCalls"] for x in allrows);rep=sum(x["representationTrials"] for x in allrows)
    assert gp<=100 and rep<=1600
    done=sum(len(x["certified"]) for x in allrows)
    rad=sum(len(x["modes"]) for x in allrows if "arithmeticFlag" in x)
    ordered=sum(len(x["modes"]) for x in allrows if "orderedFlag" in x)
    genuinely=sum(w[-1]<=0 for x in allrows for w in x["certified"])
    rem=sum(len(x["residual"]) for x in allrows)
    assert done+rad+ordered+rem==50
    orig={tuple(w[:2]) for row in allrows for w in row["residual"]}
    assert orig<={(14,0),(14,4),(17,0),(17,4)}
    print(json.dumps({"version":"V676","sourceBasis":SOURCE_SHA,"priorCertificateSha256":CUT671_SHA,
      "scope":"Only immutable V671 terminal cells; fixed masks at all corners; no splits, no Lean",
      "counts":{"newAngularCertificates":done,"genuinelyNeedAffine":genuinely,"acuteClosed":rad,"orderClosed":ordered,
         "remainingBranchModes":rem,"remainingOriginalModes":len(orig),"graphCalls":gp,"representationTrials":rep},
      "diagnosticControl":one,"elapsedSeconds":round(time.perf_counter()-t,6),"rows":allrows},
      separators=(",",":"),sort_keys=True))

if __name__=="__main__":
    main()
