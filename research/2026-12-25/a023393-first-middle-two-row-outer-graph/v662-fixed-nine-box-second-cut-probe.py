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


V660_SHA="70f6328bf54a273a05e5011e995e7154c968b752716bffe815af1b5d182da2f2"
EVALUATION_CAP=135
LAYOUT_TRIAL_CAP=915
observed_evaluations=0
layout_trials=0

def attempt(L,U,ms,C):
    global observed_evaluations,layout_trials
    observed_evaluations+=1;layout_trials+=len(ms)
    assert observed_evaluations<=EVALUATION_CAP and layout_trials<=LAYOUT_TRIAL_CAP
    return evaluate(L,U,ms,C)

def child_modes(box):
    return {tuple(z) for z in box["survivors"]}

def step(parent,leg,box,C):
    modes=box["survivors"]
    L=box["lo"]+[5013]*7; U=box["hi"]+[5013]*7
    Z=attempt(L,U,modes,C)
    lo=Z["lo"]+[5013]*7;hi=Z["hi"]+[5013]*7
    rest=Z["survivors"]
    chosen=None
    scores=[]
    for j in range(7):
        if not rest or hi[j]-lo[j]<2:continue
        m=(lo[j]+hi[j])//2
        leftU=hi[:];leftU[j]=m
        rightL=lo[:];rightL[j]=m
        A=attempt(lo,leftU,rest,C);B=attempt(rightL,hi,rest,C)
        left,right=child_modes(A),child_modes(B)
        score=(len(left|right),len(left)+len(right),bool(left)+bool(right),lo[j]-hi[j],j)
        scores.append([j,m,*score[:3]])
        if score[0]<len(rest) or score[2]<2:
            if chosen is None or score<chosen[0]:
                chosen=(score,{"axis":j,"cut":m,"left":A,"right":B})
    if chosen is None:
        remain=child_modes(Z);remaining=[Z] if remain else []
    else:
        _,split=chosen
        remaining=[split[side] for side in ("left","right") if split[side]["survivors"]]
        remain=set().union(*(child_modes(r) for r in remaining))
    return ({"band":parent["band"],"ancestorLo":parent["inputLo"],"ancestorHi":parent["inputHi"],
       "priorLeg":leg,"inputLo":box["lo"],"inputHi":box["hi"],"inputModes":len(modes),
       "baselineNormalization":Z,"best":None if chosen is None else chosen[1],"scores":scores,
       "pendingLeaves":len(remaining),"pendingModeLeaves":sum(len(z["survivors"]) for z in remaining),
       "retainedModes":[list(m) for m in sorted(remain)]},remain)

def main():
    start=time.perf_counter()
    src=Path(sys.argv[1]).read_bytes()
    packet=sys.stdin.buffer.read()
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SOURCE_SHA
    assert len(packet)==14489 and hashlib.sha256(packet).hexdigest()==V660_SHA
    d=json.loads(packet)
    assert d["version"]=="V660" and d["sourceBasis"]==SOURCE_SHA and d["priorCertificateSha256"]==CERT_SHA
    pi_cert();C=charts(src)
    rows=[(r,side,r["best"][side]) for r in d["newProofRows"] if r["best"] is not None
          for side in ("left","right") if r["best"][side]["survivors"]]
    assert len(rows)==9 and sum(len(b["survivors"]) for _,_,b in rows)==61
    assert len({(r["band"],tuple(r["inputLo"]),tuple(r["inputHi"]),m,g)
                for r,_,b in rows for m,g in b["survivors"]})==59
    stages=[]
    original=[set(),set()]
    for parent,side,box in rows:
        proof,modes=step(parent,side,box,C)
        stages.append(proof)
        original[parent["band"]].update((tuple(parent["inputLo"]),tuple(parent["inputHi"]),*m) for m in modes)
    stats=[{"band":b,"inputBranches":sum(x["band"]==b for x in stages),
       "inputBranchModes":sum(x["inputModes"] for x in stages if x["band"]==b),
       "remainingBranches":sum(x["pendingLeaves"] for x in stages if x["band"]==b),
       "remainingBranchModes":sum(x["pendingModeLeaves"] for x in stages if x["band"]==b),
       "originalModesStillUnresolved":len(original[b])} for b in range(2)]
    print(json.dumps({"version":"V662","sourceBasis":SOURCE_SHA,"priorCertificateSha256":V660_SHA,
       "scope":"Fixed one-depth evaluation on nine immutable V660 children; only chosen closed partition is certificate; remaining modes not actual configurations or Lean results.",
       "counts":stats,"proofRows":stages,"rectangleEvaluations":observed_evaluations,"layoutTrials":layout_trials,
       "endpointCount":tick.cache_info().currsize,"internalSeconds":round(time.perf_counter()-start,6)},sort_keys=True))

if __name__=="__main__":
    main()
