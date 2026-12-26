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

def root_once(row,cc):
    unknown=row["survivors"]
    L=row["lo"]+[5013]*7; H=row["hi"]+[5013]*7
    init=evaluate(L,H,unknown,cc)
    lt=init["lo"]+[5013]*7; rt=init["hi"]+[5013]*7
    rest=init["survivors"]
    if not rest:
        return {"band":row["band"],"inputLo":row["lo"],"inputHi":row["hi"],
                "inputModes":len(unknown),"baselineNormalization":init,
                "possibleAxisScores":[],"best":None,"pendingLeaves":0,"pendingModeLeaves":0,"stillGloballyUnresolved":0}
    choices=[]
    for i in range(7):
        if rt[i]-lt[i]<2:
            continue
        m=(lt[i]+rt[i])//2
        h=rt[:];h[i]=m
        l=lt[:];l[i]=m
        A=evaluate(lt,h,rest,cc); B=evaluate(l,rt,rest,cc)
        ua,ub=[set(tuple(z) for z in x["survivors"]) for x in (A,B)]
        score=(len(ua)+len(ub),len(ua|ub),-int(rt[i]-lt[i]),i)
        choices.append([score,i,m,A,B])
    if choices:
        score,ax,cut,A,B=min(choices,key=lambda o:o[0])
        best={"axis":ax,"cut":cut,"left":A,"right":B}
        leaves=bool(A["survivors"])+bool(B["survivors"])
        remain=score[0]; global_remaining=score[1]
    else:
        best=None;leaves=1;remain=len(rest);global_remaining=len(rest)
    return {"band":row["band"],"inputLo":row["lo"],"inputHi":row["hi"],
            "inputModes":len(unknown),"baselineNormalization":init,
            "possibleAxisScores":[[i,m,z[0],z[1]] for z,i,m,_,_ in choices],
            "best":best,"pendingLeaves":leaves,"pendingModeLeaves":remain,"stillGloballyUnresolved":global_remaining}

def main():
    begin=time.perf_counter()
    source=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(source).hexdigest()==SOURCE_SHA
    stream=sys.stdin.buffer.read()
    assert len(stream)==23300 and hashlib.sha256(stream).hexdigest()==CERT_SHA
    cert=json.loads(stream);assert cert["version"]=="V656"
    pi_cert()
    cc=charts(source)
    roots=[x for x in cert["finiteData"] if x["survivors"]]
    assert len(roots)==8 and sum(len(x["survivors"]) for x in roots)==94
    output=[root_once(x,cc) for x in roots]
    details=[{"band":b,"roots":sum(x["band"]==b for x in output),
            "inputModes":sum(x["inputModes"] for x in output if x["band"]==b),
            "remainingBranches":sum(x["pendingLeaves"] for x in output if x["band"]==b),
            "remainingBranchModes":sum(x["pendingModeLeaves"] for x in output if x["band"]==b),
            "originalModesStillUnresolved":sum(x["stillGloballyUnresolved"] for x in output if x["band"]==b)}
           for b in range(2)]
    print(json.dumps({"scope":"one fixed candidate bisection depth on 94 earlier survivor modes; only within selected partitions, no Lean or full-band claim",
        "sourceBasis":SOURCE_SHA,"priorCertificateSha256":CERT_SHA,"newProofRows":output,
        "counts":details,"angleEndpoints":tick.cache_info().currsize,
        "internalSeconds":round(time.perf_counter()-begin,6)},sort_keys=True))

if __name__=="__main__":
    main()
