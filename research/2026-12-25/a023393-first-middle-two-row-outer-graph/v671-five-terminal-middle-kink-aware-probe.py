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


from collections import deque
CERT669="666f3064101817e2a653141fb0dbf80dbc8c0d3a710f29bd31ba98785a000447"
MAX_NODES,MAX_FLAT_EVALS,MAX_CORR_TRIALS,MAX_DEPTH=96,1380,560,7
SOFT_SECONDS=8
OUTER_BUFFER_THRESHOLD=5013-2000

def freeze_recipe(row):
    k,g,cycles,W,ratio,scores=row
    if ratio is None:return [k,g,cycles,W,None,min(scores)]
    # Reduce any weight descriptor without changing the strict open interval.
    low,high=map(F,ratio)
    simple=None
    for qn in range(2,33):
        pn=max(1,(low*qn).__floor__()+1)
        if pn<qn and low<F(pn,qn)<high:
            simple=(pn,qn-pn)
            break
    # Preserve exact recorded margin for primary weights; verifiers can elect
    # to reconstruct the smaller proved-in-interval pair separately.
    return [k,g,cycles,W,ratio,min(scores),simple]

def rank_axis(L,U,mode,atlas,quota):
    best=None;count=0
    for i in range(7):
        if U[i]-L[i]<2:continue
        assert count+2<=quota
        m=(U[i]+L[i])//2
        ql=U[:];ql[i]=m
        pr=L[:];pr[i]=m
        A=evaluate(L,ql,mode,atlas);B=evaluate(pr,U,mode,atlas)
        count+=2
        a,b=[{tuple(r) for r in z["survivors"]} for z in (A,B)]
        # Prefer fewer box-mode incidences and losses, then the wider rail.
        key=(len(a)+len(b),len(a|b),bool(a)+bool(b),L[i]-U[i],i)
        item=(key,i,m,ql,pr,A,B)
        if best is None or key<best[0]:
            best=item
    return best,count

def main():
    t=time.perf_counter()
    src=Path(sys.argv[1]).read_bytes()
    packet=sys.stdin.buffer.read()
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SOURCE_SHA
    assert len(packet)==28680 and hashlib.sha256(packet).hexdigest()==CERT669
    p=json.loads(packet);assert p["version"]=="V669" and p["sourceBasis"]==SOURCE_SHA
    C=charts(src);pi_cert()
    roots=p["pending"]
    assert len(roots)==5 and sum(len(x["modes"]) for x in roots)==14
    assert {(z["root"],*m) for z in roots for m in z["modes"]}=={(0,14,0),(0,14,4),(0,17,0),(0,17,4)}
    todo=deque((i,"",x["lo"]+[5013]*7,x["hi"]+[5013]*7,x["modes"],None)
                for i,x in enumerate(roots))
    meta={"processed":0,"flatEvaluations":0,"correlatedModeTrials":0,"correlatedGraphCalls":0,
          "resolvedByCorrelation":0,"splits":0,"thresholdSplits":0}
    records=[];leftover=[]
    def defer(r,route,L,U,modes,reason):
        if modes:
            leftover.append({"root":r,"path":route,"lo":L[:7],"hi":U[:7],"modes":modes,"stoppedBy":reason})
    while todo:
        if meta["processed"]>=MAX_NODES or time.perf_counter()-t>=SOFT_SECONDS:
            why="global-nodes" if meta["processed"]>=MAX_NODES else "soft-time"
            for r,route,L,U,modes,_ in todo:defer(r,route,L,U,modes,why)
            break
        r,route,L,U,modes,cached=todo.popleft()
        if not modes:continue
        meta["processed"]+=1
        if cached is None:
            assert meta["flatEvaluations"]<MAX_FLAT_EVALS
            A=evaluate(L,U,modes,C);meta["flatEvaluations"]+=1
        else:A=cached
        y,z=A["lo"]+[5013]*7,A["hi"]+[5013]*7
        current=A["survivors"]
        rec={"root":r,"path":route,"incomingLo":L[:7],"incomingHi":U[:7],"flat":A,
             "correlated":[],"corners":0,"split":None,"retained":current}
        if current and route and meta["correlatedModeTrials"]+len(current)<=MAX_CORR_TRIALS:
            w=probe(y,z,current,C)
            rec["corners"]=w["cornerCount"]
            rec["correlated"]=[freeze_recipe(c) for c in w["certified"]]
            meta["correlatedModeTrials"]+=len(current)
            meta["correlatedGraphCalls"]+=w["counts"]["candidateCalls"]
            meta["resolvedByCorrelation"]+=len(w["certified"])
            current=[[m,g] for m,g,*_ in w["residual"]]
            rec["retained"]=current
        if current:
            if len(route)>=MAX_DEPTH or meta["flatEvaluations"]+14>MAX_FLAT_EVALS:
                defer(r,route,y,z,current,"depth-or-flat-cap");rec["pending"]=True
            elif time.perf_counter()-t>=SOFT_SECONDS:
                defer(r,route,y,z,current,"soft-time");rec["pending"]=True
            else:
                critical=[j for j in (2,3) if y[j]<OUTER_BUFFER_THRESHOLD<z[j]]
                if critical:
                    # Split at the zero-to-positive outer buffer threshold
                    # rather than crossing a nonconcave transition in a term.
                    ax=max(critical,key=lambda j:(z[j]-y[j],-j))
                    cut=OUTER_BUFFER_THRESHOLD
                    h0=z[:];h0[ax]=cut
                    l1=y[:];l1[ax]=cut
                    a=evaluate(y,h0,current,C);b=evaluate(l1,z,current,C)
                    choose=(None,ax,cut,h0,l1,a,b);n=2
                    rec["rule"]="outer-buffer-kink"
                    meta["thresholdSplits"]+=1
                else:
                    choose,n=rank_axis(y,z,current,C,MAX_FLAT_EVALS-meta["flatEvaluations"])
                    rec["rule"]="midpoint"
                meta["flatEvaluations"]+=n
                if choose is None:
                    defer(r,route,y,z,current,"integer-unit-width");rec["pending"]=True
                else:
                    _,ax,cut,h0,l1,v0,v1=choose
                    rec["split"]=[ax,cut]
                    meta["splits"]+=1
                    todo.extend(((r,route+"L",y,h0,current,v0),(r,route+"R",l1,z,current,v1)))
        records.append(rec)
    assert meta["processed"]==len(records)<=MAX_NODES
    assert meta["flatEvaluations"]<=MAX_FLAT_EVALS and meta["correlatedModeTrials"]<=MAX_CORR_TRIALS
    terminal_modes={(roots[x["root"]]["root"],*m) for x in leftover for m in x["modes"]}
    st={"originalRootModes":4,"remainingOriginalRootModes":len(terminal_modes),
        "remainingBranchModes":sum(len(x["modes"]) for x in leftover),"remainingLeaves":len(leftover),
        "completeMiddleConditionalAtlas":not leftover}
    print(json.dumps({"version":"V671","scope":"Only five exact prior terminal middle-band boxes/four original modes. Kink-aware guarded exact geometry, not Lean",
         "sourceBasis":SOURCE_SHA,"priorCertificateSha256":CERT669,"count":st,"caseCaps":meta,
         "internalSeconds":round(time.perf_counter()-t,6),"rows":records,"pending":leftover},separators=(",",":"),sort_keys=True))

if __name__=="__main__":
    main()
