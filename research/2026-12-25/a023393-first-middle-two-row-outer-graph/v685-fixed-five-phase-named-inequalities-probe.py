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


RES680="ebb5a6d4b2895b497ae25b4033b5cf18dd22ed31ffaead5bdb5c8ecaabe42add"

def portfolio(sh,g):
    assert sh in (14,17) and g in (0,4)
    h,c,a,b,d=(6,4,2,3,5) if sh==14 else (6,4,3,2,5)
    low,large,R,O=0,1,7,8
    delta=(R,O)
    gamma=lambda r:(r,R)
    lp=[(a,low),(low,large),(large,c)]
    rp=[(b,low),(low,large),(large,d)]
    side,other=(b,d) if g==0 else (a,c)
    side_low=[(h,large),(low,large),(low,side),gamma(side),gamma(h)]
    rows=[("left-inner",lp+[(c,a)]),("left-outer",lp+[gamma(c),gamma(a),delta]),
          ("right-inner",rp+[(b,d)]),("right-outer",rp+[gamma(b),gamma(d),delta]),
          ("side-direct",side_low+[delta,delta]),("side-flank",side_low+[delta,gamma(other),gamma(other)])]
    overhead=[[delta]*5,[gamma(h)]*2+[delta]*4,
        [gamma(h)]*2+[gamma(c)]*2+[delta]*3,
        [gamma(h)]*2+[gamma(d)]*2+[delta]*3,
        [gamma(h)]*2+[gamma(c)]*2+[gamma(d)]*2+[delta]*2]
    for lab,p in (("direct",[(a,b)]),("low",[(a,low),(low,b)])):
        for j,T0 in enumerate(overhead):
            rows.append((lab+"-central-"+str(j),p+[gamma(a),gamma(b)]+T0))
    assert len(rows)==16 and len({a for a,_ in rows})==16
    return rows

def check(cell):
    L=cell["lo"]+[5013]*7;U=cell["hi"]+[5013]*7
    assert L[2]>=2926 and U[0]<=1200 and U[1]<=1700 and L[6]>=3785
    base,safe=flat_and_safe(L,U)
    verts=list(product(*(tuple(dict.fromkeys((a,b))) for a,b in zip(L,U))))
    assert 1<=len(verts)<=128
    E=[edgeangles(r,base,safe) for r in verts]
    cert=[];rem=[];mixes=0
    for sh,g in cell["unresolved"]:
        bank=portfolio(sh,g)
        vs=[[sum(D[a][b] for a,b in edges)-T for D in E] for _,edges in bank]
        assert len(vs)==16
        minima=[min(v) for v in vs]
        best=max(range(len(vs)),key=lambda k:minima[k])
        if minima[best]>0:
            lab,j=bank[best]
            cert.append([sh,g,[lab],[1],None,minima[best]])
            continue
        picked=None
        for i,j in combinations(range(16),2):
            W=feasible_ratio(vs[i],vs[j]);mixes+=1
            if W is None:continue
            a,b,lo,hi=W
            score=min(a*u+b*v for u,v in zip(vs[i],vs[j]))
            value=F(score,a+b)
            if picked is None or value>picked[0]:
                picked=value,[sh,g,[bank[i][0],bank[j][0]],[a,b],[lo,hi],score]
        if picked is not None:
            cert.append(picked[1])
        else:
            f=min(range(len(verts)),key=lambda k:max(v[k] for v in vs))
            rem.append([sh,g,bank[best][0],minima[best],f,max(v[f] for v in vs)])
    return {"root":cell["root"],"path":cell["path"],"lo":cell["lo"],"hi":cell["hi"],
       "certified":cert,"unresolved":rem,"cornerCount":len(verts),"mixPairs":mixes}

def main():
    t=time.perf_counter()
    raw=Path(sys.argv[1]).read_bytes();p=sys.stdin.buffer.read()
    assert len(raw)==521116 and hashlib.sha256(raw).hexdigest()==SOURCE_SHA
    assert len(p)==8338 and hashlib.sha256(p).hexdigest()==RES680
    z=json.loads(p)
    assert z["version"]=="V680" and z["sourceBasis"]==SOURCE_SHA
    prev=[r for r in z["rows"] if r["unresolved"]]
    assert len(prev)==8 and sum(len(r["unresolved"]) for r in prev)==21
    C=charts(raw);pi_cert()
    assert C[14]==((4,2,3,5),(0,2,3,5)) and C[17]==((4,3,2,5),(0,2,3,5))
    result=[check(r) for r in prev]
    solved=sum(len(r["certified"]) for r in result)
    held=[tuple(x[:2]) for r in result for x in r["unresolved"]]
    pairs=sum(r["mixPairs"] for r in result)
    assert pairs<=2520 and solved+len(held)==21
    print(json.dumps({"version":"V685","sourceBasis":SOURCE_SHA,"priorCertificateSha256":RES680,
       "scope":"Only the 16 named V684 geometric bounds and fixed pairs; no graph search, split, or Lean.",
       "counts":{"closedIncidences":solved,"mixedClosures":sum(len(x[2])==2 for r in result for x in r["certified"]),
           "remainingIncidences":len(held),"remainingOriginalModes":len(set(held)),"exactMixtureTrials":pairs},
       "rows":result,"seconds":round(time.perf_counter()-t,6)},separators=(",",":"),sort_keys=True))

if __name__=="__main__":
    main()
