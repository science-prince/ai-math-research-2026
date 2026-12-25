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


CUT676_SHA="e35c71ef31b5cd497fde3fe7b899f89693c5187ef17adf826bbdc597b269779b"
AXES=(0,2,3)

def quadratic_min(A,B,C):
    if min(A,C)<=0:return None
    if B<0 and B*B>=4*A*C:return None
    a2=A-B+C;a1=B-2*A
    opt=min(F(A),F(C))
    if a2>0:
        t=F(-a1,2*a2)
        if 0<t<1:opt=min(opt,F(A)+t*a1+t*t*a2)
    assert opt>0
    return opt

def test_axis(ax,lo,hi,pts,context,shape,g):
    flat,safe,mat,look,cc,_=context
    m,s=cc[shape]
    orient=edge_set(m,s,g,context[-1])
    mid=[(l+u)//2 for l,u in zip(lo,hi)]
    left=[i for i,r in enumerate(pts) if r[ax]==lo[ax]]
    right=[i for i,r in enumerate(pts) if r[ax]==hi[ax]]
    assert len(left)==len(right) and len(left)+len(right)==len(pts)
    ids=[]
    for i in left:
        z=list(pts[i]);z[ax]=hi[ax]
        ids.append((i,look[tuple(z)]))
    assert set(j for _,j in ids)==set(right)
    calls=0
    sides=[]
    for end,positions in zip((lo[ax],hi[ax]),(left,right)):
        z=mid[:];z[ax]=end
        cy=positive_cycle(edge_set(m,s,g,edgeangles(z,flat,safe)));calls+=1
        if cy is None:
            match=positions[-1]
            cy2=positive_cycle(edge_set(m,s,g,mat[match]));calls+=1
            if cy2 is None:return None,calls
            cy=cy2
            v=scorevector(cy[0],orient,mat,flat,safe)
            if min(v)>0:return ["single",[[cy[0],min(v)]],None,None],calls
            candidates=[(cy[0],v)]
        else:
            v=scorevector(cy[0],orient,mat,flat,safe)
            if min(v)>0:return ["single",[[cy[0],min(v)]],None,None],calls
            candidates=[(cy[0],v)]
            idx=min(positions,key=v.__getitem__)
            cy2=positive_cycle(edge_set(m,s,g,mat[idx]));calls+=1
            if cy2 is not None and cy2[0]!=cy[0]:
                v2=scorevector(cy2[0],orient,mat,flat,safe)
                if min(v2)>0:return ["single",[[cy2[0],min(v2)]],None,None],calls
                candidates.append((cy2[0],v2))
        sides.append(candidates)
    best=None
    for C0,A in sides[0]:
        for C1,B in sides[1]:
            scores=[(A[i],A[j]+B[i],B[j]) for i,j in ids]
            q=[quadratic_min(x,y,z) for x,y,z in scores]
            if any(x is None for x in q):continue
            v=min(q)
            W=feasible_ratio(A,B)
            genuine=W is None
            k=(genuine,v)
            cert=["variable",[[C0,min(A)],[C1,min(B)]],str(v),W,[ax,scores]]
            if best is None or k>best[0]:best=(k,cert)
    return (None if best is None else best[1]),calls

def check(row,atlas):
    L=row["normalizedLo"]+[5013]*7;U=row["normalizedHi"]+[5013]*7
    assert not normalized(L,U)[2]
    modes=[x[:2] for x in row["residual"]]
    B,safe=flat_and_safe(L,U)
    verts=list(product(*(tuple(dict.fromkeys((a,b))) for a,b in zip(L,U))))
    assert 1<=len(verts)<=128
    lookup={r:i for i,r in enumerate(verts)}
    mat=[edgeangles(r,B,safe) for r in verts]
    dyn=(B,safe,mat,lookup,atlas,[[1 if a!=b else -1 for b in range(N)] for a in range(N)])
    success=[];fail=[];calls=0
    for sh,g in modes:
        best=None
        for ax in AXES:
            if L[ax]==U[ax]:continue
            w,n=test_axis(ax,L,U,verts,dyn,sh,g);calls+=n
            if w is None:continue
            if w[0]=="variable" and w[3] is None:
                best=w;break
            if best is None:best=w
        if best is None:fail.append([sh,g])
        else:success.append([sh,g,*best])
    return {"root":row["root"],"path":row["path"],"lo":L[:7],"hi":U[:7],"certified":success,"unresolved":fail,
            "graphCalls":calls,"corners":len(verts)}

def main():
    t=time.perf_counter()
    inp=sys.stdin.buffer.read();s=Path(sys.argv[1]).read_bytes()
    assert len(inp)==9656 and hashlib.sha256(inp).hexdigest()==CUT676_SHA
    assert len(s)==521116 and hashlib.sha256(s).hexdigest()==SOURCE_SHA
    z=json.loads(inp)
    assert z["version"]=="V676" and z["sourceBasis"]==SOURCE_SHA
    rows=[r for r in z["rows"] if r["residual"]]
    assert len(rows)==17 and sum(len(x["residual"]) for x in rows)==37
    C=charts(s);pi_cert()
    assert quadratic_min(1,-1,1)==F(1,4) and feasible_ratio([1,1,1,-2],[-2,1,1,1]) is None
    P=[check(row,C) for row in rows]
    calls=sum(p["graphCalls"] for p in P)
    assert calls<=444
    total=sum(len(p["certified"]) for p in P)
    statuses=[entry for p in P for entry in p["certified"]]
    remain=[x for p in P for x in p["unresolved"]]
    genuine=sum(e[2]=="variable" and e[5] is None for e in statuses)
    assert len(remain)+total==37
    print(json.dumps({"version":"V680","sourceBasis":SOURCE_SHA,"priorCertificateSha256":CUT676_SHA,
      "scope":"Exact fixed three-coordinate no-split variable-weight test, only V676 residual middle box-mode incidences.",
      "counts":{"closures":total,"genuineVariableWeightClosures":genuine,
           "remainingBranchModes":len(remain),"remainingOriginalModes":len(set(map(tuple,remain))),
           "graphCalls":calls,"simpleClosures":sum(e[2]=="single" for e in statuses)},
      "toyExactVariableWeightMin":"1/4","actualRows":P,"seconds":round(time.perf_counter()-t,6)},
      separators=(",",":"),sort_keys=True))

if __name__=="__main__":
    main()
