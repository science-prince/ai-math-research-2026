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


RES685="6b50d88e6f1f1bf71eaead62774873bd50d52bbcd4f659259532909b688b7dc3"
AX4=(0,1,2,3)
MAX_FACE_TESTS=7680
DUAL_CANDIDATES=16
MAX_DUAL_TESTS=960

def min_quad(A,B,C):
    if A<=0 or C<=0 or (B<0 and B*B>=4*A*C):
        return None
    q=A-B+C;w=2*A-B
    z=min(F(A),F(C))
    if q>0 and 0<w<2*q:z=min(z,F(A)-F(w*w,4*q))
    assert z>0
    return z

def face_options(corner_id,values):
    V=[[row[j] for j in corner_id] for row in values]
    opt=[];n=0
    for i,A in enumerate(V):
        if min(A)>0:opt.append((F(min(A)),[(i,1)],values[i]))
    for i,j in combinations(range(len(V)),2):
        # If each component is already positive across the face, singles cover it.
        if min(V[i])>0 and min(V[j])>0:continue
        W=feasible_ratio(V[i],V[j]);n+=1
        if W is None:continue
        a,b,_,_=W
        S=[a*u+b*v for u,v in zip(values[i],values[j])]
        m=min(S[t] for t in corner_id)
        assert m>0
        opt.append((F(m,a+b),[(i,a),(j,b)],S))
    # The choice affects only search coverage, not certification soundness.
    opt.sort(key=lambda o:(o[0],-len(o[1])),reverse=True)
    return opt[:4],n

def normalized_face_mix(A,B,at):
    from math import lcm
    a=sum(w for _,w in A[1]);b=sum(w for _,w in B[1])
    fuse=lcm(a,b)
    T0=[w*(fuse//a) for w in A[2]]
    T1=[w*(fuse//b) for w in B[2]]
    triples=[[T0[i],T0[j]+T1[i],T1[j]] for i,j in at]
    q=[min_quad(*v) for v in triples]
    if any(m is None for m in q):return None
    return min(q)/fuse,triples,fuse

def dual_support(i,j,values):
    lo=F(0);hi=F(1)
    for row in values:
        a,b=row[i],row[j]
        d=a-b
        if d>0:hi=min(hi,F(-b,d))
        elif d<0:lo=max(lo,F(-b,d))
        elif b>0:return None
        if lo>hi:return None
    w=(lo+hi)/2
    assert 0<=w<=1
    A,B=w.numerator,w.denominator-w.numerator
    vv=[A*x[i]+B*x[j] for x in values]
    assert max(vv)<=0
    return [i,j,A,B,vv]

def test(cell):
    L=cell["lo"]+[5013]*7;U=cell["hi"]+[5013]*7
    z,s=flat_and_safe(L,U)
    pts=list(product(*(tuple(dict.fromkeys((l,h))) for l,h in zip(L,U))))
    assert len(pts)==128
    index={r:i for i,r in enumerate(pts)}
    matrices=[edgeangles(r,z,s) for r in pts]
    tables=[]
    nface=ndual=0
    for sh,g,*_ in cell["unresolved"]:
        lib=portfolio(sh,g)
        vectors=[[sum(t[a][b] for a,b in terms)-T for t in matrices] for _,terms in lib]
        m=[max(t) for t in zip(*vectors)]
        assert min(m)==1763 
        uh=None;dtest=0
        check=sorted(range(len(pts)),key=m.__getitem__)[:DUAL_CANDIDATES]
        for i,j in combinations(check,2):
            uh=dual_support(i,j,vectors);dtest+=1
            if uh is not None:break
        ndual+=dtest
        best=None;comp=0;axis_stats=[]
        for k in AX4:
            if L[k]>=U[k]:continue
            near=[i for i,x in enumerate(pts) if x[k]==L[k]]
            addr=[]
            for i in near:
                y=list(pts[i]);y[k]=U[k]
                addr.append((i,index[tuple(y)]))
            far=[j for _,j in addr]
            P,n=face_options(near,vectors);Q,t=face_options(far,vectors)
            nface+=n+t
            axis_stats.append([k,len(P),len(Q)])
            for a in P:
                for b in Q:
                    comp+=1
                    ans=normalized_face_mix(a,b,addr)
                    if ans is None:continue
                    margin,triples,scale=ans
                    detail={"axis":k,"left":[[lib[i][0],w] for i,w in a[1]],
                         "right":[[lib[i][0],w] for i,w in b[1]],"margin":str(margin),
                         "scale":scale,"triples":triples}
                    if best is None or margin>best[0]:best=margin,detail
        tables.append({"shape":sh,"bside":g,"axisFaceCounts":axis_stats,
          "quadraticCandidates":comp,"closed":None if best is None else best[1],
          "constantDual":uh,"worstCornerNamedMarginTicks":min(m)})
    return {"root":cell["root"],"path":cell["path"],"lo":cell["lo"],"hi":cell["hi"],
       "modes":tables,"faceTrials":nface,"dualTests":ndual}

def main():
    t=time.perf_counter()
    d=sys.stdin.buffer.read();src=Path(sys.argv[1]).read_bytes()
    assert len(d)==2545 and hashlib.sha256(d).hexdigest()==RES685
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SOURCE_SHA
    p=json.loads(d)
    assert p["version"]=="V685" and p["sourceBasis"]==SOURCE_SHA and pi_cert() is None
    z=[r for r in p["rows"] if r["path"] in ("RRLRRLL","RRLRRLR")]
    assert len(z)==2 and all(len(r["unresolved"])==4 and r["root"]==3 for r in z)
    C=charts(src)
    assert C[14]==((4,2,3,5),(0,2,3,5)) and C[17]==((4,3,2,5),(0,2,3,5))
    rows=[test(r) for r in z]
    A=sum(r["faceTrials"] for r in rows);B=sum(r["dualTests"] for r in rows)
    assert A<=MAX_FACE_TESTS and B<=MAX_DUAL_TESTS
    modes=[m for r in rows for m in r["modes"]]
    status={"testedModeIncidences":len(modes),"adaptiveClosures":sum(m["closed"] is not None for m in modes),
         "allFixedMixObstructions":sum(m["constantDual"] is not None for m in modes),
         "adaptiveWinsWithFixedObstruction":sum(m["closed"] is not None and m["constantDual"] is not None for m in modes),
         "faceMixtureTrials":A,"twoCornerDualTests":B}
    print(json.dumps({"version":"V687","sourceBasis":SOURCE_SHA,"priorCertificateSha256":RES685,
         "scope":"Exactly eight preselected mode incidences in two V685 boxes; named portfolio only, no graph/splitting/Lean",
         "counts":status,"rows":rows,"seconds":round(time.perf_counter()-t,6)},separators=(",",":"),sort_keys=True))

if __name__=="__main__":
    main()
