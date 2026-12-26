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


from itertools import permutations
from math import factorial

CUT696="9717c1b7a997eba9a9917d39628b8c0762f1b724b00d788d1fed1f5c539f53b4"
PI_LO=F(3141592653,10**9)
PI_HI=F(3141592654,10**9)
SLOTS=(-1,0,2,3,5)
POINTS=((1126,1663,3013,3033,3183,3183,3785),
        (1126,1663,3031,3033,3183,3183,3785),
        (1144,1645,3022,3023,3172,3172,3789),
        (1126,1653,3013,3013,3162,3162,3785),
        (1126,1653,3013,3013,3183,3183,3785))

@cache
def cp(k,last,hi):
    w=F(k,T)*(PI_HI if hi else PI_LO)
    assert 0<=w<=2
    return sum(((-1)**j*w**(2*j)/factorial(2*j) for j in range(last+1)),F(0))

@cache
def bracket(z):
    assert z>=0
    if z>=1:return 0,0
    if z==0:return T//2,T//2
    l,h=0,T//2+1
    while l+1<h:
        m=(l+h)//2
        if cp(m,7,True)>=z:l=m
        else:h=m
    assert l==0 or cp(l,7,True)>=z
    a,b=-1,T//2
    if cp(b,6,False)<=z:
        while a+1<b:
            m=(a+b)//2
            if cp(m,6,False)<=z:b=m
            else:a=m
        assert cp(b,6,False)<=z
    assert 0<=l<=b<=T//2
    return l,b


RES685="6b50d88e6f1f1bf71eaead62774873bd50d52bbcd4f659259532909b688b7dc3"
PTS698="28c5b57dd0e1a61d563dc7683d8890e24c0f165edfb912a212432e4ee6756dcb"
SQ=4*10**6
SQRT_SCALE=10**6

def acute_front(L,U):
    l,p=L[0]**2,U[0]**2
    k,q=L[1]**2,U[1]**2
    assert 0<l<=p<k<=q and L[0]<L[1]
    if l+k>=SQ:return [(l,k)]
    a=max(l,SQ-q);b=min(p,SQ-k)
    assert a<=b
    V=sorted({(a,SQ-a),(b,SQ-b)})
    assert all(l<=x<=p and k<=y<=q and x+y==SQ for x,y in V)
    return V

def order_poly(l,u,m,n):
    assert l<=m and u<=n and l<=u and m<=n
    s={(x,y) for x,y in product((l,u),(m,n)) if x<=y}
    if m<=u:s.update(((m,m),(u,u)))
    assert 1<=len(s)<=5
    return sorted(s)

@cache
def root_lo(p):
    n=isqrt(p*SQRT_SCALE**2)
    assert n>0 and n*n<=p*SQRT_SCALE**2<(n+1)**2
    return n

def window_tick(i,j,p,qv,h,L,U):
    a,b=sorted((i,j))
    if a<2:
        assert b in (2,3,4,5)
        pp=p if a==0 else qv
        assert U[a]**2+SQ<L[b]**2 # monotonic nondecrease in low radius
        assert max(U[b]-L[a],U[a]-L[b])<=2000
        assert L[a]**2+L[b]**2>=SQ and U[a]**2<=3*(L[b]**2-SQ)
        r=h[b-2]
        Q=F((pp+r*r-SQ)*SQRT_SCALE,2*r*root_lo(pp))
        return bracket(Q)[0]
    if b>=7 and a<7 and U[a]<=3013:
        assert L[b]==U[b]==5013 and U[a]+2000<=L[b]
        return 0
    if b>=7 and a<7 and L[a]<3013<U[a]:
        # Safe constant on a crossing gamma; no concavity across the kink assumed.
        return 0
    assert max(U[b]-L[a],U[a]-L[b])<=2000 and L[a]**2+L[b]**2>=SQ
    if (a,b)==(2,3) and h[0]==h[1]:
        top=min(U[2],U[3])
        assert max(L[2],L[3])<=h[0]<=top
        return bracket(q(top,top))[0]
    return bracket(q(h[a-2],h[b-2]))[0]

def windows(sh):
    assert sh in (14,17)
    c,d,R=4,5,7
    a,b=(2,3) if sh==14 else (3,2)
    sideL=[[(c,a)],[(c,R),(7,8),(a,R)]]
    atA=[[(a,b)],[(a,0),(0,b)],[(a,R),(b,R)]]
    sideR=[[(b,d)],[(b,R),(7,8),(d,R)]]
    tail=[(d,1),(1,c)]
    return [(str(i)+str(k)+str(j),L+A+Rr+tail)
            for (i,L),(k,A),(j,Rr) in product(enumerate(sideL),enumerate(atA),enumerate(sideR))]

def check(cell):
    L=cell["lo"]+[5013]*7;U=cell["hi"]+[5013]*7
    lo=acute_front(L,U)
    q23=order_poly(L[2],U[2],L[3],U[3])
    q45=order_poly(L[4],U[4],L[5],U[5])
    assert U[3]<=L[4]
    hi=[(*a,*b,L[6],*([5013]*7)) for a,b in product(q23,q45)]
    assert 1<=len(hi)<=25
    registry=set(tuple(x[:2]) for x in cell["unresolved"])
    need=set()
    for sh,g in registry:
        assert sh in (14,17) and g in (0,4)
        need.update(tuple(sorted(edge)) for _,edges in windows(sh) for edge in edges)
    V=[{(i,j):window_tick(i,j,p,qv,h,L,U) for i,j in need} for (p,qv),h in product(lo,hi)]
    found=[];rem=[];n=0
    for sh in sorted({m for m,_ in registry}):
        A=windows(sh);assert len(A)==12
        F0=[[sum(r[tuple(sorted((i,j)))] for i,j in edges)-T for r in V] for _,edges in A]
        mi=[min(x) for x in F0]
        k=max(range(12),key=mi.__getitem__)
        best=None
        if mi[k]>0:
            best=F(mi[k]),{"names":[A[k][0]],"weights":[1],"scores":F0[k]}
        else:
            for i,j in combinations(range(12),2):
                W=feasible_ratio(F0[i],F0[j]);n+=1
                if W is None:continue
                a,b,_,_=W
                v=[a*x+b*y for x,y in zip(F0[i],F0[j])]
                assert min(v)>0
                G=F(min(v),a+b)
                if best is None or G>best[0]:
                    best=G,{"names":[A[i][0],A[j][0]],"weights":[a,b],"scores":v}
        m=min(max(e) for e in zip(*F0))
        spots=[g for q,g in sorted(registry) if q==sh]
        if best is None:
            rem.append({"shape":sh,"bsides":spots,"bestSingle":A[k][0],"minSingle":mi[k],
                        "minPointwise":m,"worstIndex":min(range(len(V)),key=lambda i:max(y[i] for y in F0))})
        else:
            found.append({"shape":sh,"bsides":spots,"marginNormalizedTicks":str(best[0]),
                          "certificate":best[1],"minPointwise":m})
    return {"root":cell["root"],"path":cell["path"],"lo":L[:7],"hi":U[:7],
      "lowParetoVertices":lo,"physical23Vertices":q23,"physical45Vertices":q45,
      "vertices":len(V),"mixtureTrials":n,"certified":found,"unresolved":rem}

def main():
    t=time.perf_counter()
    a,b=sys.stdin.buffer.readlines()
    src=Path(sys.argv[1]).read_bytes()
    assert len(a)==2545 and hashlib.sha256(a).hexdigest()==RES685
    assert len(b)==8160 and hashlib.sha256(b).hexdigest()==PTS698
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SOURCE_SHA
    A,P=json.loads(a),json.loads(b)
    assert A["version"]=="V685" and P["version"]=="V698"
    assert A["sourceBasis"]==P["sourceBasis"]==SOURCE_SHA and P["counts"]=={"excluded-exact-lower-cycle":20}
    pi_cert();C=charts(src)
    assert C[14]==((4,2,3,5),(0,2,3,5)) and C[17]==((4,3,2,5),(0,2,3,5))
    rows=[r for r in A["rows"] if r["unresolved"]]
    assert len(rows)==6 and sum(len(r["unresolved"]) for r in rows)==17
    B=[check(r) for r in rows];n=sum(r["mixtureTrials"] for r in B)
    assert n<=12*66
    done=sum(len(y["bsides"]) for x in B for y in x["certified"])
    left=[(x["shape"],g) for z in B for x in z["unresolved"] for g in x["bsides"]]
    assert done+len(left)==17
    print(json.dumps({"version":"V700","sourceBasis":SOURCE_SHA,"priorCertificateSha256":RES685,"fixedPointProvenanceSha256":PTS698,
       "scope":"Twelve exact four-medium cycle forms, all six frozen residual boxes, no graph/node splitting/stochastic search/Lean",
       "counts":{"closedIncidences":done,"remainingIncidences":len(left),"remainingOriginalModes":len(set(left)),
                "mixtureTrials":n,"remainingBoxes":sum(bool(r["unresolved"]) for r in B)},
       "rows":B,"elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()
