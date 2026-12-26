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


DONE700="eeb8f26d72df502271d3b25e87f39929195e89360c41e784d2decb247cffd273"
CASE_PIVOT_CAP=55
TOTAL_PIVOT_CAP=384
SOFT_SECONDS=4
pivots=0

def exact_game(A,start,allow_timeout=True):
    global pivots
    m,n=len(A),len(A[0])
    K=max(1,1-min(min(x) for x in A))
    B=[[a+K for a in row] for row in A]
    assert min(min(b) for b in B)>=1
    tab=[list(map(F,row))+[F(i==j) for j in range(m)]+[F(1)] for i,row in enumerate(B)]
    basis=[n+i for i in range(m)]
    O=[F(-1)]*n+[F(0)]*(m+1)
    N=0
    while True:
        enter=next((j for j,z in enumerate(O[:-1]) if z<0),None)
        if enter is None:break
        if N>=CASE_PIVOT_CAP or pivots>=TOTAL_PIVOT_CAP or (allow_timeout and time.perf_counter()-start>=SOFT_SECONDS):
            return {"pending":True,"pivots":N}
        possible=[(r[-1]/r[enter],basis[i],i) for i,r in enumerate(tab) if r[enter]>0]
        assert possible
        _,_,i=min(possible);r=tab[i];v=r[enter]
        Z=[a/v for a in r];tab[i]=Z
        for j,r in enumerate(tab):
            if j!=i and (a:=r[enter]):
                tab[j]=[u-a*v for u,v in zip(r,Z)]
        if (a:=O[enter]):
            O=[u-a*v for u,v in zip(O,Z)]
        basis[i]=enter;N+=1;pivots+=1
    q=[F(0)]*n
    for i,j in enumerate(basis):
        assert tab[i][-1]>=0
        if j<n:q[j]=tab[i][-1]
    x=O[n:n+m]
    s=sum(q)
    assert min(q)>=0 and min(x)>=0 and s==sum(x)==O[-1]>0
    assert all(sum(a*b for a,b in zip(R,q))<=1 for R in B)
    assert all(sum(a*B[i][j] for i,a in enumerate(x))>=1 for j in range(n))
    if 1/s>K:
        margins=[sum(x[i]*A[i][j] for i in range(m))/s/4 for j in range(n)]
        assert min(margins)>0
        return {"kind":"primal","pivots":N,"rawRecipeSupport":[[i,str(x0)] for i,x0 in enumerate(x) if x0>0],
                "minimumNormalizedTicks":str(min(margins)),"scale":str(s),"shift":K}
    values=[sum(a*qj for a,qj in zip(R,q))/s/4 for R in A]
    assert max(values)<=0
    return {"kind":"dual","pivots":N,"rawCornerSupport":[[j,str(q0)] for j,q0 in enumerate(q) if q0>0],
            "maximumNormalizedTicks":str(max(values)),"normalizedTerms":[str(v) for v in values],
            "scale":str(s),"shift":K}


def minquad(A,B,C):
    if A<=0 or C<=0 or (B<0 and B*B>=4*A*C):return None
    u=A-B+C;v=2*A-B
    m=min(A,C)
    if u>0 and 0<v<2*u:m=min(m,A-v*v/(4*u))
    assert m>0
    return m

def mixvec(raw,V):
    assert raw["kind"]=="primal"
    W=[(i,F(w)) for i,w in raw["rawRecipeSupport"]];s=sum(w for _,w in W)
    assert s==F(raw["scale"])>0 and all(w>0 for _,w in W)
    return [sum(w*V[i][t] for i,w in W)/s for t in range(len(V[0]))]

def result(sh,g,V,lo,nh,start):
    matrices=[[[4*w for w in X[j*nh:(j+1)*nh]] for X in V] for j in range(len(lo))]
    games=[exact_game(m,start) for m in matrices]
    z={"shape":sh,"bsides":g,"endGames":games,"closed":None}
    if not all(x.get("kind")=="primal" for x in games):return z
    W=[mixvec(a,V) for a in games]
    assert len(W)==len(lo)==1 or len(W)==len(lo)==2
    if len(lo)==1:
        m=min(W[0]);assert m>0
        assert m==F(games[0]["minimumNormalizedTicks"])
        z["closed"]={"kind":"constant-one-endpoint","minimumTicks":str(m),"cornerValues":[str(x) for x in W[0]]}
        return z
    X,Y=W
    assert min(X[:nh])==F(games[0]["minimumNormalizedTicks"])>0
    assert min(Y[nh:])==F(games[1]["minimumNormalizedTicks"])>0
    best=None
    diag0=None
    for factor in (F(1),F(1,2),F(2),F(1,4),F(4)):
        data=[(factor*X[i],factor*X[i+nh]+Y[i],Y[i+nh]) for i in range(nh)]
        values=[minquad(*x) for x in data]
        if factor==1:diag0={"badHighVertices":sum(x is None for x in values),
           "minCross":str(min(y for _,y,_ in data))}
        if any(x is None for x in values):continue
        m=min(values)
        if best is None or m>best[0]:
            best=m,{"kind":"adaptive-actual-high-r2","leftFactor":str(factor),
                    "minimumTicks":str(m),"quadraticCoefficients":[list(map(str,x)) for x in data]}
    z["unscaledDiagnostic"]=diag0
    if best is not None:z["closed"]=best[1]
    return z


NULL703="3b65a5466ae4254f0ce49ba80a42376cdf5e772ad70174a5f726b462c68b095e"

@cache
def tangent_at(z,R):
    assert 1000<z<=R
    s=(R*R-10**6)*SQRT_SCALE**2
    k=isqrt(s)
    if k*k<s:k+=1
    assert (k-1)**2<s<=k*k
    C=F(2000*SQRT_SCALE,k)/PI_HI
    assert ((C*PI_HI)**2)*(R*R-10**6)<=2000**2
    w=F(R-z,R+z)
    assert 0<=w<1
    low=2*sum((w**(2*j+1)/F(2*j+1) for j in range(4)),F(0))
    return bracket(q(R,R))[0]+(T*C*low).__floor__()

def tick_high(i,j,p,qv,h,L,U,diagonal,anchor):
    a,b=sorted((i,j))
    if (a,b)==(2,3) and h[0]==h[1]:
        if diagonal:
            assert h[0]<=anchor<=min(U[2],U[3])
            return tangent_at(h[0],anchor)
        return bracket(q(h[0],h[1]))[0]
    return window_tick(i,j,p,qv,h,L,U)


NULL705="bfda9f5d94a1d5bc45806d0fc00179bf814cb972f902c9d7886fd9495af6c5c0"
KNOT=3022

def possible_segment(sh,g,W,nt,start):
    S=exact_game([[4*z for z in v] for v in W],start)
    if S.get("kind")=="primal":
        X=mixvec(S,W)
        m=min(X);assert m==F(S["minimumNormalizedTicks"])>0
        return {"wholeSegmentGame":S,"closed":{"kind":"constant-on-fixed-segment",
                "minimumTicks":str(m),"cornerValues":list(map(str,X))}}
    P=result(sh,g,W,[0,1],nt,start)
    return {"wholeSegmentGame":S,"endpointGames":P["endGames"],
            "closed":P["closed"],"crossDiagnostic":P.get("unscaledDiagnostic")}

def check(cell,start):
    L=cell["lo"]+[5013]*7
    U=cell["hi"]+[5013]*7
    assert (L[2],U[2])==(3013,3031)
    assert U[2]<=U[3] and (L[3]==L[2] or U[2]<=L[3]) and U[3]<=L[4]
    lo=acute_front(L,U);O=order_poly(L[4],U[4],L[5],U[5])
    assert list(map(list,lo))==cell["lowParetoVertices"]
    assert list(map(list,O))==cell["ordered45Vertices"]
    diagonal=(L[3]==L[2]);tags=list(product(lo,O,(0,1)))
    assert len(tags)==cell["matchedOtherVertices"]<=20
    assert diagonal==cell["diagonalAsLowerR3Endpoint"] and cell["highR2Endpoints"]==[L[2],U[2]]
    need=set()
    for m in cell["modes"]:
        assert m["closed"] is None
        need.update(tuple(sorted(e)) for _,x in windows(m["shape"]) for e in x)
    matrices=[]
    for a,b in ((L[2],KNOT),(KNOT,U[2])):
        assert L[2]<=a<b<=U[2]
        V=[]
        for x in (a,b):
            for (p,qv),(r4,r5),k in tags:
                dd=diagonal and k==0
                y=x if dd else (L[3] if k==0 else U[3])
                assert x<=y and L[3]<=y<=U[3]
                h=(x,y,r4,r5,L[6],*([5013]*7))
                V.append({(i,j):tick_high(i,j,p,qv,h,L,U,dd,b) for i,j in need})
        matrices.append((a,b,V))
    records=[]
    for z in cell["modes"]:
        sh=z["shape"];g=z["bsides"];forms=windows(sh);assert len(forms)==12
        pieces=[]
        for a,b,V in matrices:
            W=[[sum(r[tuple(sorted((i,j)))] for i,j in es)-T for r in V] for _,es in forms]
            ans=possible_segment(sh,g,W,len(tags),start)
            pieces.append({"r2Interval":[a,b],**ans})
        assert pieces[0]["r2Interval"][0]==L[2] and pieces[1]["r2Interval"][1]==U[2]
        assert pieces[0]["r2Interval"][1]==pieces[1]["r2Interval"][0]==KNOT
        records.append({"shape":sh,"bsides":g,"nameOrder":[n for n,_ in forms],"parts":pieces,
                        "whole":all(p["closed"] is not None for p in pieces)})
    return {"root":cell["root"],"path":cell["path"],"lo":L[:7],"hi":U[:7],
           "lowParetoVertices":lo,"ordered45Vertices":O,"matchedOtherVertices":len(tags),
           "diagonalAsLowerR3Endpoint":diagonal,"modes":records}

def main():
    t=time.perf_counter()
    p=sys.stdin.buffer.read();src=Path(sys.argv[1]).read_bytes()
    assert len(p)==6204 and hashlib.sha256(p).hexdigest()==NULL705
    assert len(src)==521116 and hashlib.sha256(src).hexdigest()==SOURCE_SHA
    d=json.loads(p)
    assert d["version"]=="V705" and d["sourceBasis"]==SOURCE_SHA and d["counts"]["closedIncidences"]==0
    x=d["rows"]
    assert len(x)==4 and sum(len(m["bsides"]) for r in x for m in r["modes"])==14
    pi_cert();C=charts(src)
    assert C[14]==((4,2,3,5),(0,2,3,5)) and C[17]==((4,3,2,5),(0,2,3,5))
    rows=[check(c,t) for c in x]
    ms=[m for r in rows for m in r["modes"]]
    full=sum(len(m["bsides"]) for m in ms if m["whole"])
    left=[(m["shape"],g) for m in ms if not m["whole"] for g in m["bsides"]]
    half=sum(len(m["bsides"]) for m in ms if not m["whole"] for p in m["parts"] if p["closed"] is not None)
    assert full+len(left)==14
    todo=[x for m in ms for p in m["parts"] for x in [p["wholeSegmentGame"],*p.get("endpointGames",[])]]
    print(json.dumps({"version":"V707","sourceBasis":SOURCE_SHA,"priorCertificateSha256":NULL705,
       "scope":"One predetermined interior r2 knot at 3022; exact two contiguous interval proofs on four frozen V705 boxes, no recursion or Lean.",
       "counts":{"closedIncidences":full,"onlyOneSegmentIncidences":half,"remainingWholeIncidences":len(left),
          "remainingOriginalModes":len(set(left)),"pendingOptimizations":sum(x.get("pending",False) for x in todo),"pivots":pivots},
       "rows":rows,"seconds":round(time.perf_counter()-t,6)},sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()
