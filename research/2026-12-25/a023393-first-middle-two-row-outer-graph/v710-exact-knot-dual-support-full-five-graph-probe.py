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

def outer_code(u,v):
    s=SLOTS[u];t=SLOTS[v]
    return min((((j<i)+(i<=s)+1-(j<=t),(j-i)%7,i,j)
                for i in range(7) for j in range(7)),
               key=lambda a:(a[0],-a[1]))

def low_mask(which,g):
    if which==0:return (0,0,0,1,1)
    return (0,1,1,1,1) if g==0 else (0,0,0,0,0)

def graph(tab,sh,g):
    H=(6,4,2,3,5) if sh==14 else (6,4,3,2,5)
    assert sh in (14,17) and g in (0,4)
    G={}
    d0=tab[7][8]
    assert 7*d0<=T
    def f(i,j,w,form):
        if (i,j) not in G or G[i,j][0]<w:G[i,j]=(w,form)
    for i,j in combinations(range(5),2):
        a,b=H[i],H[j]
        f(i,j,tab[a][b],["direct",a,b,0])
        f(j,i,tab[a][b]-T,["direct",b,a,1])
    early=1 if g==0 else 0
    for i,u in enumerate(H):
        for j,v in enumerate(H):
            k,d,l,r=outer_code(i,j)
            f(i,j,tab[u][7]+tab[v][7]+d*d0-k*T,["outer",u,v,d,k,l,r])
            for a,b in product((0,1),repeat=2):
                A=low_mask(a,g);B=low_mask(b,g)
                k=A[i]+1-B[j]+int(a!=b and a!=early)
                w=tab[u][a]+tab[v][b]+(tab[0][1] if a!=b else 0)-k*T
                f(i,j,w,["low",u,v,a,b,k])
    assert len(G)==25
    return H,G

def strongest(G):
    z=None
    for n in range(1,6):
        for S in combinations(range(5),n):
            for p in permutations(S[1:]):
                w=(S[0],)+p
                terms=[G[w[i],w[(i+1)%n]] for i in range(n)]
                val=sum(x[0] for x in terms)
                if z is None or z[0]<val:z=(val,w,terms)
    assert z is not None
    return z

def potential(G):
    b=[0]*5
    for _ in range(5):
        for (i,j),(d,_) in G.items():
            b[j]=max(b[j],b[i]+d)
    assert all(b[j]>=b[i]+w for (i,j),(w,_) in G.items())
    return [s-b[0] for s in b]

def place(tab,H,phi,g):
    delta=tab[7][8]
    assert phi[0]==0 and all(0<=x<=T for x in phi)
    Olo=[];Ohi=[]
    for j in range(7):
        f=[phi[i]+tab[h][7]-T*int(j<=SLOTS[i]) for i,h in enumerate(H)]
        q=[phi[i]-tab[h][7]+T*int(j>SLOTS[i]) for i,h in enumerate(H)]
        Olo.append(max(0,*f));Ohi.append(min(T,*q))
    O=[max(Olo[i]+((j-i)%7)*delta-T*(j<i) for i in range(7)) for j in range(7)]
    assert all(l<=v<=u for l,v,u in zip(Olo,O,Ohi))
    assert all(v-u>=delta for u,v in zip(O,O[1:])) and T+O[0]-O[-1]>=delta
    L=[];U=[]
    for m in (0,1):
        E=low_mask(m,g)
        L.append(max(0,*[phi[i]+tab[h][m]-T*E[i] for i,h in enumerate(H)]))
        U.append(min(T,*[phi[i]-tab[h][m]+T*(1-E[i]) for i,h in enumerate(H)]))
    e=1 if g==0 else 0;l=1-e
    diff=max(tab[0][1],L[l]-U[e]);top=min(T-tab[0][1],U[l]-L[e])
    assert diff<=top and L[e]<=U[e] and L[l]<=U[l]
    E=max(L[e],L[l]-diff);D=E+diff
    assert L[e]<=E<=U[e] and L[l]<=D<=U[l]
    out=[0]*14
    for h,w in zip(H,phi):out[h]=w
    out[7:]=O;out[e]=E;out[l]=D
    pair_count=0
    for i,j in combinations(range(14),2):
        s=abs(out[i]-out[j])
        assert tab[i][j]<=s<=T-tab[i][j]
        pair_count+=1
    assert pair_count==91
    assert all(0<=x<=T for x in out) and out[6]==0
    assert all(O[SLOTS[i]]<=phi[i]<=O[SLOTS[i]+1] for i in range(1,5))
    assert phi[2]<=out[0]<=phi[3] 
    assert 0<=out[1]<=phi[1] if g==0 else phi[4]<=out[1]<=T
    return {"phaseTicks":out,"verifiedPairCount":pair_count,"minimumPairSlackTicks":
            min(min(abs(out[i]-out[j])-tab[i][j],T-tab[i][j]-abs(out[i]-out[j]))
                for i,j in combinations(range(14),2))}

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


KNOT707="d25451d302b4b9ee4467aaad9aac10e28871df3f0360926bacc3fbff4112f4f1"
BROOT=10**6
WIT_WEIGHTS=(7301,535)

def bracket_squared(lo,hi):
    s=lo+hi-4*10**6
    assert s>=0
    N=lo*hi*BROOT*BROOT
    l=isqrt(N);u=l if l*l==N else l+1
    assert l*l<=N<=u*u and l>0
    q0=F(BROOT*s,2*u);q1=F(BROOT*s,2*l)
    assert q0<=q1
    return bracket(q1)[0],bracket(q0)[1]

def angle_arrays(s):
    a=[[0]*14 for _ in range(14)];b=[[0]*14 for _ in range(14)]
    for i,j in combinations(range(14),2):
        x,y=bracket_squared(s[i],s[j])
        assert x<=y
        a[i][j]=a[j][i]=x;b[i][j]=b[j][i]=y
    return a,b

def recipes(H,g):
    early=1 if g==0 else 0
    for i,j in combinations(range(5),2):
        a,b=H[i],H[j]
        yield i,j,"direct",[(a,b)],0
        yield j,i,"direct",[(b,a)],1
    for i,u in enumerate(H):
        for j,v in enumerate(H):
            k,d,_,_=outer_code(i,j)
            yield i,j,"outer",[(u,7),(v,7)]+[(7,8)]*d,k
            for a,b in product((0,1),repeat=2):
                k=low_mask(a,g)[i]+1-low_mask(b,g)[j]+int(a!=b and a!=early)
                pairs=[(u,a),(v,b)]+([(0,1)] if a!=b else [])
                yield i,j,"low-%s-%s"%(a,b),pairs,k

def best_fixed_mixture_average(H,g,mat,W):
    D={}
    for i,j,z,terms,k in recipes(H,g):
        per=[sum(M[a][b] for a,b in terms)-k*T for M in mat]
        s=sum(w*a for w,a in zip(W,per))
        c=[z,terms,k,per]
        if (i,j) not in D or s>D[i,j][0]:
            D[i,j]=(s,c)
    assert len(D)==25
    return strongest(D)

def main():
    begin=time.perf_counter()
    p=sys.stdin.buffer.read();f=Path(sys.argv[1]).read_bytes()
    assert len(p)==17589 and hashlib.sha256(p).hexdigest()==KNOT707
    assert len(f)==521116 and hashlib.sha256(f).hexdigest()==SOURCE_SHA
    d=json.loads(p)
    assert d["version"]=="V707" and d["sourceBasis"]==SOURCE_SHA
    C=charts(f);pi_cert()
    assert C[14]==((4,2,3,5),(0,2,3,5)) and C[17]==((4,3,2,5),(0,2,3,5))
    q0=[x for x in d["rows"] if x["path"]=="RRLRRLR" and x["root"]==3]
    assert len(q0)==1;R=q0[0]
    assert all(not m["whole"] for m in R["modes"]) and len(R["modes"])==2
    tags=list(product(R["lowParetoVertices"],R["ordered45Vertices"],(0,1)))
    assert len(tags)==R["matchedOtherVertices"]==12
    L=len(tags)
    for m in R["modes"]:
        t=m["parts"][0];assert t["r2Interval"]==[3013,3022]
        uv=t["endpointGames"][1]
        s=uv["rawCornerSupport"]
        assert uv["maximumNormalizedTicks"]=="-1416274/1959" and [a for a,_ in s]==[4,5]
        assert [F(w)/F(uv["scale"]) for _,w in s]==[F(a,sum(WIT_WEIGHTS)) for a in WIT_WEIGHTS]
    P=[]
    for j in (4,5):
        (a,b),(r4,r5),slot=tags[j]
        assert (a,b,r4,r5)==(1267876,2732124,3183,3183)
        x,y=3022,3022 if slot==0 else 3033
        r=(a,b,x*x,y*y,r4*r4,r5*r5,3785*3785,*([5013*5013]*7))
        assert list(r)==sorted(r) and a+b==4*10**6
        assert all(l*l<=z<=u*u for l,z,u in zip(R["lo"],r,R["hi"]))
        P.append(r)
    M=[angle_arrays(r) for r in P]
    cases=[];geom=[]
    for sh,g in product((14,17),(0,4)):
        H=(6,4,2,3,5) if sh==14 else (6,4,3,2,5)
        low=[x[0] for x in M];up=[x[1] for x in M]
        bound=[]
        for j,(Lo,Hi) in enumerate(M):
            _,G=graph(Lo,sh,g);_,G1=graph(Hi,sh,g)
            k=strongest(G);t=strongest(G1);assert k[0]<=t[0]
            W=None
            if t[0]<=0:
                W=place(Hi,H,potential(G1),g)
                geom.append([sh,g,j])
            bound.append({"point":j,"lowerCycle":[k[0],[H[i] for i in k[1]],k[2]],
                          "upperCycle":[t[0],[H[i] for i in t[1]],t[2]],"possibleExactModel":W})
        A=best_fixed_mixture_average(H,g,low,WIT_WEIGHTS)
        B=best_fixed_mixture_average(H,g,up,WIT_WEIGHTS)
        assert A[0]<=B[0]
        named=[[(sum(X[i][j] for i,j in term)-T) for X in low] for _,term in windows(sh)]
        N=max(sum(w*z for w,z in zip(WIT_WEIGHTS,s)) for s in named)
        assert N<0
        cases.append({"shape":sh,"bside":g,"pointBounds":bound,"oldNamedMaxWeightedTicks":N,
                      "newFullLower":[A[0],[H[i] for i in A[1]],A[2]],
                      "newFullUpper":[B[0],[H[i] for i in B[1]],B[2]]})
    print(json.dumps({"version":"V710","sourceBasis":SOURCE_SHA,"priorCertificateSha256":KNOT707,
       "scope":"Only two exact physically valid RRLRRLR knot dual support radii and their exact weighted average. Full 5-node graphs, no other sample, no splits or Lean.",
       "scaledSquaredRadii":P,"weights":WIT_WEIGHTS,"possibleExactModels":geom,"cases":cases,
       "seconds":round(time.perf_counter()-begin,6)},sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()
