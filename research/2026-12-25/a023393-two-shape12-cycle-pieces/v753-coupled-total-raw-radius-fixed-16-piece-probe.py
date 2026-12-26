# V753 fixed 16 box0 parts under a real active raw two-radius budget, with frozen candidate loops.
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import hashlib
import itertools
import json
import re
import sys
import time

CERT_SHA="45e409b14fc198f8280aa692791bcb874749595e75c3ce7db906e59ca157ca47"
SRC_SHA="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
T=1000000
PI_UP=F(3141592654,10**9)
LAYOUTS={(l,g) for l in range(18) for g in (0,4)}

def sumatan(x,n):
    return sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(n)),F(0))

def pi_check():
    x,y=F(1,5),F(1,239)
    a=sorted((sumatan(x,9),sumatan(x,10)))
    b=sorted((sumatan(y,4),sumatan(y,5)))
    u=2*x/(1-x*x);v=2*u/(1-u*u)
    assert (v-y)/(1+v*y)==1 and 4*x<1
    return 3<16*a[0]-4*b[1]<16*a[1]-4*b[0]<PI_UP<4

def q(a,b):
    x,y=F(a,1000),F(b,1000)
    return (x/y+y/x)/2-2/(x*y)

def qc(i,j,lo,hi):
    a,b=sorted((i,j))
    return max(q(lo[a],hi[b]),q(hi[a],hi[b]))

def cert_tick(angle,cap):
    assert 0<=angle<=T//2
    if angle==0 or cap<=0:
        return True
    x=F(angle,T)*PI_UP
    coslower=sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(4)),F(0))
    return cap<=coslower

def shapes(raw):
    p=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    arr=[]
    for m,s in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",p):
        h,*a=tuple(map(int,m.split(","))); zero,*b=tuple(map(int,s.split(",")))
        assert h==6 and zero==0 and sorted(a)==[2,3,4,5]
        assert tuple(b) in {(0,1,3,5),(0,2,3,5),(0,2,4,5)}
        arr.append((a,b))
    assert len(arr)==18
    return arr

def ordered(a,b,ms,slots,b_side):
    if {a,b}&{0,1}:
        assert a<7 and b<7
        inn={6:0,0:5,1:1 if b_side==0 else 9,**{m:2+2*i for i,m in enumerate(ms)}}
        return inn[a]<inn[b]
    rank={6:0,**{i:2*(i-7)+1 for i in range(7,14)},**{m:2*k+2 for m,k in zip(ms,slots)}}
    return rank[a]<rank[b]


from functools import cache
from math import isqrt

@cache
def cos14_lower(t):
    x=(F(t,T)*PI_UP)**2
    y=F(0)
    for j in range(7,-1,-1):
        y=F((-1)**j,factorial(2*j))+x*y
    return y

@cache
def angle(z):
    assert z>=0
    if z==0:return T//2
    if z>=1:return 0
    a,b=0,T//2+1
    while b-a>1:
        j=(a+b)//2
        if z<=cos14_lower(j):a=j
        else:b=j
    assert a==0 or z<=cos14_lower(a)
    return a

V665="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
V716="da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14"
V719="83a1edbb593be1faf4649b8b8cd49976fd06e60c30b82af34e73ef8fb6c036de"
O=5013
S=4*10**6
K=10**6
V_BUDGET=7000
WORK_BUDGET=700000

def acute_vertices(L,U):
    l,h=L[0]**2,U[0]**2;a,b=L[1]**2,U[1]**2
    assert 0<l<=h<a<=b
    v={(x,y) for x,y in itertools.product((l,h),(a,b)) if x+y>=S}
    v.update((x,S-x) for x in (l,h) if a<=S-x<=b)
    v.update((S-y,y) for y in (a,b) if l<=S-y<=h)
    assert 1<=len(v)<=5
    return sorted(v)

def ordered_vertices(L,U):
    A=sorted(set(L[2:6]+U[2:6]))
    v=[x for x in itertools.combinations_with_replacement(A,4) if
                  all(i<=z<=j for i,z,j in zip(L[2:6],x,U[2:6]))]
    assert 1<=len(v)<=54
    return v

@cache
def sq_alpha(p,r):
    z=isqrt(p*K*K)
    assert 0<z and z*z<=p*K*K<(z+1)*(z+1)
    cap=F((p+r*r-S)*K, 2*r*z);assert 0<=cap
    return angle(cap)

def flat(i,j,L,U):
    c=max(q(L[i],U[j]),q(U[i],U[j]))
    if c<0:return T//2 # valid even vacuously, since the pair is impossible
    return angle(c)

def classify(i,j,L,U):
    assert i<j and min(L)>0
    f=flat(i,j,L,U)
    stable=max(U[j]-L[i],U[i]-L[j])<=2000 and L[i]**2+L[j]**2>=S
    if i<2 and (j<2 or j>=6):return ("flat",f)
    if i<2:
        if stable and U[i]**2<=3*(L[j]**2-S):return ("sq",f)
        return ("flat",f)
    if j<6 and stable:return ("logpair",f)
    if j==6 and stable:return ("frozenHigh",f)
    if 2<=i<6 and j>=7 and L[i]>=3013:
        assert stable and U[j]==L[j]==O
        return ("fixedOuter",f)
    if i==6 and j>=7:
        assert U[j]==L[j]==O and U[6]**2+S<O*O
        return ("fixed",angle(q(L[6],O)))
    return ("flat",f)

def at(i,j,tag,z,L,U,p,h):
    if tag in ("flat","fixed"):return z
    if tag=="sq":return sq_alpha(p[i],h[j-2])
    x=h[i-2]
    if tag=="fixedOuter":return angle(q(x,O))
    if tag=="frozenHigh":return angle(q(x,U[6]))
    assert tag=="logpair"
    y=h[j-2]
    if x==y:return diag_tick(x,min(U[i],U[j]))
    return angle(q(x,y))

def join(*paths):
    assert all(x[-1]==y[0] for x,y in zip(paths,paths[1:]))
    v=list(paths[0])
    for path in paths[1:]:v.extend(path[1:])
    assert v[0]==v[-1]
    w=tuple(v[:-1])
    assert len(w)==len(set(w))
    return w

def frames(chart,g):
    m,s=chart;c,a,b,d=m
    assert s[0]==0 and s[-1]==5
    side=[]
    for i,(x,y) in enumerate(zip(m,m[1:])):
        z=tuple(7+j for j in range(s[i]+1,s[i+1]+1))
        assert z
        side.append([(x,y),(x,*z,y)])
    side[1].append((a,0,b))
    wrap=[(d,6,c),(d,13,6,c),(d,6,7,c),(d,13,6,7,c),(d,1,c)]
    LA=[(1,c)];RB=[(d,1)]
    if g==0:
        wrap.extend(((d,6,1,c),(d,13,6,1,c)))
        RB.extend(((d,6,1),(d,13,6,1)))
    else:
        assert g==4
        wrap.extend(((d,1,6,c),(d,1,6,7,c)))
        LA.extend(((1,6,c),(1,6,7,c)))
    out={join(*x) for x in itertools.product(*side,wrap)}
    out.update(join(x,y,(a,0),(0,1)) for x,y in itertools.product(LA,side[0]))
    out.update(join((0,b),y,x,(1,0)) for y,x in itertools.product(side[2],RB))
    out.update(((1,a,0),(0,b,1)))
    assert 1<=len(out)<=100
    drop=[]
    for cyc in sorted(out):
        es=list(zip(cyc,cyc[1:]+cyc[:1]))
        assert sum(not ordered(x,y,m,s,g) for x,y in es)==1
        drop.append((cyc,[tuple(sorted(e)) for e in es]))
    return drop

def mix(A,B):
    lo,hi=F(0),F(1)
    for a,b in zip(A,B):
        t=a-b
        if t==0:
            if b<=0:return None
        elif t>0 and b<=0:
            lo=max(lo,F(-b,t))
        elif t<0 and a<=0:
            hi=min(hi,F(-b,t))
        if lo>=hi:return None
    p=(lo+hi)/2;i,j=p.numerator,p.denominator-p.numerator
    assert i>0 and j>0
    vals=[i*a+j*b for a,b in zip(A,B)]
    if min(vals)<=0:return None
    return [i,j,str(lo),str(hi),str(F(min(vals),i+j))]

def tighten(old,mode,cert,checked):
    L,U=old["lo"][:],old["hi"][:]
    hit=[(x["excludedClosedTail"],x["scoreTicks"]) for x in checked if x["mode"]==mode]
    for rule,m in hit:
        e=[x for x in cert["positive"] if x["baseLo"]==L and x["baseHi"]==U and x["mode"]==mode and
             x["rule"]==rule and x["scoreTicks"]==m]
        if not e:continue
        assert len(e)==1 and m>0
        t,i,n=rule
        if t=="end_lower_strict":L[i]=n
        else:
            assert t=="end_upper_strict"
            U[i]=n
    for i in range(1,7):L[i]=max(L[i],L[i-1])
    for i in range(5,-1,-1):U[i]=min(U[i],U[i+1])
    assert all(a<=b for a,b in zip(L,U))
    return L,U

C720="06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175"
C721="227a729243491f1117419bc81cd710f7c6b8fd67c49fae8b87eacde06be8c557"
KINK=3013

@cache
def diag_tick(r,R):
    assert 1000<r<=R
    N=(R*R-10**6)*K*K
    c=isqrt(N)
    if c*c<N:c+=1
    assert (c-1)**2<N<=c*c
    b=F(2000*K,c)/PI_UP
    assert b>0 and (b*PI_UP)**2*(R*R-10**6)<=4*10**6
    t=F(R-r,R+r);assert 0<=t<1
    L=2*(t+t**3/3+t**5/5+t**7/7)
    return angle(q(R,R))+(b*T*L).__floor__()

def closed_parts(B):
    L0,U0=B["lo"],B["hi"]
    assert L0[5]>KINK
    parts=[]
    for k in range(5):
        L,U=L0[:],U0[:]
        for i in range(2,6):
            if i<2+k:U[i]=min(U[i],KINK)
            else:L[i]=max(L[i],KINK)
        L=[max(L[:i+1]) for i in range(7)]
        U=[min(U[i:]) for i in range(7)]
        if any(a>b for a,b in zip(L,U)):continue
        assert all(U[i]<=KINK if i<2+k else KINK<=L[i] for i in range(2,6))
        parts.append((k,L,U))
    assert 1<=len(parts)<=4
    return parts

C722="178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81"
C726="633c3d2c13b30c2bd6a21bffae53d533f2cc0de34da3b553374c33afbd5775d4"

def chord_parameters(e,L,U,tag):
    i,j=e
    if tag[0]!="flat" or i>=2 or not 2<=j<=5:return None
    d=max(0,L[j]-U[i])
    if d>=2000:return None
    cap=1-F(S-d*d,2*U[i]*U[j])
    if cap<0:return None
    b=angle(cap)
    if b<=0:return None
    return b,2000-d

def chord_at(i,j,formula,p,h):
    b,d=formula
    z=isqrt(p[i]*K*K);assert 0<z and z*z<=p[i]*K*K<(z+1)**2
    x=F(b*((2000-h[j-2])*K+z),d*K)
    return x.numerator//x.denominator

def varying_high(i,j,z,L,U,p,h,H):
    if i<2 and j==6:
        assert L[6]-U[1]>=2000
        return 0
    if 2<=i<=5 and j==6:
        assert U[6]-L[i]<=2000 and L[6]**2+L[i]**2>=S
        assert U[i]<L[6]
        return angle(q(h[i-2],H))
    if i==6 and j>=7:
        assert L[j]==U[j]==O and O-L[6]<=2000 and L[6]**2+O*O>=S
        return angle(q(H,O))
    return at(i,j,*z,L,U,p,h)

def eligible_words(A,ch):
    out=[]
    for cyc,edges in A:
        Kc=sorted(set(edges)&set(ch))
        assert len(Kc)<=2 and all(e[0]==0 for e in Kc)
        for k in range(len(Kc)+1):
            for B in itertools.combinations(Kc,k):
                O=set(B)
                out.append(((cyc,B),tuple((e,e in O) for e in edges)))
    assert len(out)<=400
    return out


C730="dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d"
C742="791bc8091650d0ba2680ad73b3b6987724fc1ab4019b054a83823d51239de22f"
C745="936c5f35df494c173bb8e049dceb98b5cccb66cf2974c416156772fac8cf9e91"
C752="7a48b97c3a579967beda7066fe7d20c857897df0cdf016a076d3a2d9810734a1"
A750="93c5313b091418e797a20740d5417c3f290695e662e264925db3d4da2f0c730a"
SUM_CAP=6376
KINK=3013
KEYS={(h,g,k) for h in (12,14,17) for g in (0,4) for k in range(2+int(h!=12))}

def block_vertices(L,U):
    total=set();boxCorners=set()
    for mask in range(8):
        block=[[2]]
        for i in range(3,6):
            if mask & (1<<(i-3)):block.append([i])
            else:block[-1].append(i)
        mn=[max(L[i] for i in b) for b in block];mx=[min(U[i] for i in b) for b in block]
        if any(a>b for a,b in zip(mn,mx)):continue
        a,b=(next(j for j,g in enumerate(block) if i in g) for i in (4,5))
        opts=[sorted({x,y}) for x,y in zip(mn,mx)]
        def put(policy,base):
            C=[V if k not in policy else [policy[k]] for k,V in enumerate(opts)]
            for d in itertools.product(*C):
                if any(v<w for w,v in zip(d,d[1:])) or any(not l<=z<=u for l,z,u in zip(mn,d,mx)):continue
                point=tuple(d[i] for i,g in enumerate(block) for j in g)
                if base:boxCorners.add(point)
                if point[2]+point[3]<=SUM_CAP:total.add(point)
        put({},True)
        if a==b:put({a:SUM_CAP//2},False)
        else:
            for p,q in ((a,b),(b,a)):
                for z in opts[p]:put({p:z,q:SUM_CAP-z},False)
    assert 0<len(total)<=32
    return sorted(total),sum(a[2]+a[3]>SUM_CAP for a in boxCorners)

@cache
def raw_diagonal(r,R):
    assert 1000<r<=R
    s=(R*R-10**6)*K*K
    n=isqrt(s);j=n if n*n==s else n+1
    assert (j-1)**2<s<=j*j
    c=F(2000*K,R*j)/PI_UP
    assert 0<c and (c*PI_UP*R)**2*(R*R-10**6)<=4*10**6
    return angle(q(R,R))+(T*c*(R-r)).__floor__()

def scale_low(P,U):
    v=min(p*q for p,q in P)
    j=isqrt(v*K*K)
    assert 0<j and j*j<=v*K*K<(j+1)**2 and F((U[0]**2+U[1]**2-S)*K,2*j)<=1
    return j

def exact_recipe_edge(e,p,h,H,L,U,tables,lowProd):
    i,j=e
    if e==(0,1):
        v=F((p[0]+p[1]-S)*K,2*lowProd);assert 0<=v<=1
        return angle(v)
    if 2<=i<j<=5 and h[i-2]==h[j-2]:
        return raw_diagonal(h[i-2],min(U[i],U[j]))
    return varying_high(i,j,tables[e],L,U,p,h,H)

def normalize_cycle(w):
    w=tuple(w);s=w.index(min(w))
    assert len(w)>1 and len(set(w))==len(w)
    return w[s:]+w[:s]

def fixed_words(chart,g,rows,outer,C):
    mids,slots=chart;c,a,b,d=mids
    assert slots==[0,2,3,5]
    src=[outer,[a,b,11,12,13,6,7,8,9],[0,b,d,1],[1,c,a,0],[c,a,0,b,d,1]]
    for x in rows:
        for w in (x["lowerCycle"],x["secondExactRecipeOrUpper"]):
            assert w is not None and sum(w[1])==w[2]>0
            src.append(w[0])
    words=sorted({normalize_cycle(w) for w in src})
    assert len(words)<=13
    result=[]
    for w in words:
        E=list(zip(w,w[1:]+w[:1]))
        n=sum(not ordered(x,y,mids,slots,g) for x,y in E)
        assert 1<=n<14
        E=[tuple(sorted(z)) for z in E]
        altered=sorted(set(C)&set(E));assert len(altered)<=2
        for j in range(len(altered)+1):
            for S0 in itertools.combinations(altered,j):
                H=set(S0)
                result.append(((w,S0,n),[(e,e in H) for e in E]))
    assert len(result)<=52
    return result

def main():
    start=time.perf_counter();assert pi_check()
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()==SRC_SHA
    inp=sys.stdin.buffer.read().split(b"\n",4);assert len(inp)==5
    inp=[x+b"\n" for x in inp[:4]]+[inp[4]]
    assert [hashlib.sha256(z).hexdigest() for z in inp]==[C730,C742,C745,C752,A750]
    A,B,C,Fence,D=map(json.loads,inp)
    assert Fence["evenClosedCap"]==SUM_CAP and Fence["sourceBudget"]==C745 and Fence["strictSumCap"]==6375
    V=D
    assert V["verifiedBox0Pieces"]==16 and V["actualStrictR4All"]==3188 and V["actualStrictR4Shape12"]==3108
    chart=shapes(raw)
    todo={(r["mode"][0],r["mode"][1],p["k"]):p for r in A["rows"] if r["box"]==0
          for p in r["parts"] if p["closure"] is None}
    ext={tuple(x["mode"]):x for x in C["verifiedModePieces"]};assert set(ext)==set(todo)==KEYS
    new=[];stats=[0,0,0,0,0];max_pairs=21216;wins=0
    for key,part in todo.items():
        sh,g,k=key
        L,U=part["lo"][:],part["hi"][:]
        U[4]=min(U[4],3108 if ext[key]["extendedAAdjacentFence"]==3108 else 3188)
        U=[min(U[i:]) for i in range(7)]
        assert all(x<=y for x,y in zip(L,U)) and 27*min(L[2:6])**2>=128*10**6
        LV=acute_vertices(L,U);HV,rejected=block_vertices(L,U)
        active=sum(x[2]+x[3]==SUM_CAP for x in HV)
        qs=scale_low(LV,U)
        points=list(itertools.product(LV,(L[6],U[6]),HV))
        assert 3740<=L[6]<U[6]<=3785 and L[6]-U[1]>=2000 and U[5]<L[6]
        L1=L+[O]*7;U1=U+[O]*7
        rr=[row for row in B["rows"] if row["role"]==list(key)]
        assert len(rr)==4 and all(row["status"]=="exact-point-excluded" for row in rr)
        first=fixed_words(chart[sh],g,rr,ext[key]["actualR4R5OuterWalk"],{})
        E=sorted({e for _,es in first for e,_ in es})
        tags={e:classify(*e,L1,U1) for e in E}
        ch={e:v for e in E if (v:=chord_parameters(e,L1,U1,tags[e])) is not None}
        W=fixed_words(chart[sh],g,rr,ext[key]["actualR4R5OuterWalk"],ch)
        c={(e,False):[exact_recipe_edge(e,p,v,H,L1,U1,tags,qs) for p,H,v in points] for e in E}
        c.update({(e,True):[chord_at(*e,v,p,h) for p,_,h in points] for e,v in ch.items()})
        Z=[(w,[sum(x)-T*w[2] for x in zip(*(c[a] for a in arcs))]) for w,arcs in W]
        stats[0]+=len(points);stats[1]+=len(Z)*len(points);stats[2]+=active;stats[3]+=rejected
        assert stats[0]<=2000 and stats[1]<=104000
        m={z:min(v) for z,v in Z}
        order=sorted(Z,key=lambda z:(-m[z[0]],z[0]))
        best=None
        if m[order[0][0]]>0:
            v,h=order[0];best={"kind":"single","mix":[1],"recipes":[v],"min":m[v],"scores":[h]}
        else:
            for (a,ax),(b,bx) in itertools.combinations(order,2):
                stats[4]+=1;assert stats[4]<=max_pairs
                cert=mix(ax,bx)
                if cert is not None:
                    best={"kind":"mixture","mix":cert[:2],"recipes":[a,b],"ratioOpen":cert[2:4],"min":cert[-1],"scores":[ax,bx]}
                    break
        if best is not None:wins+=1
        new.append({"key":key,"low":LV,"radiiVertices":HV,"lo":L,"hi":U,"activeCount":active,
                    "excludedIndependentCorners":rejected,"lowProductRootLo":qs,
                    "chordParameters":[[e,v] for e,v in ch.items()],
                    "bestSingle":m[order[0][0]],"chosen":best})
    assert len(new)==16 and stats[2]>0 and stats[3]>0
    by={}
    for row in new:by.setdefault(tuple(row["key"][:2]),[]).append(row["chosen"] is not None)
    whole=sum(all(v) for v in by.values())
    assert len(by)==6
    print(json.dumps({"scope":"Only 16 fixed residual box0 domains, active coupled raw-sum and known fixed direct cycles; no split or graph search.",
       "hashes":[C730,C742,C745,C752,A750,SRC_SHA],"stats":stats,"closedParts":wins,"remainingParts":16-wins,
       "closedWholeModes":whole,"remainingWholeModes":6-whole,"rows":new,"elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))
if __name__=="__main__":
    main()
