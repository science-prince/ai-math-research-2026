# V720 fixed first-band cycle family for V718 ordered/acute vertex rounding.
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
    if x==y:x=y=min(U[i],U[j])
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

def main():
    start=time.perf_counter();assert pi_check()
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()==SRC_SHA
    X=sys.stdin.buffer.read().split(b"\n",2);assert len(X)==3
    X=[X[0]+b"\n",X[1]+b"\n",X[2]]
    for a,h in zip(X,(V665,V716,V719)):assert hashlib.sha256(a).hexdigest()==h
    R,D,proof=map(json.loads,X)
    assert R["sourceBasis"]==SRC_SHA and D["basisSHA"]==SRC_SHA and D["priorSHA"]==V665
    assert proof["exit_code"]==0
    checked=json.loads(proof["output"].splitlines()[1])["verifiedStrongestFences"]
    assert len(checked)==4
    chart=shapes(raw);boxes=[r for r in R["proof"] if r["band"]==0]
    assert len(boxes)==4 and sum(len(x["residual"]) for x in boxes)==25
    proofs=[];closed=0;tests=0;vc=0;mc=0
    for ci,B in enumerate(boxes):
      for sh,g,*_ in B["residual"]:
        L,U=tighten(B,[sh,g],D,checked)
        LV=acute_vertices(L,U);HV=ordered_vertices(L,U)
        points=list(itertools.product(LV,HV));vc+=len(points);assert vc<=V_BUDGET
        A=frames(chart[sh],g)
        L1=L+[O]*7;U1=U+[O]*7
        relevant=sorted({e for _,edges in A for e in edges})
        tag={e:classify(*e,L1,U1) for e in relevant}
        v={e:[at(*e,*tag[e],L1,U1,p,h) for p,h in points] for e in relevant}
        vals=[(w,[sum(Q)-T for Q in zip(*(v[e] for e in es))]) for w,es in A]
        work=len(vals)*len(points);tests+=work;assert tests<=WORK_BUDGET
        worst={w:min(z) for w,z in vals}
        order=sorted(vals,key=lambda r:(-worst[r[0]],r[0]))
        win=None
        if worst[order[0][0]]>0:
            w,q=order[0];win={"kind":"single","cycles":[w],"weights":[1],"minimumTicks":min(q),"scores":[q]}
        else:
            choose={w for w,_ in order[:6]}
            for li in range(len(LV)):
                s=li*len(HV);t=s+len(HV)
                w,q=max(order,key=lambda wq:min(wq[1][s:t]))
                choose.add(w)
            select=[x for x in order if x[0] in choose]
            assert len(select)<=11
            for (a,Aa),(b,Bb) in itertools.combinations(select,2):
                mc+=1;assert mc<=1375
                z=mix(Aa,Bb)
                if z is not None:
                    win={"kind":"mix","cycles":[a,b],"weights":z[:2],"minimumTicks":z[4],
                         "ratioOpen":z[2:4],"scores":[Aa,Bb]}
                    break
        if win is not None:closed+=1
        proofs.append({"box":ci,"mode":[sh,g],"lo":L,"hi":U,"vertices":len(points),"low":LV,
                "orderedMediaCount":len(HV),"strongestSingle":worst[order[0][0]],"closure":win})
    print(json.dumps({"version":"V720","scope":"Fixed first-band 25 modes, full low acute and ordered medium endpoint relaxation, no recursive split or graph search.",
       "sourceBasis":SRC_SHA,"inputSha256":[V665,V716,V719],"evaluatedOrderVertices":vc,"checkedFixedRecipeScores":tests,
       "checkedRatios":mc,"closedIncidences":closed,"remainingIncidences":25-closed,"rows":proofs,
       "elapsedSeconds":round(time.perf_counter()-start,6)},sort_keys=True))
if __name__=="__main__":
    main()
