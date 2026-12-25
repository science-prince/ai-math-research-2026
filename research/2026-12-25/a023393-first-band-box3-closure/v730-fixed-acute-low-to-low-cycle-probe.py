# V730 fixed low-to-low cycles only on original 21 parts with joint acute clearance.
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
C727="668660828b8125e4018475bb11c80ffb5d638528626a238badd5cba54894d93b"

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
    if (i,j)==(0,1):
        d=2*L[0]*L[1]
        assert U[0]**2+U[1]**2-S<=d and d>0
        v=F(p[0]+p[1]-S,d)
        assert 0<=v<=1
        return angle(v)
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
    assert len(out)<=20
    return out

def main():
    st=time.perf_counter();assert pi_check()
    raw=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(raw).hexdigest()==SRC_SHA
    e=sys.stdin.buffer.read().split(b"\n",2);assert len(e)==3
    e=[e[0]+b"\n",e[1]+b"\n",e[2]]
    assert [hashlib.sha256(x).hexdigest() for x in e]==[C722,C727,C726]
    N,Z,A=map(json.loads,e);assert A["exit_code"]==0 and N["sourceBasis"]==SRC_SHA
    assert Z["remainingParts"]==21 and Z["wholeNew"]==Z["positiveParts"]==0 and Z["remainingWhole"]==8
    D=json.loads(A["output"].splitlines()[1])
    carry=[]
    for w in N["rows"]:
        j=[s for s in w["parts"] if s["closure"] is None]
        if j:carry.append([w["box"],w["mode"],j])
    assert [[b,m,[p["k"] for p in s]] for b,m,s in carry]==D["residualModesAndParts"]
    assert len(carry)==8 and sum(len(x[2]) for x in carry)==21
    chart=shapes(raw)
    report=[];vTotal=0;wTotal=0;count=0;soft=False;mixes=0
    for B,mode,ps in carry:
        sh,g=mode;W=[(w,ed) for w,ed in frames(chart[sh],g) if (0,1) in ed]
        assert len(W)==10
        E=sorted({e for w,edges in W for e in edges})
        qout=[]
        for row in ps:
            L,U=row["lo"],row["hi"];k=row["k"]
            if time.perf_counter()-st>3.5:
                soft=True;qout.append({"k":k,"lo":L,"hi":U,"pending":True,"closure":None})
                continue
            assert 3740<=L[6]<U[6]<=3785 and L[6]-U[1]>=2000 and U[5]<L[6]
            LP=acute_vertices(L,U);HV=ordered_vertices(L,U)
            assert LP==[tuple(v) for v in row["low"]] and len(HV)==row["orderedMediaCount"]
            pts=list(itertools.product(LP,(L[6],U[6]),HV));vTotal+=len(pts);assert vTotal<=4042
            L1=L+[O]*7;U1=U+[O]*7
            gtags={e:classify(*e,L1,U1) for e in E}
            C={e:v for e in E if (v:=chord_parameters(e,L1,U1,gtags[e])) is not None}
            assert len(C)<=4 and all(e[0]==0 for e in C)
            good={(e,False):[varying_high(*e,gtags[e],L1,U1,x,y,H) for x,H,y in pts] for e in E}
            good.update({(e,True):[chord_at(*e,v,x,y) for x,H,y in pts] for e,v in C.items()})
            V=[(w,[sum(v)-T for v in zip(*(good[a] for a in es))]) for w,es in eligible_words(W,C)]
            wTotal+=len(V)*len(pts);assert wTotal<=80840
            m={w:min(s) for w,s in V}
            order=sorted(V,key=lambda r:(-m[r[0]],r[0]))
            win=None
            if m[order[0][0]]>0:
                w,s=order[0];win={"kind":"single","recipes":[w],"weights":[1],"minimumTicks":min(s),"scores":[s]}
            else:
                choose={w for w,_ in order[:6]}
                for i in range(2*len(LP)):
                    a=i*len(HV);b=a+len(HV)
                    w,s=max(order,key=lambda ws:min(ws[1][a:b]))
                    choose.add(w)
                sel=[x for x in order if x[0] in choose];assert len(sel)<=16
                for (a,Aa),(b,Bb) in itertools.combinations(sel,2):
                    mixes+=1;assert mixes<=2520
                    f=mix(Aa,Bb)
                    if f is not None:
                        win={"kind":"mix","recipes":[a,b],"weights":f[:2],"minimumTicks":f[-1],
                             "ratioOpen":f[2:4],"scores":[Aa,Bb]}
                        break
            if win:count+=1
            qout.append({"k":k,"lo":L,"hi":U,"vertices":len(pts),"low":LP,"orderedMediaCount":len(HV),
                  "chordCoefficients":[[e,v] for e,v in C.items()],"closure":win,
                  "largestSingleMinimum":m[order[0][0]]})
        report.append({"box":B,"mode":mode,"parts":qout,"wholeNew":all(x["closure"] is not None for x in qout)})
    assert len(report)==8 and sum(len(r["parts"]) for r in report)==21
    whole=sum(r["wholeNew"] for r in report)
    print(json.dumps({"scope":"V730 fixed 21 carried first-band parts, only low-to-low cycles with joint acute affine cosine bound, no extra cut/search graph.",
      "inputs":[C722,C727,C726,SRC_SHA],"evaluatedVertices":vTotal,"evaluatedFixedRecipeScores":wTotal,"exactRatios":mixes,
      "positiveParts":count,"remainingParts":21-count,"wholeNew":whole,"remainingWhole":8-whole,
      "softTimeStop":soft,"rows":report,"elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
