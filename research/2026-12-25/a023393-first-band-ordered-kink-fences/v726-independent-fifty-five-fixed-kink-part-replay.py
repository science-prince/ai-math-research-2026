# V726 independent full cover and exact 55 selected V722 first-band part witnesses.
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json,math,re,sys,time

CERT="da6ac821d8eb5c9efa93bcaa4c6f90e3d6b2ead59cef2f225d8eb0f92e7f1a14"
SRC="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
PRIOR="eebd4ff3186fd42f9a897ca48036c4499c5c850a7d1f66cc85c9abc208474e25"
O=5013; T=1_000_000; P=Fraction(3141592654,10**9); K=3013
TARGET={((1,4),("end_lower_strict",2,2750)):4861,((4,4),("end_lower_strict",2,2750)):4861,
        ((14,0),("end_upper_strict",4,3050)):2108,((17,0),("end_upper_strict",4,3050)):2108}
SAMPLES=0

def q(x,y):
    return Fraction(x*x+y*y-4_000_000,2*x*y)

def lc(k):
    x=P*k/T
    return sum(Fraction((-1)**j,math.factorial(2*j))*x**(2*j) for j in range(8))

def tick(c):
    assert c>=0
    if c>=1:return 0
    if c==0:return 500000
    lo,hi=0,500001
    while lo+1<hi:
        m=(lo+hi)//2
        if lc(m)>=c:lo=m
        else:hi=m
    assert lc(lo)>=c
    return lo

def valid_pi():
    def at(k,n):
        return sum(Fraction((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n))
    x=Fraction(1,5);y=Fraction(1,239)
    d=2*x/(1-x*x)
    e=2*d/(1-d*d)
    assert (e-y)/(1+e*y)==1 and 0<4*x<1
    assert 3<16*at(5,10)-4*at(239,5)<16*at(5,9)-4*at(239,4)<P<4

C720="06ef5f20b649f8bfd60fb14914a567547d9b94117ed9991e05520d8ec711b175"
C719="83a1edbb593be1faf4649b8b8cd49976fd06e60c30b82af34e73ef8fb6c036de"
wins={(1,(14,0)):27571,(1,(17,0)):27429,(2,(4,0)):1612,
      (3,(14,0)):1117,(3,(14,4)):1117,(3,(17,0)):1117}
S=4*10**6; Kroot=10**6
from functools import lru_cache
tick=lru_cache(None)(tick)

def low_corners(lo,hi):
    x=[lo[0]**2,hi[0]**2];y=[lo[1]**2,hi[1]**2]
    assert 0<x[0]<=x[1]<y[0]<=y[1]
    v={(a,b) for a,b in product(x,y) if a+b>=S}
    v|={(a,S-a) for a in x if y[0]<=S-a<=y[1]}
    v|={(S-b,b) for b in y if x[0]<=S-b<=x[1]}
    assert 1<=len(v)<=5
    return sorted(v)

def media_corners(lo,hi):
    E=sorted({n for i in (2,3,4,5) for n in (lo[i],hi[i])})
    A=[[x for x in E if lo[i]<=x<=hi[i]] for i in (2,3,4,5)]
    v=[z for z in product(*A) if z[0]<=z[1]<=z[2]<=z[3]]
    assert 1<=len(v)<=54
    return v

def rails(r,mode,D,checks):
    a=r["lo"][:];b=r["hi"][:];F=[]
    for x in checks:
        chosen=next(e for e in D["positive"] if e["mode"]==x["mode"] and e["rule"]==x["excludedClosedTail"]
                  and e["scoreTicks"]==x["scoreTicks"])
        if [chosen["baseLo"],chosen["baseHi"],chosen["mode"]]==[a,b,mode]:
            name,i,z=chosen["rule"]
            assert a[i]<z<b[i] and chosen["scoreTicks"]>0
            F.append(chosen["rule"])
            if name=="end_lower_strict":a[i]=z
            else:
                assert name=="end_upper_strict"
                b[i]=z
    return ([max(a[:x+1]) for x in range(7)],[min(b[x:]) for x in range(7)],F)

def point_angle(i,j,a,b,lo,hi):
    assert i<j and all(0<u<=v for u,v in zip(lo,hi))
    other=max(q(lo[i],hi[j]),q(hi[i],hi[j]))
    flat_tick=500000 if other<0 else tick(other)
    phys=max(hi[i]-lo[j],hi[j]-lo[i])<=2000 and lo[i]**2+lo[j]**2>=S
    if i<2 and 2<=j<=5 and phys and hi[i]**2<=3*(lo[j]**2-S):
        p=a[i]; y=b[j-2];r=math.isqrt(p*Kroot*Kroot)
        assert 0<r and r*r<=p*Kroot*Kroot<(r+1)**2
        return tick(Fraction((p+y*y-S)*Kroot,2*y*r))
    if i>=2 and j<=5 and phys:
        x,y=b[i-2],b[j-2]
        if x==y:return diagonal(x,min(hi[i],hi[j]))
        return tick(q(x,y))
    if i>=2 and j==6 and phys:
        return tick(q(b[i-2],hi[6]))
    if 2<=i<=5 and j>=7 and lo[i]>=K:
        assert phys and lo[j]==hi[j]==O
        return tick(q(b[i-2],O))
    if i==6 and j>=7:
        assert lo[j]==hi[j]==O and hi[6]**2+S<O*O
        return tick(q(lo[6],O))
    return flat_tick

def directions(cyc,shape,side):
    m,s=shape
    assert m[0]==6 and s[0]==0 and sorted(m[1:])==[2,3,4,5]
    a,b,c,d=m[1:]
    order=[6,1,a,b,0,c,d] if side==0 else [6,a,b,0,c,d,1]
    full=[6]
    slots=dict(zip(s[1:],m[1:]))
    for i in range(7):
        full.append(7+i)
        if i in slots:full.append(slots[i])
    assert len(full)==12 and len(set(full))==12
    assert len(cyc)==len(set(cyc))
    edges=list(zip(cyc,cyc[1:]+cyc[:1]))
    pos=[order if min(x,y)<2 else full for x,y in edges]
    assert sum(P.index(x)>P.index(y) for (x,y),P in zip(edges,pos))==1
    return [tuple(sorted(e)) for e in edges]

C722="178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81"
ACT721="227a729243491f1117419bc81cd710f7c6b8fd67c49fae8b87eacde06be8c557"

@lru_cache(None)
def diagonal(r,R):
    assert 1000<r<=R
    z=(R*R-1000000)*Kroot*Kroot
    t=math.isqrt(z)
    c=t if t*t==z else t+1
    height=Fraction(c,Kroot)
    assert (c-1)**2<z<=c*c
    coeff=Fraction(2000,1)/(P*height)
    assert coeff>0 and (coeff*P)**2*(R*R-1000000)<=4000000
    v=Fraction(R-r,R+r)
    correction=2*T*coeff*sum(v**k/k for k in (1,3,5,7))
    return tick(q(R,R))+correction.numerator//correction.denominator

def parts(m):
    ans={}
    for k in range(5):
        l=m["lo"][:]
        u=m["hi"][:]
        for i in range(4):
            if i<k:u[i+2]=min(u[i+2],K)
            else:l[i+2]=max(l[i+2],K)
        L=[max(l[:i+1]) for i in range(7)]
        U=[min(u[i:]) for i in range(7)]
        if all(a<=b for a,b in zip(L,U)):ans[k]=(L,U)
    assert set(ans)=={0,1,2,3}
    return ans

def main():
    st=time.perf_counter();valid_pi()
    B=Path(sys.argv[1]).read_bytes();assert sha256(B).hexdigest()==SRC
    tmp=B.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    shapes=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in
            re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",tmp)]
    assert len(shapes)==18
    e=sys.stdin.buffer.read().split(b"\n",2);assert len(e)==3
    e=[e[0]+b"\n",e[1]+b"\n",e[2]]
    assert [sha256(v).hexdigest() for v in e]==[C720,C722,ACT721]
    C,N,A=map(json.loads,e)
    assert C["sourceBasis"]==N["sourceBasis"]==SRC and N["inputSha256"]==[C720,ACT721]
    assert A["exit_code"]==0
    D=json.loads(A["output"].splitlines()[1])
    old={(r["box"],tuple(r["mode"])):r for r in C["rows"] if r["closure"] is None}
    assert len(old)==19 and set(old)=={(j,tuple(m)) for j,m in D["remaining"]}
    assert len(N["rows"])==19 and N["parts"]==N["evaluated"]==76 and not N["softTimeStop"]
    good=[];bad=[];acc=total=edges=cycles=0;minima=[]
    for w in N["rows"]:
        box,sh,g=w["box"],*w["mode"]
        kw=(box,(sh,g));m=old.pop(kw)
        assert [m["lo"],m["hi"]]==[w["oldLo"],w["oldHi"]]
        Q=parts(m)
        children=[];retained=[]
        for s in w["parts"]:
            k=s["k"];L,U=Q.pop(k)
            assert L==s["lo"] and U==s["hi"] and not s.get("pending")
            Tlo=low_corners(L,U);Thi=media_corners(L,U)
            assert Tlo==[tuple(v) for v in s["low"]] and len(Thi)==s["orderedMediaCount"]
            assert len(Tlo)*len(Thi)==s["vertices"]
            if s["closure"] is None:
                retained.append(k)
                continue
            Z=s["closure"];ws=Z["weights"]
            assert all(isinstance(x,int) and x>0 for x in ws)
            assert len(ws)==len(Z["cycles"]) and (len(ws)==1 if Z["kind"]=="single" else len(ws)==2)
            if Z["kind"]=="single":assert ws==[1]
            else:
                assert Z["kind"]=="mix"
                r=Fraction(ws[0],sum(ws));a,b=map(Fraction,Z["ratioOpen"]);assert 0<=a<r<b<=1
            L1=L+[O]*7;U1=U+[O]*7
            SS=[]
            for cyc in Z["cycles"]:
                E=directions(cyc,shapes[sh],g)
                vals=[sum(point_angle(i,j,p,h,L1,U1) for i,j in E)-T for p,h in product(Tlo,Thi)]
                SS.append(vals);edges+=len(vals)*len(E);cycles+=1
            assert SS==Z["scores"]
            score=min(sum(k*v for k,v in zip(ws,x)) for x in zip(*SS))
            q=Fraction(score,sum(ws))
            assert q==Fraction(Z["minimumTicks"])>0
            minima.append(q);children.append(k);total+=s["vertices"];acc+=1
        assert not Q and len(children)+len(retained)==4
        assert (not retained)==w["whole"]
        if retained:bad.append([box,[sh,g],retained])
        else:good.append([box,[sh,g]])
    assert not old and acc==N["closedParts"]==55 and len(good)==N["closedWholeIncidences"]==11
    assert sum(len(x[2]) for x in bad)==21 and len(bad)==N["remainingWholeIncidences"]==8
    print(json.dumps({"wholeContinuousClosures":good,"residualModesAndParts":bad,"verifiedRoads":cycles,
      "verifiedClosedParts":acc,"fullCoverParts":76,"uniquePartVertices":total,"edgeValues":edges,
      "minPartMarginTicks":str(min(minima)),"elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
