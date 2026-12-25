# V740 independent immutable V738 three-piece analytic endpoint and address replay.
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


C722="178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81"
C730="dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d"
TGT={(3,4,4,2):(3,2521),(3,12,0,1):(2,2521)}

def sqangle(P,R):
    t=math.isqrt(P*Kroot*Kroot)
    assert 0<t and t*t<=P*Kroot*Kroot<(t+1)**2
    return tick(Fraction((P+R*R-S)*Kroot,2*t*R))


C737="bb42af5cac89a27f5784acb0586b9e5fa19d59bce9ef6ea2ae5a190f91e9c426"
C738="ec08e0ba7f145ea183721f41a8fd7f8d50976bc5253f042ed98b9d53eba8ce47"
B0=3018;A0=3070;HP=3740
WANTED={(4,4,0),(4,4,1),(12,0,0)}

def wraps(word,order):
    assert len(set(word))==len(word)
    return sum(order.index(i)>order.index(j) for i,j in zip(word,word[1:]+word[:1]))

def reconstruct(passData,maj,minor,V,L,U,lowProduct):
    assert 2613<=maj<=3195 and 2613<=minor<=3195
    assert maj>L[0] and minor>L[1] and maj-L[0]<=2000 and minor-L[1]<=2000
    assert U[0]**2<=3*(maj*maj-S) and U[1]**2<=3*(minor*minor-S)
    assert maj**2+L[0]**2>=S and minor**2+L[1]**2>=S
    K0=math.isqrt(lowProduct*Kroot*Kroot)
    assert K0*K0<=lowProduct*Kroot*Kroot<(K0+1)**2
    c0=Fraction(K0,Kroot)
    assert lowProduct>0 and 2*c0>=U[0]**2+U[1]**2-S
    seq=[]
    for p,r in V:
        z=Fraction(p+r-S,1)/(2*c0)
        assert 0<=z<=1
        ys=[sqangle(p,maj),tick(q(maj,minor)),sqangle(r,minor),tick(z)]
        seq.append([p,r,ys,sum(ys)-T])
    m=min(x[-1] for x in seq)
    assert passData=={"caps":[maj,minor],"rows":seq,"min":m}
    assert m>0
    return m,K0

def main():
    st=time.perf_counter();valid_pi()
    raw=Path(sys.argv[1]).read_bytes();assert sha256(raw).hexdigest()==SRC
    tmp=raw.decode().split("def shapeAtlas : List (List Nat × List Nat) :=",1)[1].split("\ndef labels ",1)[0]
    chart=[(list(map(int,x.split(","))),list(map(int,y.split(",")))) for x,y in
           re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)",tmp)]
    assert len(chart)==18
    inp=sys.stdin.buffer.read().splitlines(keepends=True)
    assert len(inp)==3 and [sha256(z).hexdigest() for z in inp]==[C730,C737,C738]
    H,J,P=map(json.loads,inp);assert H["inputs"][-1]==SRC and H["remainingParts"]==19
    A={(r["mode"][0],r["mode"][1],w["k"]):w for r in H["rows"] if r["box"]==3 for w in r["parts"] if w["closure"] is None}
    assert set(A)==WANTED and P["bKnot"]==B0 and P["forcedACap"]==A0
    assert J["sharperThresholdStrict"]==3108 and {tuple(x["mode"]) for x in J["certifiedPieces"]}==WANTED
    z=Fraction(1000*(O*O-3195**2-S),2*O*3195**2)
    v=Fraction(1000*(3195**2-K*K+S),2*K**3)
    assert z>Fraction(1,10)>v>0
    assert q(3195,O)>Fraction(31,32) and all(0<=q(a,b)<Fraction(9,10) for a,b in product((K,3195),repeat=2))
    assert 1-Fraction(31,32)**2<Fraction(1,16) and 1-Fraction(9,10)**2>Fraction(4,25)
    assert 3195**2-2613**2<S and O*O>3785**2+S
    G={tuple(r["mode"]):r for r in P["threeCheckedPieces"]};assert set(G)==WANTED
    for key,B in A.items():
        h,g,k=key
        L,U=B["lo"],B["hi"]
        assert L[:2]==[1200,1550] and U[:2]==[1420,1700]
        m,s=chart[h]
        c,a,b,d=m[1:]
        assert a==4 and b in (2,3) and c in (2,3) and b!=c and d==5
        assert s[1:]==[0,2,3,5] and U[d]==3195 and L[6]>=HP and U[6]<=3785
        assert L[b]<B0<U[b] and L[a]<A0<U[a] and min(L[a],L[b])>=K and max(U[a],U[b])<=3195
        assert L[c]>=2613 and U[1]<L[c]
        inner=[6,1,c,a,0,b,d] if g==0 else [6,c,a,0,b,d,1]
        backbone=[6,7,c,8,9,a,10,b,11,12,d,13]
        e=G[key];assert e["rightCycle"]==[0,b,d,1] and e["leftCycle"]==[1,c,a,0]
        assert e["outerCycle"]==[a,b,11,12,13,6,7,8,9]
        assert wraps(e["rightCycle"],inner)==wraps(e["leftCycle"],inner)==wraps(e["outerCycle"],backbone)==1
        # Both closed B domains include B0; high side loses all A>=A0, then C<=A.
        assert [L[b],B0][1]==[B0,U[b]][0] and c<a
    V=low_corners([1200,1550],[1420,1700]);Qmin=min(p*q for p,q in V)
    right,u=reconstruct(P["right"],B0,3195,V,[1200,1550],[1420,1700],Qmin)
    left,v=reconstruct(P["left"],A0,A0,V,[1200,1550],[1420,1700],Qmin)
    w=[tick(q(A0,O)),tick(q(B0,O)),tick(q(A0,B0)),2*tick(q(HP,O)),4*tick(q(O,O))]
    outer=sum(w)-T
    assert [right,outer,left]==[3663,2500,8772] and outer==P["outerMarginTicks"] and w==P["outerTicks"]
    assert u==v==P["scaledProductRootLo"] and Qmin==P["lowProductSquareMin"]
    assert P["allThreePartsClosed"] and P["remainingFirstBandParts"]==16 and P["remainingFirstBandModes"]==6
    print(json.dumps({"verifiedParts":sorted(WANTED),"remainingModes":6,"remainingPieces":16,
       "endpoints":[right,outer,left],"matchingLowPolygonRows":2*len(V),"proofScope":
       "Only previously unresolved box3 part keys now all closed; first band still open.", 
       "elapsedSeconds":round(time.perf_counter()-st,6)},sort_keys=True))
if __name__=="__main__":
    main()
