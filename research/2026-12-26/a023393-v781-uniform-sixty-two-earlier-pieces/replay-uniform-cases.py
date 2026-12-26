# V766: exact continuous per-edge affine envelope premises + rational domain-kernel multipliers.
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from functools import cache
from math import lcm
import json,runpy,sys,time
ROOT=Path("lts-research-recovery/20261226-deeper-v760-first-band-closure")
W=runpy.run_path(str(ROOT/"first-band-exact-replay.py"))
P=W["a"];PI=P["PI"];T=10**6;S=4*10**6;O=5013;CAP=6390
Q=W["q"]
def normbox(L,U):
    return [max(L[:i+1]) for i in range(7)],[min(U[i:]) for i in range(7)]

def vec(d,p,v=1):return tuple(v*int(p==i) for i in range(d))
def intervals(L,U):
    return [(vec(len(L),i),U[i]) for i in range(len(L))]+[(vec(len(L),i,-1),-L[i]) for i in range(len(L))]
def dot(A,B):return sum((x*y for x,y in zip(A,B)),F(0))
@cache
def cosine6(t):
    x=(F(t,T)*PI)**2
    return 1-x/2+x*x/24-x*x*x/720
@cache
def angle(q):
    if q<=0:return T//2
    if q>=1:return 0
    a,b=0,T//2+1
    while b-a>1:
        t=(a+b)//2
        if cosine6(t)>=q:a=t
        else:b=t
    assert a==0 or q<=cosine6(a)
    return a

def lower_rectangle(i,j,kind,lo,hi,LV):
    # Return corners of a 2D domain where the chosen physical lower expression is jointly
    # concave (acute polygon, chord) or separately concave (ordinary stable rectangle).
    U=hi+[O]*7;L=lo+[O]*7
    Sq=lambda i,x:x*x if i<2 else x
    pairs=LV if (i,j)==(0,1) else product(range(2),repeat=2)
    bounds=([Sq(i,L[i]),Sq(i,U[i])],[Sq(j,L[j]),Sq(j,U[j])])
    qconst=max(Q(L[i],U[j]),Q(U[i],U[j]))
    stable=max(U[j]-L[i],U[i]-L[j])<=2000 and L[i]**2+L[j]**2>=S
    sq=stable and i<2 and 2<=j<6 and U[i]**2<=L[j]**2-S
    if kind=="chord":
        assert i<2 and 2<=j<6 and not sq
        d=max(0,L[j]-U[i]); assert d<2000
        a=F(1)-F(S-d*d,2*U[i]*U[j]); assert 0<=a<1
        t=angle(a); assert t>0
        def fn(x,y):
            return (F(t,2000-d)*(2000-y+F(P["root_down"](x),T))).__floor__()
        category="chord"
    elif kind=="ordinary":
        if (i,j)==(0,1):
            z=P["root_down"](min(x*y for x,y in LV))
            if F((U[i]**2+U[j]**2-S)*T,2*z)<=1:
                def fn(x,y):return angle(F((x+y-S)*T,2*z))
                category="acute-polygon"
            else:
                def fn(x,y):return 0
                category="acute-zero"
        elif i<2 and j==6:
            assert 0<L[6] and 0<L[1]
            def fn(x,y):return 0
            category="zero"
        elif sq:
            assert 27*L[j]**2>=128*T
            assert U[i]**2<=L[j]**2-S
            # Positive order arc: global tangent to a log-coordinate chord, not a raw derivative.
            loR,hiR=L[j],U[j]
            R=F(loR+hiR,2)
            if loR<hiR:
                z=F(hiR-loR,hiR+loR); D=2*z
                w=(R-loR)/(R+loR); C=2*w/(1-w*w)
                assert 0<z<1 and 0<=w<1 and D>0
            def fn(x,y):
                P0=P["root_down"](x)
                def g(r):return angle(F((x+r*r-S)*T,2*r*P0))
                a,b=g(loR),g(hiR)
                assert a>=b
                if loR==hiR or a==b:return a
                H=C+F(y,R)-1
                assert H>=0
                return (a-(a-b)*H/D).__floor__()
            category="low-square-log-tangent"
        elif i>=2 and stable and min(L[i],L[j])>=2000:
            assert stable and min(L[i],L[j])>=2000
            def fn(x,y):return angle(Q(x,y))
            category="raw-stable"
        else:
            assert U[j]>=2000
            c=angle(qconst)
            def fn(x,y):return c
            category="flat"
    else:raise AssertionError(kind)
    if (i,j)==(0,1):V=LV
    else:V=sorted(set((bounds[0][x],bounds[1][y]) for x,y in pairs))
    return [(x,y,fn(x,y)) for x,y in V],category

def overdetermined_solve(M,b):
    n=len(M[0]);A=[[F(x) for x in r]+[F(z)] for r,z in zip(M,b)]
    for j in range(n):
        k=next((i for i in range(j,len(A)) if A[i][j]),None)
        if k is None:return None
        A[j],A[k]=A[k],A[j];q=A[j][j];A[j]=[x/q for x in A[j]]
        for i in range(len(A)):
            if i==j:continue
            c=A[i][j]
            if c:A[i]=[x-c*y for x,y in zip(A[i],A[j])]
    if any(l[-1] for l in A[n:]):return None
    return tuple(l[-1] for l in A[:n])

def cone(A,invariants,vertices):
    if not any(A):return []
    m=min(vertices,key=lambda v:dot(A,v))
    J=[i for i,(r,b) in enumerate(invariants) if dot(r,m)==b]
    for n in range(1,min(len(A),len(J))+1):
        for I in combinations(J,n):
            left=[[invariants[i][0][j] for i in I] for j in range(len(A))]
            v=overdetermined_solve(left,[-a for a in A])
            if v is None or any(a<0 for a in v):continue
            assert all(sum(w*invariants[i][0][j] for i,w in zip(I,v))==-A[j] for j in range(len(A)))
            assert -sum(w*invariants[i][1] for i,w in zip(I,v))==dot(A,m)
            return [(i,w) for i,w in zip(I,v) if w]
    raise AssertionError(("missing exact supporting cone",A,m,J))

def audit(ky,lo,hi,data,cycles,fitKind):
    C=W["charts"](*ky[:2]);wt={};wrap=0
    for w,cy in cycles:
        assert isinstance(w,int) and w>0 and len(cy)>=2 and len({u for u,v,_ in cy})==len(cy)
        assert all(u[1]==v[0] for u,v in zip(cy,cy[1:]+cy[:1]))
        for i,j,k in cy:
            wrap+=w*C[i,j]
            if fitKind=="fixed":i,j=sorted((i,j))
            key=(i,j,k);wt[key]=wt.get(key,0)+w
    by={}
    for ln in data:
        key,coef=ln[0],ln[-1]
        assert tuple(key) not in by and len(coef)==3
        by[tuple(key)]=[F(v) for v in coef]
        if fitKind=="fixed":assert ln[1]==wt[tuple(key)]
    assert set(by)==set(wt)
    l,h=normbox(lo,hi);assert all(x<=y for x,y in zip(l,h))
    if lo!=l or hi!=h: assert fitKind=="split"
    L=[l[0]**2,l[1]**2,*l[2:]];U=[h[0]**2,h[1]**2,*h[2:]]
    Ly=intervals(L[:2],U[:2])+[((-1,-1),-S)]
    Me=intervals(L[2:6],U[2:6])+[((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),CAP)]
    Hi=intervals(L[6:],U[6:])
    lv=P["extremal"](Ly,2); mv=P["extremal"](Me,4); hv=[(x,) for x in sorted({L[6],U[6]})]
    NN=[*L,*([O]*7)];UU=[*U,*([O]*7)]
    V=[F(0)]*7; const=F(-wrap*T); change=0; cchecks=0; enc=[]
    def normal(i,x):return F(x-NN[i],UU[i]-NN[i]) if UU[i]!=NN[i] else F(0)
    for key,(a,b,c) in sorted(by.items()):
        u,v,kind=key;i,j=sorted((u,v))
        d,categ=lower_rectangle(i,j,kind,l,h,lv)
        bound=min(t-a*normal(i,x)-b*normal(j,y) for x,y,t in d)
        if c>bound:change+=1;c=bound
        assert all(a*normal(i,x)+b*normal(j,y)+c<=t for x,y,t in d)
        enc.append([u,v,kind,[str(x) for x in (a,b,c)],wt[key],categ])
        cchecks+=len(d); w=wt[key];const+=w*c
        for k,z in ((i,a),(j,b)):
            if UU[k]!=NN[k]:
                p=w*z/(UU[k]-NN[k]);V[k]+=p;const-=p*NN[k]
    eqs=[];bs=[];multipliers=[]
    for ix,inv,verts in ((0,Ly,lv),(2,Me,mv),(6,Hi,hv)):
        base=len(eqs)
        for b,c in inv:eqs.append((0,)*ix+b+(0,)*(7-ix-len(b)));bs.append(c)
        multipliers.extend([(base+k,n) for k,n in cone(V[ix:ix+len(verts[0])],inv,verts)])
    assert all(w>=0 for i,w in multipliers)
    assert all(-V[j]==sum(w*eqs[i][j] for i,w in multipliers) for j in range(7))
    lb=const-sum(w*bs[i] for i,w in multipliers)
    bv=lcm(const.denominator,*(v.denominator for v in V),*(w.denominator for i,w in multipliers))
    out={"fitLo":l,"fitHi":h,"corners":cchecks,"correctedIntercepts":change,"margin":str(lb),
         "domainMultiplier":[[i,str(int(w*bv))] for i,w in multipliers],
         "linearNum":[str(int(x*bv)) for x in V],"constantNum":str(int(const*bv)),"divisor":str(bv),"boundNum":str(int(lb*bv)),"arcs":enc}
    assert int(lb*bv)==int(out["constantNum"])-sum(int(w)*bs[i] for i,w in out["domainMultiplier"])
    return out

def walk(t,L,U):
    assert t["lo"]==L and t["hi"]==U
    if "cut" in t:
        i,k=t["cut"]; assert L[i]<k<U[i]
        M=L[:];V=U[:];M[i]=V[i]=k
        return walk(t["left"],L,V)+walk(t["right"],M,U)
    q=t["fit"];lo,hi=normbox(L,U)
    if q["status"]=="empty":
        assert any(x>y for x,y in zip(lo,hi)) or hi[0]**2+hi[1]**2<S or lo[4]+lo[5]>CAP
        return [(t,None)]
    assert q["status"]=="closed" and (lo,hi)==(q["fitLo"],q["fitHi"])
    return [(t,q)]


def expected_earlier_boxes():
    import hashlib
    P=Path("lts-research-recovery")
    A=P/"20261225-deeper-v656-paper"
    B=P/"20261225-deeper-v753-paper"
    def read(p,h):
       d=p.read_bytes(); assert hashlib.sha256(d).hexdigest()==h
       return json.loads(d)
    old=read(A/"v722-first-band-certificate.json","178c5d83a5e11b0278d980f83b5e49cc5117b850f743224dd754e8e88c53aa81")
    two=read(A/"v730-fixed-acute-low-to-low-cycle-certificate.json","dfd1ed6528d61144c8a6fa5499d359c0c535fbe3aa3ce80f2cb800ead499015d")
    three=read(A/"v740-independent-three-box3-complete-endpoint-actual.json","024ed15ef86133de2688a54fe6b5b32e1ecd21f8bac7a95277fb4ba30ae34836")
    last=read(B/"v753-coupled-total-raw-radius-fixed-16-piece-certificate.json","3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338")
    allk={(r["box"],*r["mode"],p["k"]):(p["lo"],p["hi"]) for r in old["rows"] for p in r["parts"]}
    assert len(allk)==76
    sources={}
    def setk(k,stage):
       assert k in allk and k not in sources
       sources[k]=(*allk[k],stage)
    for r in old["rows"]:
       for p in r["parts"]:
          if p["closure"] is not None:setk((r["box"],*r["mode"],p["k"]),"V726")
    for r in two["rows"]:
       for p in r["parts"]:
          if p["closure"] is not None:
             k=(r["box"],*r["mode"],p["k"])
             assert allk[k]==(p["lo"],p["hi"])
             setk(k,"V733")
    for x in json.loads(three["output"].splitlines()[-1])["verifiedParts"]:setk((3,*x),"V740")
    for r in last["rows"]:
       if r["chosen"] is not None:setk((0,*r["key"]),"V755")
    assert len(sources)==62
    return sources
def check_new(src):
    from collections import Counter
    t=time.perf_counter(); old=expected_earlier_boxes()
    out=[]; classes=Counter()
    for q in src:
      k=(q["box"],*q["key"]); L,U,stage=old.pop(k)
      assert q["lo"]==L and q["hi"]==U and stage==q["source"] and CAP>=U[4]+U[5]
      d=q["fit"]; assert d["status"]=="closed"
      v=audit(tuple(q["key"]),L,U,d["affine"],d["positiveCirculation"],"split")
      assert v["fitLo"]==L and v["fitHi"]==U and F(v["margin"])>0
      assert F(d["weightedMargin"])==F(v["margin"])
      for a in v["arcs"]:classes[a[-1]]+=1
      out.append(dict(key=k,source=stage,result=v))
    assert not old and len(out)==62
    print(json.dumps(dict(meta=dict(cases=62,seconds=round(time.perf_counter()-t,6),cornerInequalities=sum(r["result"]["corners"] for r in out),
      nonnegativeMultipliers=sum(len(r["result"]["domainMultiplier"]) for r in out),
      minWeightedTicks=str(min(F(r["result"]["margin"]) for r in out)),
      fallbackArcs=dict(classes),cap=CAP,nonrestrictiveCap=True),rows=out),separators=(",",":")))
if __name__=="__main__":check_new(json.load(sys.stdin))
