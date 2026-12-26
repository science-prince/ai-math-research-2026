# Independent exact certificate check. No solver, no producer calls, no sampling.
from fractions import Fraction as F
from functools import lru_cache as cache
from itertools import product, combinations
from pathlib import Path
import hashlib, json, math, re, runpy, sys, time
T=10**6; S=4*10**6; O=5013; K=3013; CAP=6376
R=Path("lts-research-recovery")
OLD=R/"20261225-deeper-v753-paper/v753-coupled-total-raw-radius-fixed-16-piece-certificate.json"
AX=R/"20261225-deeper-v753-paper/v755-independent-shape12-coupled-replay.py"
CHART=R/"20261225-deeper-v602-split/A023393HighestBandV638.lean"
def digest(x):return hashlib.sha256(x).hexdigest()
assert [digest(x.read_bytes()) for x in (OLD,AX,CHART)]==["3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338","efc03a824439e5e75314e4b2e82b514ee20de36ca5f832587850d919d998188e","698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"]
a=runpy.run_path(str(AX)); a["pi_certificate"]()
baseline_tick=a["tick"]
count={"all":0,"changed":0,"loss":0,"maxLoss":0}; gates=[]
@cache(None)
def taylor10(n):
    x=(F(n)*a["PI"]/T)**2
    val=F(0)
    for i in range(3,-1,-1):val=F((-1)**i,math.factorial(2*i))+x*val
    return val
@cache(None)
def tick10(q):
    n=old=baseline_tick(q)
    low,high=0,n+1
    while high-low>1:
        j=(high+low)//2
        if taylor10(j)>=q:low=j
        else:high=j
    n=low
    gates.append((q.numerator,q.denominator,n));gap=old-n;count["all"]+=1;count["changed"]+=int(gap>0);count["loss"]+=gap;count["maxLoss"]=max(count["maxLoss"],gap)
    return n
a["tick"]=tick10
a["diag"].__globals__["tick"]=tick10

atlas=[]
for x,y in re.findall(r"\(\[([0-9,]+)\],\[([0-9,]+)\]\)", CHART.read_text().split("def shapeAtlas",1)[1].split("def labels",1)[0]):
   u,v=tuple(map(int,x.split(","))),tuple(map(int,y.split(",")))
   assert u[0]==6 and v[0]==0 and set(u[1:])=={2,3,4,5}
   atlas.append((u[1:],v[1:]))
assert len(atlas)==18
old={tuple(row["key"]):row for row in json.loads(OLD.read_bytes())["rows"] if row["chosen"] is None}
def charts(sh,g):
    m,slots=atlas[sh]
    inner=[6,1,*m[:2],0,*m[2:]] if g==0 else [6,*m[:2],0,*m[2:],1]
    outer=[6]
    for j in range(7):
        outer.append(j+7);outer.extend(x for x,s in zip(m,slots) if s==j)
    D={}
    for l in (inner,outer):
        for i,j in combinations(l,2):
            assert not D.get((i,j),0) and D.get((j,i),1)
            D[i,j]=0;D[j,i]=1
    assert len(D)==154
    return D
def normbox(L,U):
    lo=[max(L[:i+1]) for i in range(7)]
    hi=[min(U[i:]) for i in range(7)]
    if all(a<=b for a,b in zip(lo,hi)):
        hi[4]=min(hi[4],CAP//2);hi[5]=min(hi[5],CAP-lo[4])
        hi=[min(hi[i:]) for i in range(7)]
    return lo,hi
@cache(None)
def q(x,y):return F(x*x+y*y-S,2*x*y)
def tick(x):
    if x>=1:return 0
    if x<=0:return T//2
    return a["tick"](x)
def verify_continuous_edge(i,j,kind,L,U,points,pfloor):
    lo=L+[O]*7; hi=U+[O]*7
    stable=max(hi[j]-lo[i],hi[i]-lo[j])<=2000 and lo[i]**2+lo[j]**2>=S
    sq=stable and i<2 and 2<=j<=5 and hi[i]**2<=3*(lo[j]**2-S)
    assert 27*min(lo[2:6])**2>=128*T
    Q=max(q(lo[i],hi[j]),q(hi[i],hi[j]))
    if kind=="chord":
        assert i<2 and 2<=j<=5 and not sq
        d=max(0,lo[j]-hi[i]); assert d<2000
        cap=1-F(S-d*d,2*hi[i]*hi[j]); assert 0<=cap<1
        b=tick(cap); assert b>0
        def chord(p,h,H):
            root=a["root_down"](p[i]); return (F(b,2000-d)*(2000-h[j-2]+F(root,T))).__floor__()
        return [chord(p,h,H) for p,H,h in points]
    assert kind=="ordinary"
    if (i,j)==(0,1):
        max_n=U[0]**2+U[1]**2-S
        assert F(max_n*T,2*pfloor)<=1
        return [tick(F((p[0]+p[1]-S)*T,2*pfloor)) for p,H,h in points]
    if i<2 and j==6:
        assert lo[6]-hi[1]>=2000
        return [0]*len(points)
    if sq:
        return [tick(F((p[i]+h[j-2]**2-S)*T,2*h[j-2]*a["root_down"](p[i]))) for p,H,h in points]
    if 2<=i<j<=5:
        assert stable
        return [a["diag"](h[i-2],min(U[i],U[j])) if h[i-2]==h[j-2] else tick(q(h[i-2],h[j-2])) for p,H,h in points]
    if 2<=i<=5 and j==6:
        assert stable
        return [tick(q(h[i-2],H)) for p,H,h in points]
    if 2<=i<=5 and j>=7 and lo[i]>=K:
        assert stable
        return [tick(q(h[i-2],O)) for p,H,h in points]
    if i==6:
        assert stable and j>=7
        return [tick(q(H,O)) for p,H,h in points]
    return [tick(Q)]*len(points)

def leaf(Key,cert,L,U):
    lo,hi=normbox(L,U)
    assert lo==cert["lo"] and hi==cert["hi"]
    assert all(x<=y for x,y in zip(lo,hi)) and lo[4]+lo[5]<=CAP
    LV=a["extremal"](a["intervals"]([(lo[i]**2,hi[i]**2) for i in range(2)])+[((-1,-1),-S)],2)
    HV=a["extremal"](a["intervals"](list(zip(lo[2:6],hi[2:6])))+
        [((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),CAP)],4)
    ps=list(product(LV,sorted({lo[6],hi[6]}),HV))
    assert len(ps)==cert["vertices"]
    pmin=min(x*y for x,y in LV)
    R=a["root_down"](pmin)
    ar=charts(*Key[:2]); edge={}
    num=[0]*len(ps); den=0; nm=0; wraps=[]
    for weight,flow in cert["weights"]:
        assert isinstance(weight,int) and weight>0 and len(flow)>=2
        assert len(set(u for u,v,_ in flow))==len(flow)
        assert all(x[1]==y[0] for x,y in zip(flow,flow[1:]+flow[:1]))
        nwrap=sum(ar[u,v] for u,v,kind in flow); wraps.append(nwrap)
        assert 1<=nwrap or (all(ar[u,v]==0 for u,v,kind in flow))
        for u,v,kind in flow:
            i,j=sorted((u,v)); k=(i,j,kind)
            if k not in edge:edge[k]=verify_continuous_edge(i,j,kind,lo,hi,ps,R)
            num=[x+weight*y for x,y in zip(num,edge[k])]
            nm+=len(ps)
        num=[x-weight*nwrap*T for x in num]
        den+=weight*len(flow)
    assert 0<min(num)<=cert["minimum"]
    return {"vertices":len(ps),"angleChecks":nm,"weightedMargin":min(num),"perArcMargin":str(F(min(num),den)),"wrapCounts":wraps}

def tree(Key,x,L,U):
    assert x["lo"]==L and x["hi"]==U
    s=x["status"]
    if s=="split":
        i,u=x["i"],x["x"]; assert L[i]<u<U[i]
        L2=L[:];U1=U[:];L2[i]=U1[i]=u
        a=tree(Key,x["left"],L,U1);b=tree(Key,x["right"],L2,U)
        return a+b
    if s=="empty":
        l,h=normbox(L,U)
        assert any(a>b for a,b in zip(l,h)) or h[0]**2+h[1]**2<S or l[4]+l[5]>CAP
        return [{"empty":True}]
    if s=="closed":return [leaf(Key,x["c"],L,U)]
    return [{"unresolved":True}]

def go(rows):
    ret={}
    for r in rows:
        k=tuple(r["key"]);bounds=old[k];L,U=bounds["lo"],bounds["hi"]
        if "tree" in r:
            R=tree(k,r["tree"],L,U)
        else:
            assert r["status"]=="closed"
            R=[leaf(k,r["certificate"],L,U)]
        ret[",".join(map(str,k))]=dict(closed=sum("vertices" in x or "empty" in x for x in R),
                unclosed=sum("unresolved" in x for x in R),
                vertices=sum(x.get("vertices",0) for x in R),angles=sum(x.get("angleChecks",0) for x in R),
                positive=[x for x in R if "vertices" in x])
    return ret
if __name__=="__main__":
    start=time.perf_counter();r=json.load(sys.stdin)
    f=go(r)
    print(json.dumps(dict(results=f,gates=sorted(gates),degree6Comparisons=count,timeSeconds=round(time.perf_counter()-start,6)),sort_keys=True,separators=(",",":")))
