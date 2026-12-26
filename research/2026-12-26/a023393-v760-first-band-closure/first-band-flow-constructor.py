# V757: complete design-graph flow over exact product vertices. No output files.
from fractions import Fraction as F
import itertools as I, json, hashlib, os, sys, time, math, runpy
os.environ["OMP_NUM_THREADS"]="1"
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
ROOT=Path("lts-research-recovery")
RDIR=ROOT/"20261225-deeper-v753-paper"
OLD=RDIR/"v753-coupled-total-raw-radius-fixed-16-piece-certificate.json"
CORE=RDIR/"v753-coupled-total-raw-radius-fixed-16-piece-probe.py"
CHART=ROOT/"20261225-deeper-v602-split/A023393HighestBandV638.lean"
expected=("3c0509b3678859df9792ddfe838731fae7c67707cf8cc8b983e85055c3bed338","e58fc2a987f755ce3f414b782cb6404f18ca70b48e581a3a22904683af031c3e","698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45")
assert tuple(hashlib.sha256(x.read_bytes()).hexdigest() for x in (OLD,CORE,CHART))==expected
m=runpy.run_path(str(CORE)); q=m["q"]; ang=m["angle"]; ord_=m["ordered"]; rb=m["raw_diagonal"]
T=10**6
assert m["pi_check"]()
A=m["shapes"](CHART.read_bytes())
TODO={tuple(v["key"]):v for v in json.loads(OLD.read_bytes())["rows"] if v["chosen"] is None}
assert len(TODO)==14
def evaluate(key,L,U):
    sh,g,k=key; md,sl=A[sh]
    if any(a>b for a,b in zip(L,U)) or U[0]**2+U[1]**2<4*10**6 or L[4]+L[5]>6376:
        return "empty",None,None
    LV=m["acute_vertices"](L,U)
    HV,removed=m["block_vertices"](L,U)
    qs=m["scale_low"](LV,U)
    P=list(I.product(LV,sorted({L[6],U[6]}),HV)); assert len(P)<=270
    assert 27*min(L[2:6])**2>=128*10**6
    B=L+[5013]*7; C=U+[5013]*7
    arcs=[]; W=[]
    for i,j in I.combinations(range(14),2):
        if i<2 and j>=7: continue
        e=(i,j); tag=m["classify"](*e,B,C)
        # The two raw-varying high pairs have valid positive contact formula on this cell.
        v=[m["exact_recipe_edge"](e,p,h,H,B,C,{e:tag},qs) for p,H,h in P]
        recipes=[("ordinary",v)]
        c=m["chord_parameters"](e,B,C,tag)
        if c:
            x=[m["chord_at"](*e,c,p,h) for p,H,h in P]
            # Also consider a constant nonnegative lower bound if the chord is negative.
            recipes.append(("chord",x))
        for kind,vals in recipes:
            for a,b in ((i,j),(j,i)):
                wrap=not ord_(a,b,md,sl,g)
                arcs.append((a,b,kind)); W.append([v-int(wrap)*T for v in vals])
    n=len(arcs)
    assert 154<=n<=190
    H=np.zeros((15,n+1)); H[14,:n]=1
    for k,(a,b,_) in enumerate(arcs): H[a,k]+=1; H[b,k]-=1
    B=np.asarray(W,dtype=np.int64).T
    eq=np.array([0.]*14+[1.])
    res=linprog([0.]*n+[-1.],A_eq=H,b_eq=eq,A_ub=np.column_stack((-B/T,np.ones(len(P)))),b_ub=np.zeros(len(P)),bounds=[(0,None)]*n+[(None,None)],method="highs",options={"time_limit":1.25})
    if not res.success: return "failure",None,None
    value=res.x[-1]*T
    dual=[]
    for i,v in enumerate(res.ineqlin.marginals):
        if v<-1e-5: dual.append((round(float(-v),7),P[i]))
    if value<0.02: return "unresolved",[round(value,6),dual,len(P)],None
    f=res.x[:n].copy()
    loops=[]
    def cyc():
        for a in sorted({x[0] for i,x in enumerate(arcs) if f[i]>1e-10}):
            found={}; route=[]; u=a
            while u not in found:
                found[u]=len(route)
                k=max((i for i,x in enumerate(arcs) if x[0]==u and f[i]>1e-10),default=-1,key=lambda i:f[i])
                if k<0:break
                route.append(k);u=arcs[k][1]
            else:return tuple(route[found[u]:])
        return None
    for it in range(n):
        K=cyc()
        if K is None: break
        r=min(f[i] for i in K)
        for i in K: f[i]-=r
        loops.append((K,r))
    for precision in (100,1000,10000,10000000):
        z=[(K,round(precision*r)) for K,r in loops if round(precision*r)>0]
        stats=[sum(w*sum(W[i][j] for i in K) for K,w in z) for j in range(len(P))]
        if not min(stats)>0:continue
        assert all(all(arcs[a][1]==arcs[b][0] for a,b in zip(K,K[1:]+K[:1])) for K,w in z)
        return "closed",[round(value,6),dual,len(P)], dict(weights=[(w,[arcs[i] for i in K]) for K,w in z],minimum=min(stats),normalized=str(F(min(stats),sum(w*len(K) for K,w in z))),vertices=len(P),arcs=n,lo=L,hi=U)
    return "rounding", [round(value,6),dual,len(P)],None

def baseline():
    t=time.perf_counter(); out=[]
    for K,v in TODO.items():
        status,progress,certificate=evaluate(K,v["lo"],v["hi"])
        out.append(dict(key=K,status=status,detail=progress,certificate=certificate))
    print(json.dumps(dict(results=out,seconds=round(time.perf_counter()-t,5)),separators=(",",":")))


START=time.perf_counter()
CACHE={}
COUNT=0
def evaluate1(K,L,U):
    global COUNT
    L=[max(L[:i+1]) for i in range(7)]
    U=[min(U[i:]) for i in range(7)]
    if all(a<=b for a,b in zip(L,U)):
        U[4]=min(U[4],3188)
        U[5]=min(U[5],6376-L[4])
        U=[min(U[i:]) for i in range(7)]
    ax=(K,tuple(L),tuple(U))
    if ax not in CACHE:
        if COUNT>=1200 or time.perf_counter()-START>74:return ("budget",None,None)
        COUNT+=1;CACHE[ax]=evaluate(K,L,U)
    s,r,c=CACHE[ax]
    return s,r,c

def solve(K,L,U,depth=0):
    s,r,c=evaluate1(K,L,U)
    if s in ("empty","closed"):return {"status":s,"lo":L,"hi":U,"c":c}
    if s!="unresolved" or depth==8: return {"status":s,"lo":L,"hi":U,"r":r}
    def value(x):
        a,b,c=x
        if a=="empty":return 1e7
        if a=="closed":return b[0]+5000
        if a=="unresolved":return b[0]
        return -1e8
    S={}
    # Derive candidates from dual endpoint variation; each split remains a closed exact cover.
    for i,(l,u) in enumerate(zip(L,U)):
        if u-l<2:continue
        q=[]
        for w,(p,h,mids) in r[1]:
            x=math.isqrt(p[i]) if i<2 else (mids[i-2] if i<6 else h)
            q.append((w,x))
        qs=sorted({x for w,x in q if w>0.035})
        mid=[(a+b)//2 for a,b in zip(qs,qs[1:]) if a<b]
        # Keep a small bounded candidate set; for every dimension the central half cut is available.
        split={(l+u)//2}
        if mid:split.add(max(mid,key=lambda x:min(x-l,u-x)))
        if i==4 and l<3150<u:split.add(3150)
        if i==5 and l<3188<u:split.add(3188)
        if i in (0,1) and l<(1160 if i==0 else 1650)<u:split.add(1160 if i==0 else 1650)
        for x in split:
            if l+1<=x<=u-1:
                UL=U[:]; LR=L[:]; UL[i]=LR[i]=x
                a,b=evaluate1(K,L,UL),evaluate1(K,LR,U)
                score=min(value(a),value(b)) + .04*max(-5000,min(6000,max(value(a),value(b))))
                if a[0] in ("closed","empty") and b[0] in ("closed","empty"):
                    return {"status":"split","i":i,"x":x,"lo":L,"hi":U,"left":solve(K,L,UL,depth+1),"right":solve(K,LR,U,depth+1)}
                S[i,x]=(score,UL,LR)
    if not S:return {"status":s,"lo":L,"hi":U,"r":r}
    i,x=max(S, key=lambda a:S[a][0]); _,UL,LR=S[i,x]
    return {"status":"split","i":i,"x":x,"lo":L,"hi":U,"left":solve(K,L,UL,depth+1),"right":solve(K,LR,U,depth+1)}

def leaves(x):
    if x["status"]!="split":return [x]
    return leaves(x["left"])+leaves(x["right"])

if __name__=="__main__":
    keys=[K for K in TODO if K[0]==14]+[K for K in TODO if K[0]==17]
    for K in keys:
        v=TODO[K]
        t=solve(K,v["lo"],v["hi"])
        c={}
        for x in leaves(t):c[x["status"]]=c.get(x["status"],0)+1
        print(json.dumps(dict(key=K,tree=t,counts=c,calls=COUNT,seconds=round(time.perf_counter()-START,5)),separators=(",",":")),flush=True)
