# V761 affine per-arc lower envelopes within the fixed V760 leaf circulations.
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json, math, os, runpy, sys, time
from pathlib import Path
for e in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[e]="1"
import numpy as np
from scipy.optimize import linprog
D=Path("lts-research-recovery/20261226-deeper-v760-first-band-closure")
AX=runpy.run_path(str(D/"first-band-exact-replay.py"))
T=AX["T"]; S=AX["S"]; O=AX["O"]; K=AX["K"]; q=AX["q"]; tick=AX["tick"]; a=AX["a"]

_old=a["tick"]
@lru_cache(None)
def lower6(n):
    z=(F(n)*a["PI"]/T)**2
    return 1-z/2+z*z/24-z*z*z/720
@lru_cache(None)
def tg(q):
    lo,hi=0,_old(q)+1
    while hi-lo>1:
        m=(hi+lo)//2
        if lower6(m)>=q:lo=m
        else:hi=m
    return lo
a["tick"]=tg

def fits(leaf,ky):
    L,U=leaf["lo"],leaf["hi"]
    LV=a["extremal"](a["intervals"]([(L[i]**2,U[i]**2) for i in range(2)])+[((-1,-1),-S)],2)
    HV=a["extremal"](a["intervals"](list(zip(L[2:6],U[2:6])))+
        [((1,-1,0,0),0),((0,1,-1,0),0),((0,0,1,-1),0),((0,0,1,1),6376)],4)
    pts=[(*p,*h,H,*([O]*7)) for p,H,h in product(LV,sorted({L[6],U[6]}),HV)]
    LO=[L[0]**2,L[1]**2,*L[2:],*([O]*7)];HI=[U[0]**2,U[1]**2,*U[2:],*([O]*7)]
    L=L+[O]*7; U=U+[O]*7
    mul={}; wraps=0
    chart=AX["charts"](*ky[:2])
    for w,c in leaf["weights"]:
        for u,v,tag in c:
            i,j=sorted((u,v));k=(i,j,tag)
            mul[k]=mul.get(k,0)+w
            wraps+=w*chart[u,v]
    def norm(x,i):
        l,u=LO[i],HI[i]
        return F(x-l,u-l) if u!=l else F(0)
    def cases(i,j,tag):
        vert=LV if (i,j)==(0,1) else list(product(sorted({LO[i],HI[i]}),sorted({LO[j],HI[j]})))
        if (i,j)==(0,1):
            d=a["root_down"](min(x*y for x,y in LV)); assert F((HI[0]+HI[1]-S)*T,2*d)<=1
            calc=lambda x,y:tick(F((x+y-S)*T,2*d))
        elif i<2 and j==6:calc=lambda x,y:0
        elif i<2 and 2<=j<=5 and tag=="chord":
            delta=max(0,L[j]-U[i]); lower=tick(1-F(S-delta*delta,2*U[i]*U[j]))
            calc=lambda x,y:(F(lower,2000-delta)*(2000-y+F(a["root_down"](x),T))).__floor__()
        elif i<2 and 2<=j<=5 and U[j]-L[i]<=2000 and L[i]**2+L[j]**2>=S and U[i]**2<=L[j]**2-S:
            l,r=L[j],U[j];R=F(l+r,2)
            if l<r:
                zz=F(r-l,r+l);D=2*zz
                ww=(R-l)/(R+l);C=2*ww/(1-ww*ww)
                assert 0<D and 0<=ww<1
            def calc(x,y):
                root=a["root_down"](x)
                def g(z):return tick(F((x+z*z-S)*T,2*z*root))
                v,w=g(l),g(r);assert v>=w
                if v==w or l==r:return v
                B=C+F(y,R)-1;assert B>=0
                return (v-(v-w)*B/D).__floor__()
        elif i>=2 and (j<=6 or i==6 or i>=7 or L[i]>=3013):
            assert max(U[j]-L[i],U[i]-L[j])<=2000 and L[i]**2+L[j]**2>=S
            calc=lambda x,y:tick(q(x,y))
        else:
            c=max(q(L[i],U[j]),q(U[i],U[j]))
            v=tick(c);calc=lambda x,y:v
        return [(norm(x,i),norm(y,j),calc(x,y)) for x,y in vert]

    C=AX["charts"](*ky[:2]); arcs=[]; data=[]
    for i,j in sorted(x for x in C if x[0]<x[1]):
        labels=["ordinary"]
        for tag in labels:
          v=cases(i,j,tag)
          for u,w in ((i,j),(j,i)):
            arcs.append((u,w,tag));data.append(v)
    z=len(arcs);n=4*z+1
    AA=np.zeros((15,n)); B0=np.zeros(15);B0[14]=1
    matrix=[];rhs=[]
    for t,((u,v,tag),G) in enumerate(zip(arcs,data)):
        i,j=sorted((u,v));AA[u,4*t]+=1;AA[v,4*t]-=1;AA[14,4*t]=1
        for x,y,s in G:
            r=np.zeros(n);r[4*t:4*t+4]=(-s/T,float(x),float(y),1.)
            matrix.append(r);rhs.append(0)
    for pt in pts:
        r=np.zeros(n);r[-1]=1
        for t,(u,v,tag) in enumerate(arcs):
            i,j=sorted((u,v));r[4*t:4*t+4]=(C[u,v],-float(norm(pt[i],i)),-float(norm(pt[j],j)),-1.)
        matrix.append(r);rhs.append(0)
    sol=linprog([0.]*(n-1)+[-1.],A_ub=np.array(matrix),b_ub=rhs,A_eq=AA,b_eq=B0,
                bounds=[(0,None) if i<n-1 and i%4==0 else (None,None) for i in range(n)],
                method="highs",options={"time_limit":2.5})
    if not sol.success:return {"status":"solver-failed"}
    val=sol.x[-1]*T
    if val<=0:return {"status":"negative","floatingOpt":round(val,5),"pointCount":len(pts)}
    W=sol.x[:-1].reshape((z,4));remain=W[:,0].copy()
    loops=[]
    def search():
        for a0 in sorted({x[0] for i,x in enumerate(arcs) if remain[i]>1e-10}):
            found={};path=[];u=a0
            while u not in found:
                found[u]=len(path)
                d=max((i for i,x in enumerate(arcs) if x[0]==u and remain[i]>1e-10),default=-1,key=lambda i:remain[i])
                if d<0:break
                path.append(d);u=arcs[d][1]
            else:return tuple(path[found[u]:])
        return None
    for u in range(z):
        l=search()
        if l is None:break
        v=min(remain[i] for i in l);loops.append((l,v))
        for i in l:remain[i]-=v
    for prec in (100,1000,10000,1000000):
        f=[(l,round(prec*w)) for l,w in loops if round(prec*w)>0]
        info={}
        for u in sorted(set(i for l,w in f for i in l)):
            weight,x,y,_=W[u]
            assert weight>0
            x0=F(round(T*x/weight*16),16);y0=F(round(T*y/weight*16),16)
            c=min(s-x0*g-y0*h for g,h,s in data[u])
            assert all(x0*g+y0*h+c<=s for g,h,s in data[u])
            info[u]=(x0,y0,c)
        minx=None
        for H in pts:
            at={}
            for k,(x,y,c) in info.items():
                u,v,t=arcs[k]; i,j=sorted((u,v));at[k]=x*norm(H[i],i)+y*norm(H[j],j)+c-C[u,v]*T
            score=sum(w*sum(at[i] for i in ind) for ind,w in f)
            minx=score if minx is None else min(minx,score)
        if minx and minx>0:
            assert all(all(arcs[x][1]==arcs[y][0] for x,y in zip(l,l[1:]+l[:1])) for l,w in f)
            return {"status":"closed","floatingOpt":round(val,5),"pointCount":len(pts),"weightedMargin":str(minx),
                    "positiveCirculation":[[w,[arcs[i] for i in l]] for l,w in f],
                    "affine":[[arcs[i],[str(v) for v in x]] for i,x in info.items()]}
    return {"status":"rounding-failed","floatingOpt":round(val,5),"pointCount":len(pts)}


START=time.perf_counter(); CALLS=0; CACHE={}
TODO={(tuple(k),p) for k,p in json.loads("[[[14,0,0],\"RL\"],[[14,0,1],\"LR\"],[[14,0,2],\"LR\"],[[14,4,0],\"LRL\"],[[14,4,1],\"L\"],[[14,4,1],\"RR\"],[[14,4,2],\"LR\"],[[17,0,0],\"RLL\"],[[17,0,0],\"RLR\"],[[17,0,1],\"RL\"],[[17,0,2],\"LR\"],[[17,4,0],\"LRLL\"],[[17,4,0],\"LRLR\"],[[17,4,1],\"L\"],[[17,4,2],\"LR\"]]")}
def solve0(ky,L,U,model):
    global CALLS
    l,h=AX["normbox"](L,U)
    if any(a>b for a,b in zip(l,h)) or h[0]**2+h[1]**2<S or l[4]+l[5]>6376:
        return {"status":"empty"}
    k=(ky,tuple(l),tuple(h))
    if k not in CACHE:
        if time.perf_counter()-START>75 or CALLS>=490:return {"status":"budget"}
        CALLS+=1
        q={"weights":model["weights"],"lo":l,"hi":h}
        z=fits(q,ky);z["fitLo"]=l;z["fitHi"]=h;CACHE[k]=z
    return CACHE[k]
def score(z):
    if z["status"]=="empty":return 1e6
    if z["status"]=="closed":return 1000+z["floatingOpt"]
    if z["status"]=="negative":return z["floatingOpt"]
    return -1e8
def refine(ky,L,U,model,depth=0):
    d=solve0(ky,L,U,model)
    if d["status"] in ("closed","empty","budget") or depth>=4:
        return dict(lo=L,hi=U,fit=d)
    l,h=AX["normbox"](L,U)
    best=None
    for i in (4,5,0,1,2,3,6):
        a,b=l[i],h[i]
        if b-a<2:continue
        c=(a+b)//2
        assert L[i]<c<U[i]
        U1=U[:];L2=L[:];U1[i]=L2[i]=c
        p,q=solve0(ky,L,U1,model),solve0(ky,L2,U,model)
        s=min(score(p),score(q))+.06*min(1000,max(score(p),score(q)))
        if p["status"] in ("closed","empty") and q["status"] in ("closed","empty"):
            return dict(lo=L,hi=U,cut=[i,c],left=dict(lo=L,hi=U1,fit=p),right=dict(lo=L2,hi=U,fit=q))
        if best is None or s>best[0]:best=s,i,c,U1,L2
    if best is None:return dict(lo=L,hi=U,fit=d)
    _,i,c,U1,L2=best
    return dict(lo=L,hi=U,cut=[i,c],left=refine(ky,L,U1,model,depth+1),right=refine(ky,L2,U,model,depth+1))

def leaves(t,p=""):
    if "cut" not in t:return [(p,t["fit"])]
    return leaves(t["left"],p+"L")+leaves(t["right"],p+"R")


def go():
    orig=json.loads("[{\"key\":[14,0,1],\"path\":\"LL\",\"leaf\":0,\"lo\":[1053,1600,2613,3013,3013,3113,3740],\"hi\":[1089,1700,3013,3107,3188,3195,3785]},{\"key\":[17,4,0],\"path\":\"LL\",\"leaf\":0,\"lo\":[1053,1600,3013,3013,3013,3113,3740],\"hi\":[1160,1700,3034,3107,3110,3195,3785]},{\"key\":[14,4,0],\"path\":\"LRL\",\"leaf\":2,\"lo\":[1133,1600,3013,3013,3100,3113,3740],\"hi\":[1160,1650,3034,3107,3188,3195,3785]},{\"key\":[14,4,2],\"path\":\"LR\",\"leaf\":1,\"lo\":[1089,1600,2613,2871,3100,3113,3740],\"hi\":[1126,1700,3013,3013,3188,3195,3785]},{\"key\":[17,0,1],\"path\":\"RL\",\"leaf\":0,\"lo\":[1053,1600,2613,3013,3100,3113,3740],\"hi\":[1160,1700,3013,3107,3144,3195,3785]},{\"key\":[17,0,1],\"path\":\"RL\",\"leaf\":1,\"lo\":[1053,1600,2613,3013,3144,3144,3740],\"hi\":[1160,1700,3013,3107,3188,3195,3785]},{\"key\":[17,4,0],\"path\":\"LRLL\",\"leaf\":1,\"lo\":[1106,1600,3013,3013,3110,3113,3740],\"hi\":[1160,1650,3023,3107,3149,3195,3785]}]")
    for w in orig:
        ky=tuple(w["key"]);path=w["path"];L=w["lo"];U=w["hi"];model={"weights":[]}
        tree=refine(ky,L,U,model); f=leaves(tree);counts={}
        for _,x in f:counts[x["status"]]=counts.get(x["status"],0)+1
        print(json.dumps(dict(key=ky,path=path,originalLeaf=w["leaf"],tree=tree,counts=counts,calls=CALLS,
             elapsed=round(time.perf_counter()-START,6)),separators=(",",":")),flush=True)
if __name__=="__main__":go()
