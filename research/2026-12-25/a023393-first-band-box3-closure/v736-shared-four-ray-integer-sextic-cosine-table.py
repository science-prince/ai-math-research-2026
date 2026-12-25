# V736 fixed exact integer sextic cosine data for V733 common 20-vertex low arc.
from hashlib import sha256
from itertools import product
from math import isqrt
import json,sys,time

V733="8b6cca80b8630830e764aa495663ec7cb2ff31a37a81c174a0cbda38c2af48e4"
T=1_000_000
D=10**15
PIUP_NUM=3141592654
DEN=720*D**6
K=1_000_000
S=4_000_000

def sech(k):
    N=k*PIUP_NUM
    return DEN-360*N**2*D**4+30*N**4*D**2-N**6

def valid(n,d,k):
    if not (0<=n and 0<d and 0<=k<=T//2):return False
    if k==T//2:return n==0
    return n*DEN<=d*sech(k)

def best(n,d):
    assert 0<=n<d
    if n==0:return T//2
    l,r=0,T//2
    while l+1<r:
        m=(l+r)//2
        if valid(n,d,m):l=m
        else:r=m
    assert valid(n,d,l)
    return l

def square_low(n):
    z=isqrt(n*K*K)
    assert z>0 and z*z<=n*K*K<(z+1)**2
    return z

def polygon():
    P=[1200**2,1420**2];Q=[1550**2,1700**2]
    V={(p,q) for p,q in product(P,Q) if p+q>=S}
    V|={(p,S-p) for p in P if Q[0]<=S-p<=Q[1]}
    V|={(S-q,q) for q in Q if P[0]<=S-q<=P[1]}
    assert len(V)==5 and max(P)<min(Q)
    return sorted(V)

def row(p,q,x,y):
    u,v=square_low(p),square_low(q)
    Z=[((p+x*x-S)*K,2*x*u),(x*x+y*y-S,2*x*y),
       ((q+y*y-S)*K,2*y*v),(p+q-S,2*1200*1550)]
    G=[(n,d,best(n,d)) for n,d in Z]
    assert all(valid(n,d,k) for n,d,k in G)
    return {"p":p,"q":q,"x":x,"y":y,"aSquareRootLo":u,"bSquareRootLo":v,
       "gates":G,"signedMargin":sum(k for _,_,k in G)-T}

def main():
    t=time.perf_counter()
    raw=sys.stdin.buffer.read();assert sha256(raw).hexdigest()==V733
    v=json.loads(raw);assert v["exit_code"]==0
    re=json.loads(v["output"].splitlines()[1])
    assert re["commonContinuousRectangle"]=={"largerMedium":[3113,3195],"minimumTicks":2521,
         "smallerMedium":[2613,3013],"vertices":20}
    L=polygon();rows=[row(p,q,x,y) for (p,q),x,y in product(L,(2613,3013),(3113,3195))]
    assert len(rows)==20
    m=min(x["signedMargin"] for x in rows)
    print(json.dumps({"scope":"20 exact V733 integer sextic cosine gates; no new radii/domain or Lean assertion.",
       "V733ActualSHA":V733,"lowSquareVertices":L,"rows":rows,"positiveRows":sum(x["signedMargin"]>0 for x in rows),
       "minimumTicks":m,"elapsedSeconds":round(time.perf_counter()-t,6)},sort_keys=True))
if __name__=="__main__":
    main()
