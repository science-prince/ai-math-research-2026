"""Independent integer q-grid search, with optional floating hints only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, cbrt
Q,U=238448270253,1378935720697
T0,T1=6201,11131
S=10**15
def ceil(a,b): return -(-a//b)

@lru_cache(None)
def inv_scaled(k):
    if not k: return 1
    v=2*sum((-1)**j*comb(3*k,k-1-j)*2**(k-1-j)*comb(k+j-1,j) for j in range(k))
    assert v%k==0
    return v//k

def multiply(A,B):
    return [sum(A[j]*B[i-j] for j in range(i+1)) for i in range(len(A))]

def root_interval(q):
    n=q*S**3
    t=ceil(int(cbrt(q)*1000)+10,1000)*S
    assert t**3>=n
    while (w:=(2*t+n//(t*t))//3)<t: t=w
    assert t**3<=n<(t+1)**3
    return t,t+1

def check_sign(q,r,D,a,h,prev,b,E):
    lower,upper=root_interval(q)
    ex=3-r
    def compare(v,den,bound):
        # Compare this rational enclosure against a signed epsilon.
        w=den**ex
        n=D*q*(v**r*w+a*S**3)-(h+b*q)*S**r*w*q-prev*S**r*w
        return n*E-bound*S**r*w*q
    if compare(lower,upper if a>0 else lower,1)>0: return 1
    if compare(upper,lower if a>0 else upper,-1)<0: return -1
    return 0

def all_possible(k,r,D,E,a,h,prev,b):
    lo,hi=Q+1,U
    if r==2:
        lo=max(lo,ceil((10*D)**3,(10*b+1)**3))
        hi=min(hi,(10*D)**3//(10*b-1)**3)
    L,H=ceil(lo-1,24),(hi-1)//24
    if L>H: return None
    inc=r==1 and b<=0
    def comparison(v):
        s=check_sign(24*v+1,r,D,a,h,prev,b,E)
        return -s if inc else s
    # A Newton estimate supplies only a midpoint hint. All eliminations
    # use exact sign checks and the strictly monotone branch.
    q=float((D/b)**3 if r==2 else (lo+hi)//2)
    q=min(hi,max(lo,q))
    for _ in range(5):
        t=cbrt(q)
        y=D*(t**r+a*t**(r-3))-h-prev/q-b*q
        dy=(r*D/3)*t**(r-3)+(r-3)*D*a*t**(r-6)/3+prev/q**2-b
        q=min(hi,max(lo,q-y/dy))
    guess=max(L,min(H,int((q-1)/24)))
    for v in (guess,guess+1):
        if not L<=v<=H: continue
        s=comparison(v)
        if s==0: return 24*v+1
        if s>0: L=v+1
        else: H=v-1
    while L<=H:
        v=(L+H)//2
        s=comparison(v)
        if s==0: return 24*v+1
        if s>0: L=v+1
        else: H=v-1
    return None

def test(k,r,D,E,hmax,pmax,tail):
    td=T0**(6-r)
    assert D*(F(3,td)+F(tail,Q*Q))<F(1,E)
    margin=D*(F(hmax,Q)+F(1,td)+F(pmax,Q*Q))+F(1,E*Q)
    assert margin<(F(1,10) if r==2 else 4)
    if r==1:
        assert F(9,100)<F(D,3*T1*T1)<F(D,3*T0*T0)<F(3,10)
        assert D<T0*T0
    ds=[j for j in range(1,k+1,2) if r==2 or j%3]
    low,high=(ceil(10*D-T1,10*T1),(10*D+T0)//(10*T0)) if r==2 else (-4,4)
    patterns=trials=hits=0
    for es in product((-1,0,1),repeat=len(ds)):
        p=[1]+[0]*k
        for d,e in zip(ds,es):
            j=[1]+[0]*k
            if e==1: j[d]=-1
            if e==-1:
                for w in range(d,k+1,d): j[w]=1
            p=multiply(p,j)
        a=-es[0]
        for s in (1,-1):
            patterns+=1
            H=[]
            for i in range(k+1):
                n=D*sum(s**(j+1)*inv_scaled(j)*4**(i-j)*p[i-j] for j in range(i+1))
                assert n%4**i==0
                H.append(n//4**i)
            res=(-sum(H))%8
            for b in range(low+(res-low)%8,high+1,8):
                trials+=1
                possible=all_possible(k,r,D,E,a,H[-1],H[-2],b)
                if possible is not None:
                    hits+=1
                    print("POSSIBLE",k,es,s,b,possible)
    assert not hits
    print("k",k,"patterns",patterns,"trials",trials,"q_grid_hits",hits)

assert T0**3<Q and T1**3>U
test(10,2,2**18,10**8,508,247,126)
test(12,2,2**22,10**7,2334,1073,509)
test(15,1,2**25,10**9,26963,11742,5188)
