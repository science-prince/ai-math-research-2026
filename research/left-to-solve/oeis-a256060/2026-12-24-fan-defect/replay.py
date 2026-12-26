#!/usr/bin/env python3
"""Exact replay for the primitive-fan defect certificate; Python stdlib only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt, gcd, lcm
from hashlib import sha256
from pathlib import Path

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def nsq(a):
    return a[0]**2+a[1]**2

def psum(a,b):
    return (a[0]+b[0],a[1]+b[1])

def direct(n):
    r=isqrt(n)
    return [(1,0)]+sorted(((a,b) for a in range(-r,r+1) for b in range(1,r+1)
        if gcd(a,b)==1 and a*a+b*b<=n),key=lambda v:F(-v[0],v[1]))+[(-1,0)]

def mediant(n):
    def walk(u,v):
        w=psum(u,v)
        if nsq(w)>n:
            return [u]
        return walk(u,w)+walk(w,v)
    a=walk((1,0),(0,1))+[(0,1)]
    return a+[(-x,y) for x,y in a[-2::-1]]

def maximal(n,U):
    M=[isqrt(n//nsq(u)) for u in U[:-1]]+[0]
    parity=tuple(sum(m*u[d] for m,u in zip(M,U))%2 for d in range(2))
    assert parity[0]==parity[1]
    if parity[0]:
        M[U.index((1,1))]-=1
    assert all(m>0 for m in M[:-1])
    return M

def bounded_fan(n,U,M):
    q=[v[1] for v in U]
    D=[]; L=[]
    assert len(q)>=4
    for i in range(1,len(q)-1):
        a,b,c=U[i-1:i+2]
        assert det(a,b)==det(b,c)==1
        assert nsq(a)<=n and nsq(b)<=n and nsq(c)<=n
        assert nsq(psum(a,b))>n and nsq(psum(b,c))>n
        k=det(a,c)
        assert psum(a,c)==(k*b[0],k*b[1]) and k>0
        assert k*k*nsq(b)**2+4 <= 4*n*nsq(b)
        D.append(k)
        L.append(F(M[i]**2,k))
    return q,D,L

def check_fan_charge_and_dual(n,U,M,q,D,L):
    m=len(U)-1
    assert sum(D)+2*isqrt(n-1)==3*m-6
    assert all(U[i][1]!=0 for i in range(1,m))
    assert sum(M[1:m])**2 <= sum(D)*sum(L)
    alpha=F(13,25)
    unit=(1-2*alpha)**2/2
    extra=F(1,2)-alpha*alpha
    total=0
    for i,k in enumerate(D,1):
        u=M[i]
        low=2*alpha*u-alpha*alpha*k+(unit+(extra if k==1 else 0) if u==1 else 0)
        assert low<=F(u*u,k)
        total+=low
    return total

def check_shell(n,U,D):
    m=len(U)-1
    st=Counter()
    outer=0
    ear=0
    H2=F(n,16)+F(2,3)+F(16,9*n)  # (R/4+4/(3R))^2
    for i,k in enumerate(D,1):
        if 16*nsq(U[i])<=9*n:
            continue
        outer+=1
        assert k in (1,2)
        if k==1:
            ear+=1
            continue
        w=tuple(u-v for u,v in zip(U[i],U[i-1]))
        assert det(U[i],w)==1 and nsq(w)<=H2
        st[w]+=1
    for w,N in st.items():
        signed=tuple(-x for x in w)
        assert N+st[signed]<=2*isqrt(int(H2//nsq(w)))
    lattice=sum(a*a+b*b<=H2 for a in range(-isqrt(int(H2)),isqrt(int(H2))+1)
                    for b in range(-isqrt(int(H2)),isqrt(int(H2))+1))-1
    assert outer-ear<=lattice
    return outer,ear,lattice

def interval_weights(q,l,r):
    weights=[]
    for i in range(l-1,r+1):
        if i==0 or i==len(q)-2:
            weights.append(F(0))
        else:
            weights.append(F(1,q[i]*q[i+1]*(2 if i==l-1 or i==r else 1)))
    return weights

def offsets(a,l,r,first=None):
    """Literal relative heights for each sign pattern."""
    for s in product((1,-1),repeat=r-l+1):
        if first is not None and s[0]!=first:
            continue
        off=[0]
        for i,x in enumerate(s,l):
            off.append(off[-1]+x*a[i])
        yield off

def window(q,a,par,l,r):
    weights=interval_weights(q,l,r)
    d=lcm(*(w.denominator for w in weights))
    w=[int(x*d) for x in weights]
    A=sum(w)
    assert A>0
    val=None
    for of in offsets(a,l,r,1):  # global sign reflection preserves parity
        B=sum(j*s for j,s in zip(w,of))
        C=sum(j*s*s for j,s in zip(w,of))
        if l==1:
            starts=[0]
        elif r==len(q)-2:
            starts=[-of[-1]]
        else:
            p=par[l-1]
            k=(-B-A*p)//(2*A)
            starts=[p+2*k,p+2*k+2]
        for x in starts:
            assert x%2==par[l-1]
            if r==len(q)-2 and x+of[-1]!=0:
                continue
            J=A*x*x+2*B*x+C
            val=J if val is None else min(val,J)
    return F(val,d) if val is not None else None

def brute_window(q,a,par,l,r):
    weights=interval_weights(q,l,r)
    vals=[]
    for of in offsets(a,l,r):
        if l==1:
            starts=[0]
        elif r==len(q)-2:
            starts=[-of[-1]]
        else:
            starts=range(-max(of)-2,-min(of)+3)
        for x in starts:
            if x%2==par[l-1] and (r!=len(q)-2 or x+of[-1]==0):
                vals.append(sum(w*(x+y)**2 for w,y in zip(weights,of)))
    return min(vals) if vals else None

def opt_windows(q,a,p,W):
    m=len(a)-1
    best=[F(0)]
    for r in range(1,m+1):
        K=[]
        for l in range(max(1,r-W+1),r+1):
            v=window(q,a,p,l,r)
            if v is not None:
                K.append(best[l-1]+v)
        best.append(max(K))
    return best[-1]

def exact_dp(U,q,M,horizontal):
    m=len(q)-2
    V=[(M[i]*U[i][0] if horizontal else 0,M[i]*q[i]) for i in range(m+1)]
    remY=sum(v[1] for v in V)
    remX=sum(abs(v[0]) for v in V[1:])
    dw=[0]+[q[i]*q[i+1] for i in range(1,m)]+[0]
    den=lcm(*dw[1:-1])
    vals={(V[0][0],0):0}
    for i,(a,b) in enumerate(V[1:],1):
        remX-=abs(a)
        remY-=b
        d=0 if i==m else den//dw[i]
        nxt={}
        for (x,y),G in vals.items():
            for s in (1,-1):
                X=x+s*a
                Y=y+s*b
                if abs(X)<=remX and abs(Y)<=remY:
                    D=G+d*Y*Y
                    if D<nxt.get((X,Y),D+1):
                        nxt[X,Y]=D
        vals=nxt
    return F(vals[(0,0)],den)

def witness(n,U,q,M,signs,area,G):
    V=[(m*x,m*y) for m,(x,y) in zip(M,U[:-1])]
    assert len(signs)==len(V)
    P=[0]
    X=Y=0
    D=0
    for s,(x,y) in zip(signs,V):
        D+=s*(X*y-Y*x)
        X+=s*x; Y+=s*y
        P.append(Y)
    assert (X,Y,D)==(0,0,-G)
    A=V
    S=[u for u,s in zip(A,signs) if s==1]+[(-x,-y) for (x,y),s in zip(A,signs) if s==-1]
    z=(0,0); dbl=0
    for u in S:
        dbl+=det(z,u)
        z=psum(z,u)
    assert z==(0,0) and dbl==area
    assert all(0<nsq(v)<=n for v in V)
    Gq=sum(F(P[i+1]**2,q[i]*q[i+1]) for i in range(1,len(q)-2))
    assert Gq==G
    pairF=F(0)
    for i in range(1,len(q)-1):
        l,b,r=q[i-1:i+2]
        x,y=P[i:i+2]
        if l==0:
            pairF+=F(y*y,b*r)
        elif r==0:
            pairF+=F(x*x,l*b)
        else:
            k=(l+r)//b
            local=F(M[i]**2,k)+F((r*x+l*y)**2,l*b*r*(l+r))
            assert local==F(x*x,l*b)+F(y*y,b*r)
            pairF+=local
    assert pairF==2*G

def atan_bounds(z,n):
    below=sum((-1 if k%2 else 1)*z**(2*k+1)/(2*k+1) for k in range(2*n))
    return below,below+z**(4*n+1)/(4*n+1)

def certified_constant():
    b,c=atan_bounds(F(1,5),5)
    d,e=atan_bounds(F(1,239),3)
    lo_p,hi_p=16*b-4*e,16*c-4*d
    N=1000
    S2=sum(F(1,k*k) for k in range(1,N+1))
    S3=sum(F(1,k**3) for k in range(1,N+1))
    lo_z,hi_z=S2+F(1,N+1),S2+F(1,N)
    lo_u,hi_u=S3+F(1,2*(N+1)**2),S3+F(1,2*N*N)
    H=12
    lo_l=2*sum(F(1,(2*k+1)*3**(2*k+1)) for k in range(H))
    hi_l=lo_l+F(9,4*(2*H+1)*3**(2*H+1))
    lo_I,hi_I=lo_z/8+7*lo_u/16-hi_l/2,hi_z/8+7*hi_u/16-lo_l/2
    lo,hi=lo_p*lo_I/(4*hi_z),hi_p*hi_I/(4*lo_z)
    assert F(183796,10**6)<lo<hi<F(183798,10**6)
    # Independent direct integral bracketing. Uniform tail b_floor(t) <= 1/t.
    J=sum(2*F((j//2)**2,j)*(F(1,j*j)-F(1,(j+1)**2)) for j in range(2,2001))
    assert J<lo_I<hi_I<J+F(2,2001)
    pL,pU=1/(1+2*hi_z),1/(1+2*lo_z)
    aL,aU=(2*lo_z-F(3,2))/(3+2*pU),(2*hi_z-F(3,2))/(3+2*pL)
    assert F(1,6)<aL*aL<aU*aU<F(1,2) and pU<F(1,3)
    EL=F(3,8)+pL/2+(2*lo_z-F(3,2))**2/(6+4*pU)
    EU=F(3,8)+pU/2+(2*hi_z-F(3,2))**2/(6+4*pL)
    C_L,C_U=lo_p*EL/(8*hi_z),hi_p*EU/(8*lo_z)
    assert F(227672,10**6)<C_L<C_U<F(227675,10**6)
    return lo,hi,C_L,C_U

def main():
    sizes=range(17,501)
    rays=0
    for n in sizes:
        U=direct(n)
        assert U==mediant(n)
        M=maximal(n,U)
        q,D,L=bounded_fan(n,U,M)
        check_fan_charge_and_dual(n,U,M,q,D,L)
        check_shell(n,U,D)
        rays+=len(D)
    print("unimodular, charge and disk-neighbor checks:",len(sizes),rays)
    for n in (2500,10000,40000):
        U=mediant(n); M=maximal(n,U)
        q,D,L=bounded_fan(n,U,M)
        check_fan_charge_and_dual(n,U,M,q,D,L)
        o,e,h=check_shell(n,U,D)
        print("outer shell (n,size,ears,k2 cap):",n,o,e,h)
    prior=Path(__file__).with_name("prior83.txt").read_text().splitlines()
    hashes=sha256()
    brute_ct=dp_x=dp_y=pair_tight=w_tight=y_tight=0
    selected={17,18,20,25,29,40,64,80,100}
    for line in prior:
        n,m,margin,A,G,p=line.split()
        n,m,margin,A,G,p=int(n),int(m),int(margin),int(A),int(G),int(p,16)
        U=mediant(n); M=maximal(n,U)
        assert len(U)==m+1
        q,D,L=bounded_fan(n,U,M)
        a=[q[i]*M[i] for i in range(m)]
        parity=[0]
        for x in a[1:]:
            parity.append((parity[-1]+x)%2)
        assert parity[-1]==0
        sig=[(1 if (p>>i)&1 else -1) for i in range(m-1,-1,-1)]
        witness(n,U,q,M,sig,A,G)
        L0=sum(L)/2
        W1=opt_windows(q,a,parity,1)
        W4=opt_windows(q,a,parity,4)
        W8=opt_windows(q,a,parity,8)
        Gy=exact_dp(U,q,M,False)
        dp_y+=1
        assert L0<=W1<=W4<=W8<=Gy<=G
        if n<=29:
            assert exact_dp(U,q,M,True)==G
            dp_x+=1
        if n in (17,25):
            for l in range(1,m):
                for r in range(l,min(m,l+5)):
                    assert window(q,a,parity,l,r)==brute_window(q,a,parity,l,r)
                    brute_ct+=1
        if W8>G-2: w_tight+=1
        if Gy>G-2: y_tight+=1
        if L0>G-2: pair_tight+=1
        if n in selected:
            print("n=%3d pair=%8.4f w1=%8.4f w4=%8.4f w8=%8.4f vert=%3s full=%3d" %
                  (n,float(L0),float(W1),float(W4),float(W8),str(Gy),G))
        hashes.update(("%d:%s,%s,%s,%s,%s,%d\n"%(n,L0,W1,W4,W8,Gy,G)).encode())
    print("literal windows:",brute_ct,"vertical DPs:",dp_y,"unpruned horizontal DPs:",dp_x)
    print("exact gaps certified using parity at pair/window/vertical:",pair_tight,w_tight,y_tight)
    print("table SHA256",hashes.hexdigest())
    lo,hi,CL,CU=certified_constant()
    print("radial-only constant enclosed:",format(float(lo),".10f"),format(float(hi),".10f"))
    print("charge and outer-shell constant enclosed:",format(float(CL),".10f"),format(float(CU),".10f"))
    print("PASS")

if __name__=="__main__":
    main()
