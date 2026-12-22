from fractions import Fraction as F
from random import Random
from math import isqrt

R=Random(125374)
def rat():
    return F(R.randrange(-11,12),R.randrange(1,10))
def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))
def mv(A,x):
    return [dot(a,x) for a in A]
def tr(A):
    return list(zip(*A))
def solve(A,b):
    rows=[list(map(F,a))+[F(z)] for a,z in zip(A,b)]
    n=len(rows)
    for j in range(n):
        k=next(k for k in range(j,n) if rows[k][j])
        rows[j],rows[k]=rows[k],rows[j]
        d=rows[j][j]
        rows[j]=[x/d for x in rows[j]]
        for k in range(n):
            if k!=j and rows[k][j]:
                d=rows[k][j]
                rows[k]=[x-d*y for x,y in zip(rows[k],rows[j])]
    z=[a[-1] for a in rows]
    assert mv(A,z)==list(b)
    return z
def nodes(a,x,v,h):
    z=[x,x+h*v]
    for u in a:
        v+=h*u
        z.append(z[-1]+h*v)
    return z
def acc(x,h):
    return [(x[i+1]+x[i-1]-2*x[i])/h**2 for i in range(1,len(x)-1)]
def direct(y,a,h):
    v=F(0)
    p=F(0)
    for j,z in enumerate(a,1):
        l=(j-F(1,2))*h
        u=min((j+F(1,2))*h,y)
        if u>l:
            v+=(u-l)*z
            p+=((y-l)**2-(y-u)**2)*z/2
    return p,v
def prod2(a,b):
    out={}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            out[i+k,j+l]=out.get((i+k,j+l),F(0))+v*w
    return out
def residue_energy(a,p,q,x,u,v,c,d,e):
    z={(0,0):x,(1,0):u,(0,1):v}
    y={(0,0):a-c,(1,0):p,(0,1):q}
    for k,b in z.items():
        y[k]=y.get(k,F(0))-d*b
    for k,b in prod2(z,z).items():
        y[k]=y.get(k,F(0))-e*b
    return prod2(y,y)
mc=ad=deriv=0
for N in (6,9,12,15,18,24,30):
    h=F(1,N)
    K=[[h*h*max(i-j,0) for j in range(1,N)] for i in range(1,N)]
    for _ in range(45):
        a,p,q=[ [rat() for i in range(1,N)] for k in range(3)]
        xinit,vinit=rat(),rat()
        nx=nodes(a,xinit,vinit,h)
        np,nq=nodes(p,F(0),F(0),h),nodes(q,F(0),F(0),h)
        for i,t in enumerate(nx):
            mom,vel=direct(i*h,a,h)
            local=a[i-1]*h*h/8 if 0<i<N else F(0)
            assert t==xinit+i*h*vinit+mom-local
            if 0<i<N:
                assert vinit+vel==(nx[i+1]-nx[i-1])/(2*h)
            elif i==N:
                assert vinit+vel==(nx[N]-nx[N-1])/h
            mc+=1
        assert acc(nx,h)==a
        assert mv(K,p)==np[1:-1]
        assert dot(q,mv(K,p))==dot(mv(tr(K),q),p)
        ad+=1
        c,d,e=[rat() for _ in range(3)]
        for ai,pi,qi,xi,ui,vi in zip(a,p,q,nx[1:-1],np[1:-1],nq[1:-1]):
            rr=ai-(c+d*xi+e*xi*xi)
            rr1=pi-(d+2*e*xi)*ui
            rr2=qi-(d+2*e*xi)*vi
            E=residue_energy(ai,pi,qi,xi,ui,vi,c,d,e)
            assert E[1,0]==2*rr*rr1
            assert E[0,1]==2*rr*rr2
            assert E[1,1]==2*(rr1*rr2-2*e*rr*ui*vi)
            deriv+=1
print('midpoint integrations',mc,'triangular adjoints',ad,'polynomial differential fixtures',deriv)

def gram(A):
    cols=tr(A)
    return [[dot(a,b) for b in cols] for a in cols]
def linear_residual(x,h,alpha,beta):
    return [a-alpha*t-beta for a,t in zip(acc(x,h),x[1:-1])]
pairs=exact_gradient=0
for N in (6,9,12,15,18):
    h=F(1,N)
    m=N//3
    K=[[h*h*max(i-j,0) for j in range(1,N)] for i in range(1,N)]
    C=[[h]* (N-1)]+[[h*h*max(i-j,0) for j in range(1,N)] for i in (m,2*m,N)]
    for _ in range(24):
        x0,v0,x1,x2,xN,vN,alpha,beta=[rat() for _ in range(8)]
        aff=[x0+i*h*v0 for i in range(N+1)]
        d=[vN-v0,x1-aff[m],x2-aff[2*m],xN-aff[N]]
        D=[[F(i==j)-alpha*K[i][j] for j in range(N-1)] for i in range(N-1)]
        f=[alpha*t+beta for t in aff[1:-1]]
        G=gram(D)
        A=[g+list(c) for g,c in zip(G,tr(C))]+[c+[F(0)]*4 for c in C]
        a=solve(A,mv(tr(D),f)+d)[:N-1]
        xn=nodes(a,x0,v0,h)
        assert mv(C,a)==d
        template=[F(0)]*(N+1)
        fixed={0:x0,1:x0+h*v0,m:x1,2*m:x2,N-1:xN-h*vN,N:xN}
        for k,v in fixed.items():
            template[k]=v
        free=[i for i in range(N+1) if i not in fixed]
        B=[]
        for j in free:
            unit=[F(i==j) for i in range(N+1)]
            B.append(linear_residual(unit,h,alpha,F(0)))
        Bt=list(zip(*B))
        f2=[-t for t in linear_residual(template,h,alpha,beta)]
        values=solve(gram(Bt),mv(B,f2))
        for j,v in zip(free,values):
            template[j]=v
        assert xn==template
        res=linear_residual(xn,h,alpha,beta)
        assert res==[u-v for u,v in zip(mv(D,a),f)]
        assert all(dot(w,res)==0 for w in B)
        exact_gradient+=len(B)
        pairs+=1
print('independent clamped KKT versus nodal solves',pairs,'exact free stationarity rows',exact_gradient)

def qsolve(rhs):
    n=len(rhs)-1
    diag=[2]+[4]*(n-1)+[2]
    diag=list(map(F,diag))
    rhs=[6*x for x in rhs]
    for i in range(1,n+1):
        d=diag[i-1]
        diag[i]-=1/d
        rhs[i]-=rhs[i-1]/d
    out=[F(0)]*(n+1)
    out[-1]=rhs[-1]/diag[-1]
    for i in reversed(range(n)):
        out[i]=(rhs[i]-out[i+1])/diag[i]
    return out
def Q(x):
    return [(x[i]*(2 if i in (0,len(x)-1) else 4)+(x[i-1] if i else 0)+(x[i+1] if i+1<len(x) else 0))/6 for i in range(len(x))]
def qmul(u,v):
    a,b=u
    c,d=v
    return (a*c+3*b*d,a*d+b*c)
scale=10**70
s=isqrt(3*scale**2)
slo,shi=F(s,scale),F(s+1,scale)
assert slo**2<3<shi**2
def bracket(u):
    a,b=u
    return sorted((a+b*slo,a+b*shi))
columns=geoms=0
for N in (3,6,9,12,18,24,36,48,64):
    e=[F(1)]+[F(0)]*N
    w=qsolve(e)
    assert Q(w)==e
    U=(0,2)
    eps=F(7,3**(N-1))
    for a in w:
        l,r=bracket(U)
        assert max(abs(a-l),abs(a-r))<=eps
        U=qmul(U,(-2,1))
        columns+=1
    for _ in range(30):
        a,b=rat(),rat()
        rhs=[-a/2]+[F(0)]*(N-1)+[-b/2]
        y=qsolve(rhs)
        assert Q(y)==rhs
        p1mass=sum((p*p+p*q+q*q)/3 for p,q in zip(y,y[1:]))
        assert p1mass==dot(y,rhs)
        l,r=bracket((0,(a*a+b*b)/2))
        assert max(abs(p1mass-l),abs(p1mass-r))<=eps*(abs(a)+abs(b))**2/4
        geoms+=1
print('half-line boundary columns',columns,'clamped exact energy fixtures',geoms)

def poly(a,fac):
    y=[F(0)]*(len(a)+1)
    for i,x in enumerate(a):
        y[i]+=fac[0]*x
        y[i+1]+=fac[1]*x
    return y
def peval(a,x):
    v=F(0)
    for c in reversed(a):
        v=x*v+c
    return v
def pnorm(a):
    return sum(x*y/F(i+j+1) for i,x in enumerate(a) for j,y in enumerate(a))
def testpoly(h):
    f=[F(1)]
    for v in [F(0),h,F(1),1-h,F(1,3),F(2,3)]:
        f=poly(f,[-v,F(1)])
    return f
u=testpoly(F(0))
du=[i*(i-1)*u[i] for i in range(2,len(u))]
kap=2*pnorm(du)/pnorm(u)
assert pnorm(du)-kap*pnorm(u)<0
nc=0
for N in (30,36,48,60,90,120,180,240):
    h=F(1,N)
    f=testpoly(h)
    xx=[peval(f,i*h) for i in range(N+1)]
    assert all(xx[i]==0 for i in (0,1,N//3,2*N//3,N-1,N))
    a=acc(xx,h)
    assert h*(dot(a,a)-kap*dot(xx,xx)) < 0
    nc+=1
print('explicit negative Hessian continuum direction and',nc,'exact discrete directions')
