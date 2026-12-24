#!/usr/bin/env python3
"""Exact finite matrix, rational, trace, and phase checks. None is an asymptotic oracle."""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, isqrt, prod
from random import Random

I=(1,0,0,1)
T={d:(d,1,1,0) for d in (1,2)}
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
def rem(x,m): return tuple(t%m for t in x)
def act(a,x):
    return a[0]*x[0]+a[1]*x[1],a[2]*x[0]+a[3]*x[1]
def mpow(a,n,m=None):
    b=I if m is None else rem(I,m)
    while n:
        if n&1:
            b=mul(b,a)
            if m is not None: b=rem(b,m)
        a=mul(a,a)
        if m is not None: a=rem(a,m)
        n//=2
    return b
def word(w):
    a=I
    for d in w: a=mul(a,T[d])
    return a
def frac(w):
    x=F(w[-1])
    for d in w[-2::-1]: x=d+1/x
    return x
def even_period(d,m):
    a=rem(I,m)
    p=rem(mul(T[d],T[d]),m); b=p; k=2
    while b!=a:
        b=rem(mul(b,p),m); k+=2
        assert k<=2*m**4
    return k

# Breadth-first column routing, independent of the proof's shear/CRT construction.
def routes(m):
    s=(2%m,1%m); dd={s:()}; qq=deque([s])
    while qq:
        cur=qq.popleft()
        for d in (1,2):
            nxt=((d*cur[0]+cur[1])%m,cur[0])
            if nxt not in dd:
                dd[nxt]=(d,)+dd[cur]; qq.append(nxt)
    want={(a,b) for a,b in product(range(m),repeat=2) if gcd(gcd(a,b),m)==1}
    assert dd.keys()==want
    return dd

def routing():
    n=0; r=0
    for m in range(1,17):
        dd=routes(m); r+=len(dd)
        e,f=even_period(1,m),even_period(2,m)
        assert mpow(T[1],e,m)==mpow(T[2],f,m)==rem(I,m)
        # Replace route lookup by separately inverting the prefix via a finite permutation.
        for prefix in ((),(1,2),(2,1,1),(2,2,2,1),(1,1,2,1,2)):
            pre=word(prefix)
            translated={tuple(z%m for z in act(pre,g)):w for g,w in dd.items()}
            assert translated.keys()==dd.keys()
            for idx,(g,w) in enumerate(sorted(translated.items())):
                i=idx%4; j=idx%3
                full=prefix+(1,)*(e*i)+(2,)*(f*j)+w+(2,)
                q,_,p,_=word(full)
                direct=frac((1,)+full)
                assert (q%m,p%m)==g and gcd(q,p)==1
                assert direct==F(q+p,q) and direct.denominator==q
                n+=1
    print("primitive residue states",r,"prefix/rational reconciliations",n)

def fresh_fields():
    count=0
    for p in (3,7,11,13,17,19,23,29,31):
        m=p*p; r=even_period(1,m); inv=mpow(T[1],r-1,m)
        a=rem(mul(T[2],inv),m); b=rem(mul(inv,T[2]),m)
        assert a==rem((1,1,0,1),m) and b==rem((1,0,1,1),m)
        mat=rem(mul(mpow(a,p,m),b),m)
        # Check the same positive word on the column basis directly modulo p^2.
        w=((2,)+(1,)*(r-1))*p+(1,)*(r-1)+(2,)
        cols=[]
        for x in ((1,0),(0,1)):
            for d in reversed(w): x=((d*x[0]+x[1])%m,x[0])
            cols.append(x)
        a0,c0=cols[0]; b0,d0=cols[1]
        assert mat==(a0,b0,c0,d0)
        t=(a0+d0)%m; D=t*t-4
        assert t==(2+p)%m and D%p==0 and D%m!=0 and len(w)%2==0
        count+=len(w)
    print("trace-routing primes",9,"positive word digits",count)

# Q(sqrt(5),sqrt(2),sqrt(221)) as an exact multilinear basis.
fields=(5,2,221); D=8
squares={i:prod(fields[j] for j in range(3) if i>>j&1) for i in range(D)}
def scalar(n): return (F(n),)+(F(0),)*(D-1)
def basis(j,c=1):
    v=list(scalar(0));v[1<<j]=F(c);return tuple(v)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def times(a,b):
    v=list(scalar(0))
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:v[i^j]+=squares[i&j]*x*y
    return tuple(v)
def conjugate(a,mask):
    return tuple(x*(-1 if (i&mask).bit_count()%2 else 1) for i,x in enumerate(a))
def kpow(a,n):
    r=scalar(1)
    for _ in range(n):r=times(r,a)
    return r
def mm(a,b):
    x,y,z,w=a;e,f,g,h=b
    return tuple(add(times(p,r),times(q,s)) for p,q,r,s in
        ((x,y,e,g),(x,y,f,h),(z,w,e,g),(z,w,f,h)))
def kscale(a,t):return tuple(times(x,t) for x in a)
def mkadd(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def mksub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def mat(x):return tuple(map(scalar,x))
def field_checks():
    mats=[word(w) for w in ((1,1),(2,2),(1,1,2,2))]
    roots=(add(scalar(F(3,2)),basis(0,F(1,2))),
           add(scalar(3),basis(1,2)),
           add(scalar(F(15,2)),basis(2,F(1,2))))
    projs=[]; complements=[]; pp=[]; im=[]
    for j,(A,r) in enumerate(zip(mats,roots)):
        ri=conjugate(r,1<<j)
        assert times(r,ri)==scalar(1)
        # inverse of r-ri from its exact square-root coefficient.
        c=sub(r,ri)[1<<j]
        P=kscale(mksub(mat(A),kscale(mat(I),ri)),basis(j,1/(c*fields[j])))
        Q=mksub(mat(I),P)
        assert mm(P,P)==P and mm(P,Q)==mat((0,0,0,0)) and mm(Q,Q)==Q
        projs.append(P);complements.append(Q)
        pp.append([kpow(r,n) for n in range(6)])
        im.append([kpow(ri,n) for n in range(6)])
    ex=0; nf=0
    for xx in product(range(5),repeat=3):
        a=b=I
        b=mat(b)
        for j,n in enumerate(xx):
            a=mul(a,mpow(mats[j],n))
            b=mm(b,mkadd(kscale(projs[j],pp[j][n]),kscale(complements[j],im[j][n])))
        assert b==mat(a)
        ex+=1
    for dd in product(range(-3,4),repeat=3):
        if dd==(0,0,0):continue
        u=scalar(1)
        for j,n in enumerate(dd):u=times(u,(im if n<0 else pp)[j][abs(n)])
        v=sub(u,scalar(1)); N=scalar(1)
        for s in range(D):N=times(N,conjugate(v,s))
        assert N==scalar(N[0]) and N[0] and N[0].denominator==1
        nf+=1
    print("exact spectral word products",ex,"nonzero integral norms",nf)

def phases():
    r=Random(228803); cases=0
    for q in range(2,44):
        for _ in range(45):
            p=r.randrange(1,q)
            if gcd(p,q)>1:continue
            eps=F(r.randrange(-100,101),100*q*q)
            phi=F(r.randrange(0,97),97); a=F(r.randrange(0,103),103)
            width=F(r.randrange(1,103),103)
            c=sum(0<=(phi+j*(F(p,q)+eps)-a)%1<=width for j in range(q))
            assert c>=q*width-3
            cases+=1
    print("exact translated rational phase arcs",cases)

def witness_shell():
    # Concrete 1%-wide integer shell, with three periodic block types.
    # Finite illustration, NOT a check of the asymptotic constants.
    M=2; prefix=(2,1,1); want=(0,1); P=word(prefix); X=10**400
    B3=word((1,1,2,2)); o=1
    while mpow(B3,o,M)!=rem(I,M):o+=1
    e,f=even_period(1,M),even_period(2,M)
    AA,BB,CC=mpow(T[1],e),mpow(T[2],f),mpow(B3,o)
    r=next(w for g,w in routes(M).items() if tuple(i%M for i in act(P,g))==want)
    W=word(r+(2,))
    pows=[I]
    for _ in range(500):pows.append(mul(pows[-1],BB))
    A=mpow(AA,47); C0=mpow(CC,10); out={}; tried=0
    for i in range(47,93):
        C=C0
        for k in range(10,72):
            V=mul(C,W); R=mul(P,A)
            def value(j):return mul(mul(R,pows[j]),V)
            if value(0)[0]<X:
                lo,hi=0,500
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if value(mid)[0]<X:lo=mid
                    else:hi=mid
                q,_,p,_=value(hi)
                if X<=q and 100*q<=101*X:
                    full=prefix+(1,)*(e*i)+(2,)*(f*hi)+(1,1,2,2)*(o*k)+r+(2,)
                    assert F(q+p,q)==frac((1,)+full)
                    assert gcd(q,p)==1 and (q%M,p%M)==want
                    assert q not in out
                    out[q]=(i,hi,k)
            tried+=1
            C=mul(C,CC)
        A=mul(A,AA)
    assert out
    print("illustration at 10^400: exact 1%-window distinct denominators",len(out),
          "first/third exponent pairs examined",tried,"first accepted exponent triple",out[min(out)])

routing();fresh_fields();field_checks();phases();witness_shell()
