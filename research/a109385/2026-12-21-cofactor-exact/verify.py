#!/usr/bin/env python3
"""Exact ordinary integer replay for A109385's one-distinguished subclass."""
from math import comb, factorial
from itertools import permutations
from functools import lru_cache

def balanced(m):
    return (m//3,(m+1)//3,(m+2)//3)

def end_split(m):
    B=(m+1)//2-1
    return B//2,(B+1)//2,m-B

def product(L):
    z=1
    for x in L:z*=x
    return z

def factprod(L):
    return product(map(factorial,L))

def multiply_lines(L):
    c=[1]
    for a,b in L:
        z=[0]*(len(c)+1)
        for j,x in enumerate(c):z[j]+=a*x;z[j+1]+=b*x
        c=z
    return c

def factors(m):
    k=m//3
    num=[(x+j,4) for x in balanced(m) for j in range(1,5)]
    num += [(k+5,4),(k+6,4),(k,4)]
    den=[(x+j,d) for x,d in zip(end_split(m),(3,3,6)) for j in range(1,d+1)]
    den += [(k+1,4),(k+2,4),(k+4,4)]
    return num,den

def slope_certificate():
    for m in range(90,102):
        k=m//3
        assert 8*(k+1)*(k+2)*factprod(balanced(m))<k*factprod(end_split(m))
        num,den=map(multiply_lines,factors(m))
        assert len(num)==len(den)==16
        assert all(a<=b for a,b in zip(num,den))
        # Integrally compare the actual ratio with the factorial cancellation independently.
        for t in range(30):
            z=m+12*t; k=z//3
            Rnum=8*(k+1)*(k+2)*factprod(balanced(z))
            Rden=k*factprod(end_split(z))
            Z=z+12; K=Z//3
            Snum=8*(K+1)*(K+2)*factprod(balanced(Z))
            Sden=K*factprod(end_split(Z))
            A,B=factors(m); U=product(a+b*t for a,b in A); V=product(a+b*t for a,b in B)
            assert Snum*Rden*V==Sden*Rnum*U
            assert Snum<Sden and Snum*Rden<=Rnum*Sden
    print('12 base inequalities and 12 coefficientwise degree-15 comparisons; 360 factorial-ratio cross-checks',flush=True)

@lru_cache(None)
def weights(m):
    return [[comb(m,b)*comb(b,a) if a<=b else 0 for b in range(m+1)] for a in range(m+1)]

def sym(n,B=None):
    if B is None:B=n
    if B<0:return 0
    W=weights(n);D=[0]*(B+3)
    for a in range(B,-1,-1):
        D[a]=max(D[a+1],max(W[a][b]+D[b+2] for b in range(a,B+1)))
    return D[0]

def cof(m,cap0,cap1):
    """Exact cofactor runs: the state is the start of each current 1-run."""
    W=weights(m)
    states={(-1,-1):0}
    for b in range(max(cap0,cap1)+2):
        steps=[(a,c) for a in range(2 if b<=cap0 else 1)
                     for c in range(2 if b<=cap1 else 1)]
        N={}
        for (x,y),v in states.items():
            star=W[max(x,y)][b-1] if x>=0 and y>=0 else 0
            w0=W[x][b-1] if x>=0 and (y<0 or x<y) else 0
            w1=W[y][b-1] if y>=0 and (x<0 or y<x) else 0
            for a,c in steps:
                z=v+(star if not a or not c else 0)+(w0 if not a else 0)+(w1 if not c else 0)
                k=((x if x>=0 else b) if a else -1,(y if y>=0 else b) if c else -1)
                if z>N.get(k,-1):N[k]=z
        states=N
    return states[(-1,-1)]

@lru_cache(None)
def prefix_formula(m,B):
    if B<0:return 0
    if B<=1:return weights(m+1)[0][B]
    return max(weights(m+1)[c][B]+prefix_formula(m,c-2)
               for c in {B//2,(B+1)//2})

def center_formula(m):
    return max(weights(m+1)[a][a+j]+prefix_formula(m,a-2)+prefix_formula(m,z-2)
               for a,j,z in set(permutations(balanced(m+1))))

def central_choices():
    count=0
    for m in range(6,48):
        W=weights(m);k=m//3;M=max(max(row) for row in W)
        N=max(max(row) for row in weights(m+1))
        for x in range(1,m):
            for z in range(1,m-x+1):
                b=m-z
                for u in range(1,x+1):
                    for w in range(1,z+1):
                        v=W[x-u][b]+W[x][b]+W[x][b+w]
                        assert v<=N
                        if v==N:
                            assert u==w==1 and sorted((x,m-x-z+1,z))==list(balanced(m+1))
                        else:
                            assert (N-v)*(k+1)*(k+2)>=M*k
                        count+=1
    print(count,'exact central layout/tie/deficit checks',flush=True)

if __name__=='__main__':
    slope_certificate()
    central_choices()
    prefixes=0
    for m in range(1,91):
        for B in range((m-1)//3+1):
            v=prefix_formula(m,B)
            assert v==cof(m,B,B-1)==sym(m+1,B)
            prefixes+=1
    print(prefixes,'weighted prefix compression checks',flush=True)
    for n in range(1,104):
        s=sym(n); t=cof(n-1,n-1,n-1)
        assert s==t,(n,s,t)
        if n>=91:assert s==center_formula(n-1)
        if n in (1,10,30,60,90,91,92,93,103):
            print('full recurrence',n,s,flush=True)
    for n in (121,180,210,300,501,900):
        assert center_formula(n-1)==sym(n)
    print('all 1–90 finite bridge; 13 direct checks across the symbolic range, plus six large formula comparisons',flush=True)
