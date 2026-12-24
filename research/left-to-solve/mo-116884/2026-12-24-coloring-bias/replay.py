#!/usr/bin/env python3
"""Exact replay for the MO 116884 finite comparisons and asymptotic diagnostics."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
import re
import sys

M=60

@cache
def partitions(n,maxpart):
    if n==0:
        return ((),)
    return tuple((j,)+u for j in range(1,min(n,maxpart)+1)
                 for u in partitions(n-j,j))

@cache
def neighborhood_weights(a):
    ans=Counter()
    for p in partitions(a,a):
        den=prod(factorial(j)**r*factorial(r) for j,r in Counter(p).items())
        ans[sum((1<<j)-1 for j in p)] += (
            (-1)**(len(p)-1)*factorial(len(p)-1)*(factorial(a)//den))
    return {x:v for x,v in ans.items() if v}

def connected(a,b):
    """Möbius inversion of the induced partition on the smaller side."""
    return sum(v*x**b for x,v in neighborhood_weights(a).items())

@cache
def S(m):
    return sum(comb(m,i)*(1<<(i*(m-i))) for i in range(m+1))

def convolution_totals(M):
    B=[1]
    for m in range(1,M+1):
        z=S(m)-sum(comb(m,j)*B[j]*B[m-j] for j in range(1,m))
        assert z%2==0 and z>0
        B.append(z//2)
    return B

def count_balanced(M):
    parts=[[] for _ in range(M+1)]
    parts[1]=[(0,1,1)]
    for m in range(2,M+1):
        for a in range(1,m//2+1):
            b=m-a
            z=comb(m,a)*connected(a,b)
            d=1+int(a==b)
            assert z>0 and z%d==0
            parts[m].append((a,b,z//d))
    T=[{1:1}]
    for m in range(1,M+1):
        z=defaultdict(int)
        for s in range(1,m+1):
            f=comb(m-1,s-1)
            for a,b,c in parts[s]:
                g=f*c
                for mask,w in T[m-s].items():
                    z[(mask<<a)|(mask<<b)]+=g*w
        T.append(z)
    return T

def brute(n):
    """No connectivity recurrence: enumerate labelled edge sets and all colorings."""
    m=2*n
    edge=list(combinations(range(m),2))
    full=(1<<len(edge))-1
    choices=Counter()
    # Vertex 0 is anchored, so each unordered cut appears once.
    for c in range(1<<(m-1)):
        mask=c<<1
        allow=sum(1<<i for i,(a,b) in enumerate(edge)
                  if ((mask>>a)^(mask>>b))&1)
        choices[allow,mask.bit_count()==n]+=1
    ans=[0]*4
    for u in range(full+1):
        w=z=0
        for (allow,bal),num in choices.items():
            if (allow&u)==u:
                w+=num
                z+=num*bal
        ans[0]+=int(z>0)
        ans[1]+=int(w>0)
        ans[2]+=z
        ans[3]+=w
    return ans

def ways(ds,target):
    return sum(int(sum(d*(1-2*((s>>i)&1)) for i,d in enumerate(ds))==target)
               for s in range(1<<len(ds)))

def oracle():
    b=convolution_totals(M)
    t=count_balanced(M)
    rows=[]
    log=[]
    for m in range(1,M+1):
        assert sum(t[m].values())==b[m]
        if m%2:
            continue
        n=m//2
        a=sum(v for mask,v in t[m].items() if (mask>>n)&1)
        z=comb(m,n)*(1<<(n*n))
        p=F(a,b[m])
        q=F(z,S(m))
        assert p>q
        if rows:
            oa,ob=rows[-1][:2]
            assert oa*b[m]>a*ob
        rows.append((a,b[m],len(t[m])))
        if n<=3:
            assert brute(n)==[a,b[m],z//2,S(m)//2]
        if n>=4:
            x=F(m*S(m-1),S(m))
            u=F(z-2*a,z)
            v=F(S(m)-2*b[m],S(m))
            den=F(1,n**3)*(1<<(3*n))
            # Diagnostic only: paper asymptotics not inferred from these checks.
            assert abs((v-x)*den)<8
            assert abs((u-F(2*n*n,1<<(2*n)))*den)<40
            eps=(p/q-(1+x+x*x-F(2*n*n,1<<(2*n))))*den
            assert abs(eps)<40
            log.append((n,eps))
    return rows,log

def main():
    r,e=oracle()
    digest=sha256("".join(f"{a},{b},{c}\n" for a,b,c in r).encode()).hexdigest()
    assert digest=="8a996b0461a4beec72c2d166cb22a62d60599847ee76d97549b8fc60a8b78f01"
    if len(sys.argv)>1:
        source=Path(sys.argv[1]).read_text(encoding="utf-8")
        section=source.split("def exactRows",1)[1].split("def falling",1)[0]
        lean_rows=[tuple(map(int,p)) for p in re.findall(r"\(([0-9]+), ([0-9]+)\)",section)]
        assert lean_rows==[item[:2] for item in r]
    for d in range(-200,201):
        for l in ([1],[1,1],[0],[-1,0,2],[3,0,-3,2,1]):
            assert ways([d]+l,0)==2*ways(l,-d)
        assert max(0,ways([1],-d)-1)==0
        assert max(0,ways([1,1],-d)-1)==int(d==0)
        assert max(0,ways([0],-d)-1)==int(d==0)
    for n in range(30,1001):
        assert 234*n*n*(n+1)*(n+2)<1<<n
        assert 234*(n+1)**2*(n+2)*(n+3)<468*n*n*(n+1)*(n+2)
        assert 5*n*n+F(19*(n+1)**2,1)<=26*n*n
    b=convolution_totals(9)
    c=[1]
    for n in range(1,len(b)):
        c.append(-sum(comb(n,k)*b[n-k]*c[k] for k in range(n)))
    assert c[:4]==[1,-1,0,-1]
    E=sum(F(1,1<<(j*j))*(1+int(j>0)) for j in range(12))
    O=2*sum(F(1,1<<(j*(j+1))) for j in range(12))
    C=O/E
    # Consecutive theta-tail term ratios are < 1/2 beyond the first omitted term.
    cl=O/(E+F(4,1<<144))
    cu=(O+F(4,1<<156))/E
    for a,b,out in ((cl,cu,1189203999903),(cl*cl-2,cu*cu-2,-585793846614)):
        assert F(2*out-1,2*10**12)<a<=b<F(2*out+1,2*10**12)
    print("M=60; 60 labelled total counts via exact square-root recurrence")
    print("30 balanced counts via partition inversion and exact size-support masks")
    print("finite strict monotonicity: 29/29; positive bias: 30/30")
    print("independent literal edge-set enumeration agrees at 2, 4, 6 vertices")
    print("finite digest:",digest)
    print("2005 anchored orientation checks; 1203 excess checks; 971 tail-inequality checks")
    print("inverse coefficients to degree 9:",c)
    print(f"theta ratio: {float(C):.12f}; squared minus two: {float(C*C-2):.12f}")
    print("last normalized residual: n=",e[-1][0],f"{float(e[-1][1]):.12f}")
    print("PASS")

if __name__=="__main__":
    main()
