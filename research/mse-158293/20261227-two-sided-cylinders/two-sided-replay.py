#!/usr/bin/env python3
"""Exact finite input/ternary-image cylinders and the natural-image seam."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import hashlib, json

# cost, least input residue, least output residue
B=((1,0,0),(2,1,2),(2,3,7))
def F(x):
    return 3*(x//2) if x%2==0 else 9*(x//4)+(2 if x%4==1 else 7)
def label(x):
    return 0 if x%2==0 else 1 if x%4==1 else 2
def addr(w):
    p=r=s=0
    for b in w:
        k,a,v=B[b];m=2**k;M=3**p
        t=((a-s)*pow(M,-1,m))%m
        h=s+M*t
        assert h%m==a
        r+=2**p*t;s=3**k*(h//m)+v;p+=k
        assert r<2**p and s<3**p
    return p,r,s

def prefix_cell(X,m,z):
    return X//m+(z<X%m)

def two_sided(b,a,X):
    P=[addr(w) for w in product(range(3),repeat=b)]
    U=[addr(w) for w in product(range(3),repeat=a)]
    assert sum(Fraction(1,3**p) for p,_,_ in P)==Fraction(5,9)**b
    assert sum(Fraction(1,2**q) for q,_,_ in U)==1
    N=sum(prefix_cell(X,3**p,s) for p,_,s in P)
    target_X=X*Fraction(5,9)**b
    A=Btot=0
    fixed_den=3**(2*b)*2**(2*a)
    diff_num=0
    ref_num=0
    checks=0
    matrix=[0]*9
    for p,r,s in P:
        for q,h,_ in U:
            e=3**p;m=2**q
            x=s+e*(((h-s)*pow(e,-1,m))%m) if m>1 else s
            assert 0<=x<e*m and x%e==s and x%m==h
            n=prefix_cell(X,e*m,x)
            A+=n
            # Multiply all conditional reference probabilities by a common integer denominator.
            ref_i=(fixed_den//(e*m))*9**b
            ref_num+=ref_i
            diff_num+=abs(n*fixed_den*5**b-N*ref_i)
            if a and b:
                # Modulo 3 gives most recent inverse branch: output tags 0,2,1.
                i=(0,2,1)[s%3]
                j=label(h)
                matrix[3*i+j]+=n
            checks+=1
    assert A==N
    assert ref_num==fixed_den*5**b
    tv=Fraction(diff_num,2*N*fixed_den*5**b)
    bound=Fraction(3**(a+b)+3**b,2)/(target_X-3**b)
    assert tv<=bound
    print("MIXED",b,a,X,checks,N,float(tv),float(bound),matrix)

def seam_probability(m):
    # Past short~Bin(m,3/5); future short~Bin(m,1/2).
    tail=[1]
    for j in range(1,m+1):
        tail.append(tail[-1]+comb(m,j))
    g=(m+19)//20
    n=sum(comb(m,k)*3**k*2**(m-k)*tail[k-g] for k in range(g,m+1))
    return Fraction(n,10**m)

def main():
    trace=hashlib.sha256()
    checked=0
    for depth in range(9):
        insets={};outsets={}
        for w in product(range(3),repeat=depth):
            p,r,s=addr(w)
            assert (p,r) not in insets and (p,s) not in outsets
            insets[p,r]=w;outsets[p,s]=w
            for j in (0,1,17):
                x=r+2**p*j
                for b in w:
                    assert label(x)==b
                    x=F(x)
                assert x==s+3**p*j
                checked+=1
            trace.update(json.dumps([p,r,s],separators=(",",":")).encode()+b"\n")
    print("CYLINDER word-depth 0..8 direct branch/replay checks",checked,"trace sha256",trace.hexdigest())
    for b,a in [(2,2),(4,4),(5,6)]:
        two_sided(b,a,100000003)
    for m in (32,128,512,2048,8192):
        p=seam_probability(m)
        print("SEAM gap>=1/20",m,float(p))
if __name__=="__main__":main()
