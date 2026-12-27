#!/usr/bin/env python3
"""Exact adjacent-orbit gap survival replay, original seed."""
import ctypes as C, ctypes.util, hashlib, sys, time
from fractions import Fraction
class Mpz(C.Structure):
    _fields_=[("alloc",C.c_int),("size",C.c_int),("data",C.c_void_p)]
A=C.POINTER(Mpz)
lib=C.CDLL(ctypes.util.find_library("gmp"))
def fn(k,*types,out=None):
    f=getattr(lib,"__gmpz_"+k);f.argtypes=list(types);f.restype=out
    return f
init=fn("init_set_ui",A,C.c_ulong);clear=fn("clear",A)
setstr=fn("set_str",A,C.c_char_p,C.c_int,out=C.c_int)
shift=fn("tdiv_q_2exp",A,A,C.c_ulong); mod=fn("tdiv_r_2exp",A,A,C.c_ulong)
mul=fn("mul",A,A,A);add=fn("add",A,A,A);add1=fn("add_ui",A,A,C.c_ulong)
bit=fn("sizeinbase",A,C.c_int,out=C.c_size_t)
export=fn("export",C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,A,out=C.c_void_p)
def asbytes(z):
    width=(bit(z,2)+7)//8; buf=C.create_string_buffer(width);n=C.c_size_t()
    export(buf,C.byref(n),1,1,1,0,z)
    return bytes(buf)[:n.value]
def replay(n,L=1024,H=72):
    u=Mpz();r=Mpz();mulbuf=Mpz(); U=C.byref(u); R=C.byref(r); M=C.byref(mulbuf)
    init(U,2);init(R,0);init(M,0)
    digits=bytearray(); anchors=[]
    try:
        muls={}; off=(1,2,3,5); marks=(1,0,2,0)
        while len(digits)<n:
            k=min(n-len(digits),L);mod(R,U,k+1+H)
            xe=int.from_bytes(asbytes(R),"big");anchors.append(xe)
            x=xe&((1<<(k+1))-1)
            for _ in range(k):
                t=x%4
                digits.append(marks[t])
                x=6*(x//4)+off[t]
            if k not in muls: muls[k]=str(2*3**k).encode()
            assert setstr(M,muls[k],10)==0
            shift(U,U,k+1);mul(U,U,M)
            assert setstr(R,str(x).encode(),10)==0
            add(U,U,R)
        add1(U,U,1)
        return digits,hashlib.sha256(asbytes(U)).hexdigest(),bit(U,2),anchors
    finally:
        for z in [U,R,M]: clear(z)
from collections import Counter
def shifts(raw,N):
    assert len(raw)>=N+2
    left=bytearray(N);right=bytearray(N)
    r=l=0
    for k in range(len(raw)-2,N-1,-1):
        e,a=raw[k],raw[k+1]
        l=l+1 if e==2 or (e==0 and a!=0) else 0
        r=r+1 if e==1 or (e==0 and a!=0) else 0
    assert l<len(raw)-1-N and r<len(raw)-1-N, 'insufficient terminal tail'
    for k in range(N-1,-1,-1):
        e,a=raw[k],raw[k+1]
        l=l+1 if e==2 or (e==0 and a!=0) else 0
        r=r+1 if e==1 or (e==0 and a!=0) else 0
        left[k]=l;right[k]=r
    return left,right
def v(y):
    a=5*y+(2 if y%2==0 else 3)
    return (a&-a).bit_length()-2
def check_scalar(l,r,n):
    y=3
    for j in range(n):
        assert l[j]==v(y-1) and r[j]==v(y),(j,y,l[j],r[j])
        y=(3*y+(y%4==1))//2
def present(a,N):
    m=max(a);k=a.index(m)
    print('max',m,'first index',k,'hist',sorted(Counter(a).items()))
    for j in (1,2,3,6,10,15,20):
        n=sum(k for x,k in Counter(a).items() if x>=j)
        print('tail',j,'count',n,'reference expectation',str(Fraction(N,2**j)))
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10_000_000
    start=time.monotonic()
    raw,term,height,anchors=replay(N+96)
    L,R=shifts(raw,N)
    print('signed prefix SHA',hashlib.sha256(raw[:N]).hexdigest())
    check_scalar(L,R,min(N,20000))
    print('scalar exact v2 controls',min(N,20000))
    # Two distinct prefixes separate the left and right channels in the combined digest.
    h=hashlib.sha256(b'left:'); h.update(L);h.update(b'right:');h.update(R)
    print('both gap times SHA',h.hexdigest())
    print('LEFT');present(L,N)
    print('RIGHT');present(R,N)
    equal=sum((l==0)==(r==0) for l,r in zip(L,R))
    assert equal==raw.count(0,0,N)
    print('same first split',equal, 'elapsed',time.monotonic()-start)
    # Any other pair with retention two or more below the maximum has
    # g >= (8/9)*(2/3)^R, already greater than the maximal-retention upper bound.
    kmax=max(max(L),max(R))
    H=72
    scl=Fraction(2,3)**H
    res=[]
    for side,values in [('left',L),('right',R)]:
        for k,n in enumerate(values):
            if n < kmax-1: continue
            block,j=divmod(k,1024)
            x=anchors[block]
            for i in range(j): x=6*(x//4)+[1,2,3,5][x%4]
            y=(x+1)&((1<<(H+1))-1)
            y=y+int(side=='right')-1
            if y<0: y+=1<<(H+1)
            assert v(y)==n
            a,b=y,y+1
            for _ in range(H):
                a=(3*a+(a%4==1))//2;b=(3*b+(b%4==1))//2
            lower=scl*(b-a-Fraction(6,5));upper=scl*(b-a+Fraction(6,5))
            res.append((lower,upper,k,side,n,y,b-a))
            print('candidate',k,side,n,'input residue',y,'D72',b-a,'interval',lower,upper,'decimal',float(lower),float(upper))
    res.sort()
    for a in res[1:]: assert res[0][1]<a[0]
    print('certified minimum among both sides of every prefix term',res[0][2:5])
