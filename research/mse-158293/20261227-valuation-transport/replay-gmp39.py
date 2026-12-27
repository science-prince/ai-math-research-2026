#!/usr/bin/env python3
"""Exact seed-2 recurrence, low-bit chunk replay with GMP. No files needed."""
import ctypes as C, ctypes.util, hashlib, itertools, math, sys, time
from collections import Counter
from fractions import Fraction

def scalar(y, n):
    e = bytearray()
    for _ in range(n):
        b=(0,1,0,2)[y % 4]
        e.append(b)
        y=(3*y+(0,1,-1)[b])//2
    return e,y

def gmp_orbit(n, chunk=39):
    assert 1 <= chunk <= 39
    class Mpz(C.Structure):
        _fields_=[("alloc",C.c_int),("size",C.c_int),("data",C.c_void_p)]
    A=C.POINTER(Mpz); z=Mpz()
    lib=C.CDLL(ctypes.util.find_library("gmp"))
    def fn(k,*types,out=None):
        f=getattr(lib,"__gmpz_"+k);f.argtypes=list(types);f.restype=out
        return f
    init=fn("init_set_ui",A,C.c_ulong)
    clear=fn("clear",A)
    get=fn("get_ui",A,out=C.c_ulong)
    shift=fn("tdiv_q_2exp",A,A,C.c_ulong)
    mul=fn("mul_ui",A,A,C.c_ulong)
    add=fn("add_ui",A,A,C.c_ulong)
    size=fn("sizeinbase",A,C.c_int,out=C.c_size_t)
    export=fn("export",C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,A,out=C.c_void_p)
    init(C.byref(z),3); e=bytearray()
    try:
        while len(e)<n:
            L=min(n-len(e),chunk)
            x=get(C.byref(z)) & ((1<<(L+1))-1)
            for _ in range(L):
                b=(0,1,0,2)[x&3]
                e.append(b)
                x=(3*x+(0,1,-1)[b])//2
            assert x<(1<<64)
            shift(C.byref(z),C.byref(z),L+1)
            mul(C.byref(z),C.byref(z),2*3**L)
            add(C.byref(z),C.byref(z),x)
        nb=size(C.byref(z),2); bits=C.create_string_buffer((nb+7)//8)
        written=C.c_size_t()
        export(bits,C.byref(written),1,1,1,0,C.byref(z))
        return e,bytes(bits)[:written.value],nb
    finally:
        clear(C.byref(z))

def packet(N, chunk, J=32):
    for k in [0,1,2,39,77,999,10000]:
        g,t,_=gmp_orbit(k,chunk);s,x=scalar(3,k)
        assert (g,int.from_bytes(t,"big"))==(s,x)
    start=time.monotonic()
    e,ydata,ybits=gmp_orbit(N+J,chunk)
    print("ORBIT",N,chunk,"full elapsed",time.monotonic()-start,"bits",ybits,"terminal sha256",hashlib.sha256(ydata).hexdigest(),flush=True)
    print("SIGNED_SHA",hashlib.sha256(e[:N]).hexdigest(),flush=True)
    for k in [100,1000,10000,50000,100000,200000,1000000,2000000,5000000,10000000,20000000]:
        if k<=N:print("ODDS",k,e.count(0,0,k),flush=True)
    h=Counter(); longest=(0,0)
    i=0
    for s,g in itertools.groupby(e[:N]):
        L=sum(1 for _ in g)
        if s==0:
            h[L]+=1
            if L>longest[0]:longest=L,i
        else: assert L==1
        i+=L
    print("ZERO_RUNS",sorted(h.items()),"longest",longest,flush=True)
    import numpy as np
    x=np.frombuffer(e,dtype=np.uint8)
    def ints(value, n):
        return int.from_bytes(np.packbits(x[:n]==value,bitorder="little").tobytes(),"little")
    pa,ma=ints(1,N),ints(2,N)
    pb,mb=ints(1,len(e)),ints(2,len(e))
    def lag(d):
        P=pb>>d;M=mb>>d
        return (pa&P).bit_count()+(ma&M).bit_count()-(pa&M).bit_count()-(ma&P).bit_count()
    l=[lag(d) for d in range(1,J+1)]
    Cest=sum(Fraction(k*2**j,N*3**(j+1)) for j,k in enumerate(l))
    assert pa.bit_count()+ma.bit_count()==N-e.count(0,0,N)
    Ctail=(Fraction(2,3)**J*Fraction(3,5)) * Fraction(pa.bit_count()+ma.bit_count(),N)
    p=Fraction(pa.bit_count()+ma.bit_count(),N)
    M=(p+4*Cest)/5
    Mtail=(4*Ctail+Fraction(4,1)*Fraction(9,25)/N)/5
    print("SIGNED_COUNTS",pa.bit_count(),ma.bit_count(),flush=True)
    print("EXACT_CORR_COUNTS",l,flush=True)
    print("C_est",str(Cest),"error",str(Ctail),"decimal",float(Cest),float(Ctail),flush=True)
    print("M_est",str(M),"error",str(Mtail),"decimal",float(M),float(Mtail),flush=True)
    print("DONE",time.monotonic()-start,flush=True)

if __name__=="__main__":
    packet(int(sys.argv[1]) if len(sys.argv)>1 else 10000000,int(sys.argv[2]) if len(sys.argv)>2 else 39)
