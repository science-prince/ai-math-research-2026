#!/usr/bin/env python3
"""Independent original-four-case GMP replay and exact shadow-moment sums."""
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
def replay(n,L=1024):
    u=Mpz();r=Mpz();mulbuf=Mpz(); U=C.byref(u); R=C.byref(r); M=C.byref(mulbuf)
    init(U,2);init(R,0);init(M,0)
    digits=bytearray()
    try:
        muls={}; off=(1,2,3,5); marks=(1,0,2,0)
        while len(digits)<n:
            k=min(n-len(digits),L);mod(R,U,k+1)
            x=int.from_bytes(asbytes(R),"big")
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
        return digits,hashlib.sha256(asbytes(U)).hexdigest(),bit(U,2)
    finally:
        for z in [U,R,M]: clear(z)
def moments(raw,N,L=48):
    d=raw.translate(bytes([0,1,255]+[0]*253))
    def s(i):
        x=d[i]
        return x if x<128 else x-256
    w=3**L;a=2**L
    t=sum(s(i)*2**i*3**(L-1-i) for i in range(L))
    sz=short=SS=allS=sign=0
    prev=None
    for k in range(N+1):
        ek=s(k)
        if ek==0:
            sq=t*t
            if prev is not None:
                z,ds=prev
                sz+=1; allS+=z*z
                if ds==0: short+=1;SS+=sq
                else: sign+=ds*t
            prev=(t,s(k+1))
        t=(3*t-w*ek+a*s(k+L))//2
    p=Fraction(short,sz); h=Fraction(allS,sz*w*w)
    cross=Fraction(sign,sz*w); hs=Fraction(SS,sz*w*w)
    print("RETURNS",sz,"short",short,"long",sz-short,flush=True)
    print("H_even",h,float(h),"conditional round bounds",float(2*Fraction(2,5)*Fraction(3,5)*Fraction(2,3)**L),flush=True)
    print("length_square_cross",hs-p*h,float(hs-p*h),"sign_cross",cross,float(cross),flush=True)
if __name__=="__main__":
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10000000
    start=time.monotonic()
    raw,v,nb=replay(N+49)
    print("SIGNED_SHA",hashlib.sha256(raw[:N]).hexdigest(),"independent elapsed",time.monotonic()-start,flush=True)
    print("ODDS",raw.count(0,0,N), "terminal N+49",nb,v,flush=True)
    moments(raw,N)
    print("DONE",time.monotonic()-start,flush=True)
