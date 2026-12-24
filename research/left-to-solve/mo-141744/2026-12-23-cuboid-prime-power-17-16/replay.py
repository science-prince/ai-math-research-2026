#!/usr/bin/env python3
"""Exact independent finite replay of the new arithmetical inequalities.

These are finite checks of normalized short-gap data and size inequalities,
not an enumeration of cuboids and not the proof of the universal result.
"""
from math import isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def vp(n, p):
    assert n > 0 and p > 1
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def divisors(n):
    low, high = [], []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            low.append(d)
            if n // d != d:
                high.append(n // d)
    return low + high[::-1]

def check():
    mod = 0
    for x in range(1, 16, 2):
        for y in range(1, 16, 2):
            k = x*y % 8
            if k in (3,5):
                assert (x*x-y*y) % 16 == 8
                mod += 1
            if x*y % 4 == 1:
                assert (x+y)%4 == 2
                mod += 1
    ctr = Counter()
    odd_ctr = 0
    for q in range(3, 602, 2):
        for x in divisors(q*q):
            for y in divisors(q*q//x):
                if not y<x or x*x>=2*y*y:
                    continue
                m = q*q//(x*y)
                assert x*y*m==q*q and m%2==1
                d = x*x-y*y
                H = 2**(vp(d, 2)//2)
                assert d%(H*H)==0
                if m==1:
                    assert (x+y)%4==2
                    assert 2*(x-y)%(H*H)==0
                    assert 4*H**4<=4*(2*(x-y))**2<4*x*y
                    ctr["m=1"]+=1
                elif m in (3,5):
                    assert d%16==8 and H<=2
                    ctr[f"m={m}"]+=1
                else:
                    assert m>=7
                    assert 4*H**4<68*x*y and 7*x*y<=q*q
                    ctr["m>=7"]+=1
                assert 4*q**4*H**4<16*q**6
    for x in range(2,451):
        for y in range(isqrt(x*x//2)+1,x):
            if x*x>=2*y*y:
                continue
            for p in (3,5,7,11,13):
                if y%p==0:
                    continue
                H=p**(vp(x*x-y*y,p)//2)
                assert (x+y)%(H*H)==0 or (x-y)%(H*H)==0
                assert 4*H**4 <= 4*(x+y)**2 < 17*x*y
                odd_ctr+=1
    scales=0
    for b in range(3,131):
        for c in range(2,b):
            for z in range(isqrt(c*c//2)+1,c):
                if c*c>=2*z*z:
                    continue
                L=c*c-z*z
                assert 0<L and 2*L<c*c<b*b
                for u in (1,2,5):
                    assert 2*(b*b+L)*u*u<3*(b*u)**2
                    scales+=1
    assert 4*16**2>864
    print(f"modular residue assertions (counting both branches): {mod}")
    print("short even normalized divisor data:", dict(sorted(ctr.items())))
    print(f"short odd prime fixtures: {odd_ctr}")
    print(f"long/diagonal strict scale fixtures: {scales}")
    print("final squared scale contradiction: 4*16^2 > 864")

if __name__=="__main__":
    check()
