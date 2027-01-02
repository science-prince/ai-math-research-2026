#!/usr/bin/env python3
"""Exact direct recurrence audit of the dyadic fronts; no floating arithmetic."""
import hashlib
import sys
N=32_000_000
assert sys.flags.optimize == 0

def predicted(K):
    D,R,T=13,28,8
    for k in range(2,K+1):
        yield k,D,R,T
        v=1<<k
        D=111 if k==2 else 2*v*(D+1)+(k%2==0)
        R=2*v*(R+1)
        T*=2*v

def main():
    a=bytearray(N+1)
    a[1]=a[2]=1
    for i in range(3,N+1):
        x=i-1;y=i-2
        q=x//a[x];p=y//a[y]
        assert 0<q<i and 0<p<i
        z=a[q]+a[p]
        assert 0<z<256
        a[i]=z
    print(f'prefix N={N} sha256={hashlib.sha256(a).hexdigest()}')
    for k,D,R,T in predicted(6):
        v=1<<k
        above=next(i for i in range(1,R+2) if a[i]>v)
        below=next(i for i in range(N,0,-1) if a[i]<v)
        assert below==D and above==R+1
        assert not any(z!=v for z in a[D+1:R+1])
        if k>=3:
            assert a[D-2:D+2]==bytes((v,v-1,v-1,v))
            assert all(a[R+j]==v+(j%3!=0) for j in range(2*v+1))
        else:
            assert a[R:R+4]==bytes((v,v+1,v+1,v))
        print(f'k={k} value={v} T={T} D={D} first_above={R+1} plateau={D+1}..{R} len={R-D}')
        if 3<=k<=5:
            B=2*v*(D-1);E=2*v*(D+1)
            assert all(a[B+j]==2*v-(j%3!=0) for j in range(4*v))
            assert tuple(a[E:E+3]) == (2*v-1,2*v-((k%2)==0),2*v)
    # Local k=7 audit uses only genuine old prefix values around D_6.  New
    # large indices use the proven collar's input domain, not a full scan.
    k,D,R,T=next(row for row in predicted(6) if row[0]==6)
    v=1<<k; B=2*v*(D-1);E=2*v*(D+1)
    for initial in (v,v+1,2*v-1,2*v):
        b={B-2:initial,B-1:initial}
        for i in range(B,E+3):
            b[i]=a[(i-1)//b[i-1]]+a[(i-2)//b[i-2]]
        assert max(i for i in range(B,E+3) if b[i]<2*v)==E+1
    print(f'local_k7 D={E+1} independent_choices=4 old_prefix_only=1')
    # Separately read all first occurrences in the finite audit prefix.
    first={}
    for i,v in enumerate(a):
        if i>0:first.setdefault(v,i)
    assert set(first)==set(range(1,96))
    print(f'exact_prefix_values={min(first)}..{max(first)} last_new={max(first.values())}')
    print('DIRECT_INTEGER_REPLAY_EXIT0')

if __name__=='__main__':
    main()
