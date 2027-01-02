#!/usr/bin/env python3
"""Independently compare exact suffix rank from tag segments with direct terms."""
D={2:13,3:111};E={3:112};S={3:10}
for k in range(4,7):
    v=1<<k
    E[k]=v*(D[k-1]+1);D[k]=E[k]+(k%2)
    S[k]=D[k-1]+1-2*v-4
a=bytearray(D[6]+1);a[1]=a[2]=1
for n in range(3,len(a)):
    a[n]=a[(n-1)//a[n-1]]+a[(n-2)//a[n-2]]
old=[0];passed=0
for k in range(3,7):
    v=1<<k;results=[0];n=D[k]
    if k>=4:
        # Expand a full tag stream from one full old-input block before
        # the largest possible active run intersecting the safe suffix.
        D0=D[k-1];E0=E[k];A=(v-1)*(D0+1)
        tag={}
        tag[A]=v//2-a[A//a[A]]
        tag[A+1]=v//2-a[(A+1)//a[A+1]]
        for i in range(A+2,E0+1):
            g=(i<E0 and a[i//v]==v//2-1)
            tag[i]=int(g and not(tag[i-1] or tag[i-2]))
            if i<E0:
                assert tag[i]==v//2-a[i//a[i]]
        def segments(s):
            a0=E0-s
            total=0
            for j in range(s):
                total+=tag[a0+j]
            return total
        def fast(s):
            q,r=divmod(s,v);c=old[q]
            b=(old[q+1]-c) if r else 0
            t=v*(c%2)+r*b
            ceil3=lambda x:(x+2)//3
            complete=(c//2)*ceil3(2*v)
            return complete+ceil3(2*v)-ceil3(2*v-t)
    for s in range(1,S[k]+1):
        results.append(results[-1]+int(a[n-s+1]==v-1))
        if k>=4 and (s<80 or s%103==0 or s==S[k]):
             f=fast(s)
             assert f==segments(s)
             tail=tag[E0-s-1] if k%2==0 else -tag[E0-s]
             assert 2*f+tail==results[-1]
    print(f'direct k={k} safe={S[k]} low={results[-1]}')
    passed+=len(results);old=results
print(f'all_direct_ranks={passed}')
print('DIRECT_AND_TAG_SEGMENT_EXIT0')
