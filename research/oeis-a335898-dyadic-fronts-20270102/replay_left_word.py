#!/usr/bin/env python3
"""Direct recurrence and independent forward expansion of the terminal left word."""
from hashlib import sha256
D={2:13,3:111}
for k in range(4,7):
    D[k]=(1<<k)*(D[k-1]+1)+(k%2==1)
N=D[6]+3
a=bytearray(N+1);a[1]=a[2]=1
for n in range(3,N+1):
    a[n]=a[(n-1)//a[n-1]]+a[(n-2)//a[n-2]]
print(f'N={N} sha256={sha256(a).hexdigest()}')
old=[]
passed=0
for k in range(3,7):
    v=1<<k;w=v//2;P=D[k-1];E=v*(P+1);A=(v-1)*(P+1);W=P+1
    if k>=4:
        x=w-a[A//a[A]];y=w-a[(A+1)//a[A+1]]
        assert x in (0,1) and y in (0,1)
        for i in range(A+2,E+3):
            assert a[i]==v-x-y
            if i<E:
                g=old[P-i//v]
                t=g and not (x or y)
            else:
                t=0
            x,y=y,int(t)
    cur=[v-a[D[k]-t] for t in range(W-4)]
    assert all(x in (0,1) for x in cur)
    if k>=4:
        assert all(x==(i%3!=2) for i,x in enumerate(cur[:v]))
    old=cur
    print(f'k={k} v={v} S={len(cur)} low={sum(cur)} D={D[k]}')
    passed+=len(cur)
print(f'exact_backward_prefixes={passed}')
print('INDEPENDENT_LEFT_WORD_REPLAY_EXIT0')
