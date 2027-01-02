#!/usr/bin/env python3
"""Independent integer expansion of the wide strip before any larger value."""
from hashlib import sha256
R={1:6,2:28}; W={2:7}
for k in range(3,7):
    R[k]=(1<<k)*(R[k-1]+1)
    W[k]=R[k-1]+1
N=R[6]+W[6]
a=bytearray(N+1)
a[1]=a[2]=1
for i in range(3,N+1):
    a[i]=a[(i-1)//a[i-1]]+a[(i-2)//a[i-2]]
print(f'N={N} direct_sha256={sha256(a).hexdigest()}')
old=[0,1,1,0,1,1,0,1] # values [a(R_2+s)-4] for s=0,...,7.
assert [a[R[2]+s]-4 for s in range(8)]==old
passed=len(old)
print('direct k=2 v=4 W=7 high=5')
for k in range(3,7):
    v=1<<k
    word=[0]
    last2=last1=0
    for i in range(W[k]):
        h=(not last1 and not last2) and old[1+i//v]
        last2,last1=last1,h
        word.append(int(last1 or last2))
    assert word==[a[R[k]+s]-v for s in range(W[k]+1)]
    for s in range(1,len(word)):
        if word[s] and not word[s-1] and s+1<len(word):
            assert word[s+1] and (s+2==len(word) or not word[s+2])
    print(f'direct k={k} v={v} W={W[k]} high={sum(word)}')
    passed+=len(word)
    old=word
print(f'direct_rank_queries={passed}')
print('INDEPENDENT_FORCED_WORD_REPLAY_EXIT0')
