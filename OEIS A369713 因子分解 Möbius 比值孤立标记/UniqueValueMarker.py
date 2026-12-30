# Unique numeric marker criterion diagnostics, exact integers (no labelled multiplicity).
from functools import lru_cache
from collections import Counter
from math import prod,factorial
import json,hashlib
@lru_cache(None)
def coars(x):
    if len(x)==1:return frozenset([x])
    u={x}
    for i,a in enumerate(x):
        for j in range(i+1,len(x)):
            b=x[j]
            y=tuple(sorted(x[:i]+x[i+1:j]+x[j+1:]+(a+b,)))
            u.update(coars(y))
    return frozenset(u)
@lru_cache(None)
def mu(x):
    return 1 if len(x)==1 else -sum(mu(y) for y in coars(x) if y!=x)
def parts(n,m=1):
    if not n:yield ()
    for a in range(m,n+1):
        for b in parts(n-a,a):yield (a,)+b
def Sums(x):
    R={0}
    for a in x:R|={a+b for b in R}
    return R
def eligible(W,i):
    w=W[i];S=W[:i]+W[i+1:];U=coars(S) if S else frozenset([()])
    for y in coars(W):
        marks=[]
        for z in set(y):
            if z<w:continue
            t=list(y);t.remove(z)
            if z>w:t.append(z-w)
            if tuple(sorted(t)) in U:marks.append(z)
        if len(marks)!=1:return False
    return True
new=[];more=[];count=[0]*8; sum_new=0; sum_beyond=0;h=hashlib.sha256()
# N<=20 only, to keep shared RAM bounded.
for N in range(2,21):
    for W in parts(N):
        count[0]+=1
        vals=[];iso=False;simple=False
        for i,w in enumerate(W):
            if i and w==W[i-1]:continue
            S=W[:i]+W[i+1:];R=Sums(S);C=R & {w+x for x in R}
            if not C:iso=True
            if len(C)<=1:simple=True
            if eligible(W,i):
                v=(-1)**(len(W)-1)*factorial(len(S))
                den=prod(factorial(m) for m in Counter(S).values());assert v%den==0
                assert mu(W)==v//den,(W,w,mu(W),v//den)
                vals.append((w,sorted(C)))
        if vals:
            count[1]+=1
            if not iso:
                count[2]+=1; sum_new+=abs(mu(W))
                if len(W)-max(Counter(W).values())>=3:
                    count[6]+=1; sum_beyond+=abs(mu(W))
                if simple:count[3]+=1
                else:count[4]+=1
                if len(W)-max(Counter(W).values())>=3 and N-2*max(W)>=4:
                    count[5]+=1;count[7]+=abs(mu(W));new.append((W,mu(W),vals))
                if not simple:more.append((W,mu(W),vals))
        h.update((json.dumps([N,W,vals],separators=(',',':'))+'\n').encode())
print('COUNTS',count,'NEW_ABS_SUM',sum_new,'BEYOND_OLD_ABS_SUM',sum_beyond,'DIGEST',h.hexdigest())
print('OUTSIDE_PRIOR',len(new),'EXAMPLES',new[:20])
print('BEYOND_SINGLETON_CRITERION',len(more),'EXAMPLES',more[:20])

for k in range(4,10):
    t=2; bs=[t*4**i for i in range(k-1)]; z=sum(bs)-2*bs[1]; W=tuple(sorted(bs+[z])); N=sum(W); assert all(eligible(W,i) for i in range(len(W)))
    assert mu(W)==(-1)**(k-1)*factorial(k-1)
    print('PRIMITIVE',k,W,N,len(coars(W)),mu(W))
for L in (6,7,10,30,100):
    W=(1,1,3,L,L+1); assert eligible(W,2) and mu(W)==12
    print('ROOT_FAMILY',L,len(coars(W)),mu(W))
