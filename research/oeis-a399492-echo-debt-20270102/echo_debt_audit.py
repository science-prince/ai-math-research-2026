#!/usr/bin/env python3
"""Direct monotone two-pointer recurrence, then exact block/rank/weight checks."""
from collections import Counter,defaultdict
from hashlib import sha256
from math import isqrt

NMAX=4800

def direct(n):
    a=[0,1]
    while len(a)<=n:
        d=a[-1]-a[-2]
        left=0; hits=0
        for right in range(1,len(a)):
            v=a[right]-d
            while a[left]<v:
                left+=1
            hits+=a[left]==v
        a.append(a[-1]+1+hits)
    return [a[j+1]-a[j] for j in range(n)]

def walk_debt(g):
    f,p,last=Counter(),Counter(),{}
    for a,b in zip(g,g[1:]):
        f[a]+=1
        assert b>=1+f[a]+p[a] and b>last.get(a,0)
        p[a+b]+=1;last[a]=b

def proof_audit(g,t):
    E=list(zip(g,g[1:]));U=set(E)
    assert len(U)==len(E)
    s=t//15; y=s-3; m=(2*t)//15; l=s-2; q=(3*t)//10+1
    I=set(range((t+14)//15,(3*t)//10+1))
    assert min(I)>y>0 and m-y>=l>0
    T=(2*t)//3
    M=T*(T-1)//2-sum(a+b<=T for a,b in U)
    assert 2*M>=l*y
    rank=Counter();early=set();end=-1
    for i,(a,b) in enumerate(E):
        rank[a]+=1
        if a in I and rank[a]==q:
            early.add(a)
            if len(early)==m:
                end=i+1;break
    sizes=Counter(a for a,_ in E)
    late=sorted(a for a in I-early if sizes[a]>=q)[:l]
    if len(early)!=m or len(late)!=l:
        inactive=set(a for a in I if sizes[a]<q)
        assert len(inactive)>=len(I)-m-l+1
        assert sum((a,b) not in U for a in inactive for b in range(1,q+y+1))>=l*y//2
        return 0
    prefix=set(E[:end])
    F=Counter(a for a,_ in prefix);A=Counter(b for _,b in prefix)
    ME=sum((a,b) not in U for a in early for b in range(1,T-a+1))
    ML=sum((a,b) not in U for a in late for b in range(1,T-a+1))
    assert ME+ML<=M
    bad=set(x for x in range(1,max(I)+1) if sum((a,x) not in U for a in early)>=m-y)
    assert len(bad)*(m-y)<=ME
    charge=0
    for d in late:
        hits=0
        out=[b for a,b in E if a==d]
        for j in range(1,y+1):
            x=d-j
            if x in bad:
                continue
            assert A[x]>=y+1 and F[x]>=y
            if (x,j) in U:
                assert (x,j) in prefix
                hits+=1
        assert out[q-1]>=q+1+hits
        charge+=hits
    assert charge>=l*(y-len(bad))-M and ML>=charge
    return 1

def synthetic(t):
    out=[]
    c=0
    for d in range((t+14)//15,(3*t)//10+1):
        for j in range((3*t)//10+3):
            c+=1
            out += [d,1000+3*t*c]
    out += [2]
    return out

def main():
    g=direct(NMAX)
    walk_debt(g)
    print('n='+str(len(g))+' sha256='+sha256(','.join(map(str,g)).encode()).hexdigest())
    checked=0; branches=[0,0]
    for m in (1792,2000,2207,2500,3210,4000,4500):
        t=isqrt(225*m//112)
        for r in range(0,len(g)-m,137):
            h=g[r:r+m+1];S=sum(h)
            branches[proof_audit(h,t)]+=1
            assert 7*(64*S+5*m)**2>=6400*m**3
            checked+=1
    for t in (60,61,89,90,113,149,150,151,239):
        h=synthetic(t);walk_debt(h)
        assert proof_audit(h,t)==1
    print(f'actual_local_blocks={checked} shortage_branch={branches[0]} cut_branch={branches[1]} synthetic_cut_blocks=9')
    print('DIRECT_ECHO_AND_BLOCK_THEOREM_EXIT0')

if __name__=='__main__':
    main()
