#!/usr/bin/env python3
"""Independent exact wheel replay. Python stdlib; all operations exact.
Usage: python3 replay.py [n [count|span [floor [minimum-count [minimum-span]]]]]; default all n=0..8 and n=8 span>=2954.
The span mode checks the conjunctive threshold; surviving tuples are Pareto-pruned.
"""
import hashlib, json, math, sys, time
from collections import Counter

def primes(n):
    return [p for p in range(2, n+1) if all(p%q for q in range(2,math.isqrt(p)+1))]

def runs(m,d):
    # Forward dilation by 0,...,d-1 via successive doublings.
    # We leave the first d-1 positions past an occupied point filled.
    expanded=m
    k=1
    while 2*k<=d:
        expanded |= expanded<<k
        k *= 2
    if k<d:
        expanded |= expanded<<(d-k)
    while expanded:
        low=(expanded & -expanded).bit_length()-1
        a=expanded>>low
        w=(a^(a+1)).bit_length()-1
        cur=((a & -a) << low) if w==1 else (((1<<w)-1)<<low)
        yield m & cur
        expanded ^= cur

def lowbit(m):
    return (m & -m).bit_length()-1

def encode(m):
    x0=lowbit(m); digits=[]
    m^=1<<x0
    while m:
        x=lowbit(m); g=x-x0; assert g%2==0
        digits.append(chr(96+g//2)); x0=x; m^=1<<x
    return "".join(digits)

def check(w, n):
    A=[0]
    for c in w:
        gap=ord(c)-96
        assert 1<=gap<=n
        A.append(A[-1]+2*gap)
    assert all(len({x%p for x in A})<p for p in primes(len(A)))
    return len(A),A[-1]

def census(n, mode='count', floor=1, min_count=1, min_span=0):
    if not n:
        return {"n":0,"best":1,"count":1,"classes":1,"spans":{0:1},
                "sha256":hashlib.sha256(b"\n").hexdigest(), "cuts":0}
    g=2*n
    base=[2,3,5,7,11,13,17]  # independent full integer wheel and larger base
    M=math.prod(base)
    w=[x for x in range(M) if math.gcd(x,M)==1]
    N=len(w)
    cuts=[i for i in range(N) if (w[i+1] if i+1<N else M+w[0])-w[i]>g]
    assert cuts
    double=w+[x+M for x in w]
    S=[double[i+1:j+1] for i,j in zip(cuts,cuts[1:]+[cuts[0]+N])]
    all_primes=[p for p in primes(max(map(len,S))) if p>base[-1]]
    best=floor
    shapes=set()
    cells={}
    nodes=Counter()
    hits=0
    t0=time.monotonic()
    for A in sorted(S, key=(len if mode=='count' else lambda a:a[-1]-a[0]), reverse=True):
        if mode=='count' and (len(A)<best or A[-1]-A[0]<min_span):continue
        if mode=='span' and (A[-1]-A[0]<floor or len(A)<min_count):continue
        limit=A[-1]-A[0]
        # Residue bit mask independent of the filtering/splitting algorithm.
        masks={p:[(((1<<(p*((limit-r)//p+1)))-1)//((1<<p)-1))<<r
                  if r<=limit else 0 for r in range(p)]
               for p in all_primes if p<=len(A)}
        def visit(cur,j):
            nonlocal best,hits
            k=cur.bit_count()
            span=cur.bit_length()-1-lowbit(cur)
            if mode=='count' and (k<best or span<min_span):return
            if mode=='span' and (span<floor or k<min_count):return
            nodes[j]+=1
            while j<len(all_primes) and all_primes[j]<=k:
                p=all_primes[j]
                row=masks[p]
                if all(cur & z for z in row):
                    if mode=='count' and k==best:return
                    for z in reversed(row):
                        next_=cur & ~z
                        if mode=='count' and (next_.bit_count()<best or next_.bit_length()-1-lowbit(next_)<min_span):continue
                        if mode=='span' and (next_.bit_count()<min_count or next_.bit_length()-1-lowbit(next_)<floor):continue
                        for b in runs(next_,g):
                            assert b
                            visit(b,j+1)
                    return
                j+=1
            hits+=1
            if mode=='count':
                if k>best:best=k; shapes.clear()
                shapes.add(encode(cur))
            else:
                if any(c>=k and d>=span and (c,d)!=(k,span) for c,d in cells):return
                for cd in list(cells):
                    if k>=cd[0] and span>=cd[1] and cd!=(k,span):del cells[cd]
                cells.setdefault((k,span),set()).add(encode(cur))
        visit(sum(1<<(x-A[0]) for x in A),0)
    def digest(words):
        return hashlib.sha256(("\n".join(sorted(words))+"\n").encode()).hexdigest()
    def stats(words):
        return len(words),len({min(s,s[::-1]) for s in words}),digest(words)
    meta={"n":n,"mode":mode,"floor":floor,"min_count":min_count,"min_span":min_span,"cuts":len(cuts),"elapsed":round(time.monotonic()-t0,4),"nodes":sum(nodes.values()),"hits":hits}
    if mode=='count':
        assert shapes
        checks=[check(s,n) for s in shapes]
        assert all(k==best for k,span in checks)
        C,R,H=stats(shapes)
        return dict(meta,best=best,count=C,classes=R,spans=dict(sorted(Counter(span for k,span in checks).items())),sha256=H)
    out=[]
    for (k,d),words in sorted(cells.items(),reverse=True):
        assert all(check(s,n)==(k,d) for s in words)
        C,R,H=stats(words)
        out.append(dict(cardinality=k,span=d,count=C,classes=R,sha256=H,witness=min(words)))
    return dict(meta,front=out)

def fixtures():
    import random
    rng=random.Random(399821)
    for d in range(1,18):
        for _ in range(400):
            P=sorted(rng.sample(range(175),rng.randint(1,55)))
            expected=[0]
            for i,x in enumerate(P):
                if i and x-P[i-1]>d:expected.append(0)
                expected[-1] |= 1<<x
            assert list(runs(sum(1<<x for x in P),d)) == expected
    print("dilation split fixture matches: 6800",flush=True)

if __name__=='__main__':
    fixtures()
    if len(sys.argv)>1:
        print(json.dumps(census(int(sys.argv[1]),*(sys.argv[2:3]),*(map(int,sys.argv[3:6])))),flush=True)
    else:
        known=[1,2,6,19,41,75,165,253,391]
        for n,b in enumerate(known):
            r=census(n,'count',b)
            assert r['best']==b
            print(json.dumps(r),flush=True)
        r=census(8,'count',382,1,2954)
        assert (r['best'],r['count'],r['classes'],r['spans']) == (382,18,9,{2958:18})
        print(json.dumps(r),flush=True)
