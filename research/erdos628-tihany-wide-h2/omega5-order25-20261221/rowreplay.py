#!/usr/bin/env python3
"""Independent Erdős 628 degree/profile replay.
Uses exact signed-int16 arrays for batches and row-first ownership, not the C++ orientation loop.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import sys
import numpy as np

J = tuple(range(5))
P = tuple(combinations(J,2))
S = tuple(combinations(J,3))
m = lambda v: sum(1<<i for i in v)
PD = tuple(map(m,P))
HD = tuple(map(m,S)) + tuple(map(m,combinations(J,4))) + (31,)
DS = (1,2,4,8,16) + PD + HD
LOWCOL = tuple(range(25))
BT = tuple((i,j) for i in J for j in J if i!=j)
SPi = tuple((s,i) for s in S for i in s)
R = tuple(tuple((j,k) for j,k in P if i not in (j,k)) for i in J)
COVER = tuple(tuple(sum(1<<r for r,e in enumerate(R[i]) if d&m(e)==0) for d in range(32)) for i in J)
# The feature order is all anti counts, low anti counts, pair-seeing
# counts, low pair-seeing counts, and then triple-subset counts.
FEATURE = []
for low in (False,True):
 for i in J: FEATURE.append(tuple(int(bool(d>>i&1) and (not low or d.bit_count()<=3)) for d in DS))
for low in (False,True):
 for i,j in BT:
  FEATURE.append(tuple(int(bool(d>>i&1) and not d>>j&1 and (not low or d.bit_count()<=3)) for d in DS))
for s,i in SPi:
 FEATURE.append(tuple(int(bool(d>>i&1) and d&m(s)==d) for d in DS))
F=np.asarray(FEATURE,dtype=np.int16).T
PIX=tuple(tuple(a for a,p in enumerate(P) if i in p) for i in J)
HIX=tuple(tuple(a for a,d in enumerate(HD) if d>>i&1) for i in J)

def compositions(size,total):
    if size==1:
        yield (total,); return
    for j in range(total+1):
        for tail in compositions(size-1,total-j):
            yield (j,)+tail

def bounded_compositions(size,total):
    if not size:
        yield (); return
    for j in range(total+1):
        for tail in bounded_compositions(size-1,total-j):
            yield (j,)+tail

@lru_cache(maxsize=12)
def batch(k):
    # Build small vectors by adding one to the last chosen bin, in nondecreasing bin order.
    # Every vector is generated exactly once, independently of the C++ recursion.
    count=__import__('math').comb(k+15,15)
    v=np.zeros((count,16),dtype=np.int16)
    if k:
        # Direct index tuples are simpler and avoid a recursive per-profile mask generator.
        for row,t in enumerate(combinations_with_replacement(range(16),k)):
            for r in t: v[row,r]+=1
    return v, v@F[15:,:]

@lru_cache(maxsize=200000)
def covers(i,x,pool_types):
    masks = tuple(sorted(COVER[i][d] for d in pool_types))
    if len(masks)<3*x: return False
    @lru_cache(None)
    def pack(current,need):
        if not current: return True
        a, *tail=current
        for r,s in combinations(range(len(tail)),2):
            if ((a|tail[r]|tail[s])&need)!=need: continue
            rem=tuple(t for j,t in enumerate(tail) if j!=r and j!=s)
            if pack(rem,need):return True
        return False
    # Choose exclusively owned vertices, not the shared subset; unpack grouping using immutable tuples.
    for ownership in combinations(range(len(masks)),3*x):
        selected=frozenset(ownership)
        shared=0
        for j,obs in enumerate(masks):
            if j not in selected: shared|=obs
        if pack(tuple(masks[j] for j in ownership),63^shared): return True
    return False

@lru_cache(maxsize=100000)
def options(i,x,pair_caps,hi_caps,other_active):
    high=tuple(d for v,d in zip(hi_caps,(HD[h] for h in HIX[i])) for _ in range(v))
    pix=PIX[i]
    choices=tuple(range(t+1) if a else (t,) for t,a in zip(pair_caps,other_active))
    good=[]
    for row in product(*choices):
        if len(high)+sum(row)<3*x:continue
        if any(all(prev<=cur for prev,cur in zip(previous,row)) for previous in good):continue
        all_masks=tuple(sorted(high+tuple(d for v,d in zip(row,(PD[p] for p in pix)) for _ in range(v))))
        if covers(i,x,all_masks):
            good.append(row)
    return tuple(good)

def feasible(x,pairs,high):
    rows=[]
    for i,xi in enumerate(x):
        if not xi:continue
        pix=PIX[i]
        alternates=options(i,xi,tuple(pairs[p] for p in pix),
                    tuple(high[h] for h in HIX[i]),
                    tuple(bool(x[j if i==k else k]) for k,j in (P[p] for p in pix)))
        if not alternates:return False
        rows.append((pix,alternates))
    rows.sort(key=lambda v:len(v[1]))
    def match(left,pos):
        if pos==len(rows):return True
        pix, alternatives=rows[pos]
        for row in alternatives:
            if any(left[k]<r for k,r in zip(pix,row)):continue
            nxt=list(left)
            for k,r in zip(pix,row):nxt[k]-=r
            if match(tuple(nxt),pos+1):return True
        return False
    return match(pairs,0)

def run(n,all_profiles=False):
    stats=[0,0,0,0]; solutions=[]
    for x in combinations_with_replacement(range(max(0,(n-12)//4)+1),5):
        if n<12:continue
        p0=tuple(max(0,3-x[i]-x[j]) for i,j in P)
        free=n-5-sum(p0)-sum(x)
        if free<0: continue
        for surplus in bounded_compositions(10,free):
            p=tuple(a+b for a,b in zip(surplus,p0))
            t0=tuple(max(0,5-sum(x[i] for i in s)-sum(p[j] for j,e in enumerate(P) if set(e)<=set(s))) for s in S)
            rest=free-sum(surplus)-sum(t0)
            if rest<0:continue
            baseline=x+p+t0+(0,)*6
            f=np.asarray(baseline,dtype=np.int16)@F
            if any(a>n-12 for a in f[:5]):continue
            # Separate capacity of every row, and global capacity with pair ownership.
            if any(x[i] and (f[i]-x[i]+rest<3*x[i]) for i in J):continue
            cap=sum(a for a,(i,j) in zip(p,P) if x[i] or x[j])+sum(t*sum(x[i]>0 for i in s) for t,s in zip(t0,S))
            if cap+sum(a>0 for a in x)*rest<3*sum(x):continue
            extra, exf=batch(rest)
            ff=exf+f
            stats[0]+=len(ff)
            gate=np.all((ff[:,:5] <= n-12) & (ff[:,:5] >= 4*np.asarray(x)),axis=1)
            gate &= np.all((ff[:,5:10] == 0) | (ff[:,:5] >= 4),axis=1)
            gate &= np.all((ff[:,30:50] == 0) | (ff[:,10:30] >= 3),axis=1)
            gate &= np.all(ff[:,50:] != 1,axis=1)
            inds=np.flatnonzero(gate)
            stats[1]+=len(inds)
            for j in inds:
                h=tuple(map(int,extra[j]+np.asarray(t0+(0,)*6)))
                if feasible(x,p,h):
                    stats[2]+=1; solutions.append(x+p+h)
    return stats,solutions

if __name__=="__main__":
    for n in map(int,sys.argv[1:]):
        result,sols = run(n)
        print(n,result[:3],flush=True)
        for s in sols:
            print(dict((d,v) for d,v in zip(DS,s) if v),flush=True)

