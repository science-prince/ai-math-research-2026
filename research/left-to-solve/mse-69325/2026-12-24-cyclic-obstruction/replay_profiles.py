"""Independent incidence replay: generate bounded row compositions; intersect
literal pair sets. No input from the production incidence search."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
def bounded(k,n):
    if k==0:
        if n==0: yield ()
        return
    for a in range(max(0,n-3*(k-1)),min(3,n)+1):
        for r in bounded(k-1,n-a):yield (a,)+r
def pairs(a):return sum(x*(x-1)//2 for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def profiles(mode):
    if mode=="35-seven":
        return {r for r in bounded(7,7) if pairs(r) in (2,3)},[5]*7,6,3
    if mode=="48-fixed":
        return {(1,1,1)+r for r in bounded(5,6) if pairs(r) in (3,4)},[5]*3+[6]*5,9,4
    if mode=="48-short3":
        return {h+r for h in bounded(3,3) for r in bounded(5,6) if pairs(h+r) in (3,4)},[5]*3+[6]*5,9,4
    assert mode.startswith("35")
    heads={(1,1,1)} if mode=="35-fixed" else {(1,a,2-a) for a in range(3)}
    return {h+r for h in heads for r in bounded(4,5) if pairs(h+r)==3},[4]*3+[5]*4,8,3
def normalized(r,mode):
    if mode=="35-seven": return tuple(sorted(r,reverse=True))
    if mode.startswith("48"):return tuple(sorted(r[:3],reverse=True)+sorted(r[3:],reverse=True))
    return (r[0],)+tuple(sorted(r[1:3],reverse=True)+sorted(r[3:],reverse=True))
def compute(mode):
    R,cap,M,H=profiles(mode)
    size=4 if mode in ("35-fixed","35-short2") else 5
    lo=7 if size==4 else M-2
    reldeg={(a,b):dot(a,b) for a in R for b in R}
    successors={a:frozenset(b for b in R if b<=a and lo<=reldeg[a,b]<=M
                            and (size==4 or reldeg[a,b]==M or pairs(a)==pairs(b)==H))
                for a in R}
    @lru_cache(maxsize=None)
    def chain(S,T,d):
        if d==1:
            return ((T,),) if T in S else ()
        def nxt():
            for a in S:
                U=tuple(x-y for x,y in zip(T,a))
                if not all(0<=t<=3*(d-1) for t in U):continue
                for q in chain(S & successors[a],U,d-1): yield (a,)+q
        return tuple(nxt())
    out=set()
    for h in R:
        if h!=normalized(h,mode): continue
        left=tuple(x-y for x,y in zip(cap,h))
        for tail in chain(successors[h],left,size-1):
            mat=(h,)+tail
            if size==4 and any(sum(reldeg[a,b] for j,b in enumerate(mat) if j!=i)!=23 for i,a in enumerate(mat)):continue
            out.add(sum(mat,()))
    return len(R),out
modes={
 "35-fixed":("profiles35-fixed.tsv",0),
 "35-short2":("profiles35-short2.tsv",0),
 "35-seven":("profiles35-seven.tsv",906),
 "48-fixed":("incidence.tsv",10),
 "48-short3":("profiles48.tsv",225),
}
for mode,(path,n) in modes.items():
    count,mat=compute(mode)
    expected=[tuple(map(int,l.split())) for l in Path(path).read_text().splitlines()]
    if mode=="48-fixed":
        expected=[sum(((1,1,1)+row[i:i+5] for i in range(0,25,5)),()) for row in expected]
    assert len(expected)==len(set(expected))==n==len(mat),(mode,n,len(mat))
    assert mat==set(expected),(mode,len(mat^set(expected)))
    print(f"{mode}: {count} rows, {len(mat)} exact matching profiles",flush=True)
