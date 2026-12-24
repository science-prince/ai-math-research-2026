from itertools import permutations
cases = [(1,1,1),(2,1)]
def m(row):return sum(x*(x-1)//2 for x in row)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def isOK(a,b):return 7<=dot(a,b)<=8
def profiles(case):
    heads=[(1,1,1)] if case==(1,1,1) else [(1,0,2),(1,1,1),(1,2,0)]
    tails=[(3,1,1,0),(2,2,1,0)]
    z={h+t for h in heads for r in tails for t in permutations(r) if m(h+t)==3}
    T=sorted({r[:1]+tuple(sorted(r[1:3],reverse=True))+tuple(sorted(r[3:],reverse=True)) for r in z})
    return sorted(z),T
def check(A):
    return all(sum(8-dot(a,b) for j,b in enumerate(A) if i!=j)==1 for i,a in enumerate(A))
def rec(R,A,d):
    if len(A)==3:
        if d in R and d<=A[-1] and all(isOK(b,d) for b in A) and check(A+(d,)):
            yield A+(d,)
        return
    for b in R:
        if b>A[-1] or not all(isOK(a,b) for a in A):continue
        z=tuple(x-y for x,y in zip(d,b))
        if min(z)<0 or max(z)>3*(3-len(A)):continue
        yield from rec(R,A+(b,),z)
for case in cases:
    R,T=profiles(case); cap=(4,4,4,5,5,5,5)
    ans=[]
    for r in T:
        ans+=list(rec(R,(r,),tuple(x-y for x,y in zip(cap,r))))
    fn='profiles35-fixed.tsv' if len(case)==3 else 'profiles35-short2.tsv'
    with open(fn,'w') as f:
        for A in ans: print(*sum(A,()),file=f)
    print(case,len(R),len(T),len(ans),sum(1 for a in ans if all(a[0][g]==1 for g in range(3))))
