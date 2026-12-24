from collections import Counter
from hashlib import sha256
from time import monotonic
pairs=[(0,7),(0,8),(1,2),(1,7),(1,8),(2,5),(2,6),(2,7),(3,8),(4,7),(5,7),(5,8),(6,8),(7,8)]
MAXRUN=16
def digits_clean(w,D):
    while w:
        w,r=divmod(w,10)
        if r in D:return False
    return True
def dfs(D):
    counts=Counter()
    qualified=set()
    calls=0
    def run(u,p,k,d,run_count):
        nonlocal calls
        x=9*u-p*d
        c2,c3=x*x,x*x*x
        # Modulo 10, the inverses of 81 and 729 are 1 and 9.
        for _ in range(k):
            a,b=c2%10,9*c3%10
            c2,c3=(c2-81*a)//10,(c3-729*b)//10
        seen=set()
        while True:
            if (c2,c3) in seen: raise RuntimeError((D,u,k,d,'cycle'))
            seen.add((c2,c3))
            a,b=c2%10,9*c3%10
            calls+=1
            if a in D or b in D:return
            c2,c3=(c2-81*a)//10,(c3-729*b)//10
            v=u+p*d
            k+=1
            if run_count>=2 and d!=0 and digits_clean(v*v,D) and digits_clean(v*v*v,D):
                qualified.add(v)
            counts[k]+=1
            p*=10
            u=v
            if run_count<MAXRUN:
                run(u,p,k,D[0]+D[1]-d,run_count+1)
    for d in D:run(0,1,0,d,1)
    assert counts
    k=max(counts)+1
    digest=sha256()
    for depth in range(1,k+1): digest.update(str((depth,counts[depth])).encode())
    return k, sum(counts.values()),calls,max(counts.values()),sorted(qualified),digest.hexdigest()
t=monotonic()
for D in pairs:print(D,*dfs(D),flush=True)
print('elapsed',monotonic()-t)
