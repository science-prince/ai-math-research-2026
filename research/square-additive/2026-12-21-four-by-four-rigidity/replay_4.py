# R25 specialization of our previously archived R16 exact verifier.
"""Exact AP4-free rectangle certificate: two finite traversals, no floating point."""
from functools import lru_cache
from itertools import combinations
from math import gcd

def lohi(m,n,i,k):
    a,b=divmod(i,n)
    return a+b,k-(m+n-1-a-b)

def problem(m,n,k):
    dim=m+n-2
    total=m*n
    W=[tuple(int(t<i) for t in range(m-1))+tuple(int(t<j) for t in range(n-1))
       for i in range(m) for j in range(n)]
    head=(None,)*dim
    @lru_cache(None)
    def difference(i,j):
        return tuple(x-y for x,y in zip(W[i],W[j]))
    @lru_cache(None)
    def second(i,j,k):
        return tuple(x-2*y+z for x,y,z in zip(W[i],W[j],W[k]))
    @lru_cache(262144)
    def reduce(B,a):
        for c in range(dim):
            if not a[c]:
                continue
            b=B[c]
            if b is None:
                if a[c]<0:
                    a=tuple(-z for z in a)
                return c,a
            g=gcd(a[c],b[c])
            s,t=b[c]//g,a[c]//g
            a=tuple(x*s-y*t for x,y in zip(a,b))
            g=gcd(*a)
            if g>1:
                a=tuple(x//g for x in a)
        return dim,a
    def add(B,a):
        c,a=reduce(B,a)
        if c==dim:
            return B
        if all(x>=0 for x in a):
            return None
        return B[:c]+(a,)+B[c+1:]
    def vanishes(B,a):
        return reduce(B,a)[0]==dim
    def proper(B,R):
        for a,b in combinations(R,2):
            if vanishes(B,difference(a,b)):
                return False
        for i,j,l in combinations(range(len(R)),3):
            a,b,c=R[i],R[j],R[l]
            if not vanishes(B,second(a,b,c)):
                continue
            if any(vanishes(B,second(b,c,d)) for d in R[l+1:]):
                return False
        return True

    def do(layout):
        steps=[0]*(max(k,total)+1)
        terminals=0
        def completed(B):
            nonlocal terminals
            terminals+=1
            for i in range(3):
                assert vanishes(B,tuple(int(j==i)-int(j==i+3) for j in range(dim)))
            if sum(b is not None for b in B)==4:
                assert vanishes(B,(1,0,-1,0,0,0))
            else:
                assert sum(b is not None for b in B)==3

            if (m,n,k)==(4,4,9):
                for i in range(3):
                    assert vanishes(B,tuple(int(j==i)-int(j==i+3) for j in range(dim)))
                assert vanishes(B,(1,0,-1,0,0,0))
        if layout=="ranks":
            C=[-1]*k
            A=[-1]*total
            def visit(i,B):
                steps[i]+=1
                if i==total:
                    completed(B)
                    return
                a,b=divmod(i,n)
                low,high=lohi(m,n,i,k)
                if a:
                    low=max(low,A[i-n]+1)
                if b:
                    low=max(low,A[i-1]+1)
                if i==0:
                    high=0
                if i==total-1:
                    low=k-1
                for j in range(low,high+1):
                    A[i]=j
                    x=C[j]
                    if x<0:
                        C[j]=i
                        if proper(B,[t for t in C if t>=0]):
                            visit(i+1,B)
                        C[j]=-1
                    else:
                        E=add(B,difference(i,x))
                        if E is not None and (B==E or proper(E,[t for t in C if t>=0])):
                            visit(i+1,E)
                A[i]=-1
            visit(0,head)
        else:
            full=(1<<total)-1
            ready=[(((1<<(i-n)) if i>=n else 0)|((1<<(i-1)) if i%n else 0))
                   for i in range(total)]
            def visit(mask,B,R):
                d=len(R)
                steps[d]+=1
                if mask==full:
                    completed(B)
                    return
                if d==k:
                    return
                frontier=[]
                force=0
                for q in range(total):
                    if (mask>>q)&1:
                        continue
                    _,top=lohi(m,n,q,k)
                    if d>top:
                        return
                    if ready[q]&mask==ready[q]:
                        frontier.append(q)
                        if d==top:
                            force|=1<<q
                pool=sum(1<<q for q in frontier)
                S=pool
                while S:
                    if S&force==force:
                        Q=[q for q in frontier if (S>>q)&1]
                        E=B
                        for q in Q[1:]:
                            E=add(E,difference(q,Q[0]))
                            if E is None:
                                break
                        if E is not None and proper(E,R+[Q[0]]):
                            visit(mask|S,E,R+[Q[0]])
                    S=(S-1)&pool
            visit(0,head,[])
        print(layout,(m,n,k),"terminals",terminals,"visits",sum(steps),flush=True)
        return terminals
    a,b=do("ranks"),do("frontier")
    return a,b


assert problem(4,4,11)==(252,16)
check = lambda a,b:{x+y for x in a for y in b}
for a,b,k in [([0,1,10,11],[0,1,10,11],9),([0,1,4,13],[0,1,4,13],10),([0,1,3,4],[0,3,15,18],12)]:
 T=check(a,b); assert len(T)==k and not any(2*y-x in T and 3*y-2*x in T for x in T for y in T if x<y)
print('Root exact dual traversal/witness replay verified.')
