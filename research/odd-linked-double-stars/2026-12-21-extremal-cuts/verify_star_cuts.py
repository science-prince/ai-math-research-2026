from itertools import combinations
from collections import Counter

def tree(n,m,p):
    v=tuple(range(2*p+1+n+m))
    return v, [(i,i+1) for i in range(2*p)]+[(0,i) for i in range(2*p+1,2*p+1+n)]+[(2*p,i) for i in range(2*p+1+n,len(v))]

def integer_partitions(s, cap):
    if not s:
        yield ()
    for z in range(min(cap,s),0,-1):
        for tail in integer_partitions(s-z,z):
            yield (z,)+tail

def literal_cluster_embedding(n,m,p,sizes):
    # Label the link path by red component, then check the two leaf quotas.
    # Labels are independent color classes in the complete multipartite blue graph.
    rem=list(sizes)
    def link(i,left,last):
        if i==2*p+1:
            total=sum(rem)
            return total-rem[left]>=n and total-rem[last]>=m and (left!=last or total-rem[left]>=n+m)
        unused_sizes=set()
        for j,r in enumerate(rem):
            if j==last or r==0:
                continue
            if r==sizes[j]:
                if r in unused_sizes:
                    continue
                unused_sizes.add(r)
            rem[j]-=1
            ans=link(i+1,j if i==0 else left,j)
            rem[j]+=1
            if ans:
                return True
        return False
    return link(0,-1,-1)

def internal_edge_profiles(n,m,p,blue_small):
    v, edges=tree(n,m,p)
    profiles=set()
    for k in range(1,p+1):
        for part in combinations(v,k):
            S=set(part)
            if not blue_small and any(x in S and y in S for x,y in edges):
                continue
            left=[(x,y) for x,y in edges if x not in S and y not in S]
            degree=Counter(z for e in left for z in e)
            profiles.add((len(left),max(degree.values(),default=0)))
    return profiles

count=bad=0
for n in range(2,5):
    for m in range(2,n+1):
        for p in range(2,6):
            a=n+m+p; b=p+1; t=a+b
            N=max(2*a-2,a+2*b-2)
            for shapes in integer_partitions(N,t-1):
                actual=literal_cluster_embedding(n,m,p,shapes)
                expect_bad=(shapes==(a-1,a-1) or (shapes[0]==t-1 and N==a+2*b-2))
                assert actual != expect_bad,(n,m,p,shapes)
                count+=1; bad+=expect_bad

giant_tests=0
for n in range(2,5):
    for m in range(2,n+1):
        for p in range(2,6):
            A=n+m+2*p
            for blue_small in (False,True):
                P=internal_edge_profiles(n,m,p,blue_small)
                assert P and min(e for e,d in P)>=2
                assert (2,2) in P # two adjacent edges suffice for all p>=2
                # For both small block extremes, any 2-edge matching suffices for p>=3;
                # even a largest matching cannot work at p=2.
                for q in range(A//2+1):
                    assert any(d<=1 and e<=q for e,d in P)==(p>=3 and q>=2)
                    giant_tests+=1
print('literal cluster cases',count,'extremal cases',bad)
print('exact giant-cut matching checks',giant_tests)
