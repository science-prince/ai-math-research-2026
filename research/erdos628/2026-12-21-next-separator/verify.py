from functools import lru_cache
from itertools import combinations,product

@lru_cache(None)
def starcost(p,n2,n3):
    factors=[2]*n2+[3]*n3
    best=[0]+[None]*p
    for f in factors:
        new=[None]*(p+1)
        for u,c in enumerate(best):
            if c is None:continue
            for v,w in ((u,c+f-1),(u+1,c)):
                if v<=p and (new[v] is None or w<new[v]):new[v]=w
        best=new
    return min(c for c in best if c is not None)

nprofiles=0
for p in range(1,29):
    for n3 in range((4*p+4)//3+1):
        for n2 in range((4*p+4-3*n3)//2+1):
            n1=4*p+4-3*n3-2*n2
            fail=starcost(p,n2,n3)>p+1
            want=(n3,n2,n1)==(0,2*p+2,0) or (p,n3,n2,n1) in [(1,2,1,0),(2,4,0,0)]
            assert fail==want,(p,n3,n2,n1)
            nprofiles+=1

def edges(l,cycle=False):
    V=range(l) if cycle else range(l+1)
    return [(i,(i+1)%len(V)) for i in range(l)]

def pairing(l, singles, cycle=False, swap=False):
    # Each singleton marks a new component in the surviving index list.
    E=edges(l,cycle)
    use=[set(),set()]
    f=[0,0]
    taken=set()
    for j in singles:
        for x in E[j]:
            assert x not in use[x%2]
            use[x%2].add(x)
        taken.add(j)
    order=list(range(l)) if not cycle else [(singles[0]+k)%l for k in range(l)]
    rem=[]
    for j in order+[-1]:
        if j in singles or j==-1:
            assert len(rem)%2==0
            for a,b in zip(rem[::2],rem[1::2]):
                assert b==(a+1)%l
                mid=E[a][1];side=mid%2
                assert mid not in use[side]
                use[side].add(mid)
                f[1-side]+=1
                taken.update([a,b])
            rem=[]
        else:rem.append(j)
    assert len(taken)==l
    return f

npaths=ncycles=0
for l in range(3,241):
    if l%2:
        j=l//2
        for i in {j//2,(j+1)//2}:
            a,b=pairing(l,[2*i]);assert sorted([a,b])==[j//2,(j+1)//2]
            npaths+=1
        if l>=7:
            for mid in {(j-1)//2,(j-1+1)//2}:
                a,b=pairing(l,[0,2*mid+1,2*j])
                assert sorted([a,b])==[(j-1)//2,j//2]
                npaths+=1
    else:
        j=l//2
        if l>=6:
            for i in {(j-1)//2,j//2}:
                a,b=pairing(l,[0,2*i+1]);assert sorted([a,b])==[(j-1)//2,j//2]
                npaths+=1
                if i<=j-2:
                    a,b=pairing(l,[0,2*i+1],True)
                    assert sorted([a,b])==[(j-1)//2,j//2]
                    ncycles+=1

def fixtures(s,typ):
    sizes=[4]*s if typ==4 else [2]*(2*s)
    a=0;blocks=[]
    for w in sizes:blocks.append(tuple(range(a,a+w)));a+=w
    side=[j<len(blocks)//2 for j in range(len(blocks))]
    same={x:j for j,B in enumerate(blocks) for x in B}
    def adj(x,y):
        j,k=same[x],same[y]
        if j==k:
            return typ==4 and abs(x-y)==2
        return side[j]==side[k]
    ds=[sum(adj(x,y) for y in range(4*s)) for x in range(4*s)]
    assert max(ds)==2*s-(3 if typ==4 else 2)
    for x,y,z in combinations(range(4*s),3):
        if len({same[x],same[y],same[z]})==3:
            assert adj(x,y) or adj(y,z) or adj(x,z)
        if typ==4 and same[x]==same[y]!=same[z] and abs(x-y)==2:
            assert adj(x,y)

nfixtures=0
for s in range(2,25):
    fixtures(s,2);nfixtures+=1
    if s%2==0:fixtures(s,4);nfixtures+=1

# For three K4 components, normalize first matching to identity on [4]^2.
# The only possible rainbow failure has all three endpoint sets equal;
# test every pair of permutations independently in that residual universe.
nmatch=0
from itertools import permutations
for b,c in product(permutations(range(4)),repeat=2):
    assert any(len({i,j,k})==3 and len({i,b[j],c[k]})==3
               for i,j,k in product(range(4),repeat=3))
    nmatch+=1
print('Unequal-marginal exact knapsack profiles:',nprofiles)
print('Literal graph path/long-cycle pairing checks:',npaths,ncycles)
print('Sharp mixed P3/C4 graph fixtures:',nfixtures)
print('All normalized three-K4 common palette systems:',nmatch)
