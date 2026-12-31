"""Natural six-arm Hall vs one legal suffix swap on a fixed exact example.
Vertex IDs 0..23 are the retained core; corridor interior IDs start at 24."""
from collections import Counter
from itertools import combinations, permutations, pairwise

G=((18,2,0,1,16,15,13,3,5,12,4,14,17,19),
   (20,3,0,8,2,4,1,5,7,10,6,9,11,21),
   (22,7,6,15,17,8,9,13,14,12,16,10,11,23))

def ec(paths):
    return Counter(tuple(sorted((a,b))) for p in paths for a,b in pairwise(p))
def expand(G):
    n=1+max(v for r in G for v in r)
    paths=[]; road={}
    for j,T in enumerate(G):
        L=[T[0]]
        for a,b in pairwise(T):
            L.extend((n,b));road[j,a,b]=n;n+=1
        paths.append(tuple(L))
    return tuple(paths),road

def cuts(P,Q,R):
    A=set(Q);B=set(R)
    for u,v in zip(P,P[1:]):
        if u in A and v in B:yield u,v,Q,R
        if u in B and v in A:yield u,v,R,Q

def nat_arms(P,Q,R,u,v):
    j=P.index(u);k=P.index(v);a=Q.index(u);b=R.index(v)
    return (P[:j+1][::-1],Q[:a+1][::-1],Q[a:],P[k:],R[:b+1][::-1],R[b:]),P[j:k+1]

def hall(W):
    L=[set(p) for p in W[:3]];R=[set(p) for p in W[3:]]
    allowed=tuple(tuple(not bool(a&b) for b in R) for a in L)
    return [(''.join(str(v) for v in p)) for p in permutations(range(3))
            if all(allowed[i][p[i]] for i in range(3))]

def swap(W,i,j,v):
    A,B=W[i],W[j]
    a=A.index(v);b=B.index(v)
    assert 0<a<len(A)-1 and 0<b<len(B)-1
    C=A[:a+1]+B[b+1:];D=B[:b+1]+A[a+1:]
    if len(C)!=len(set(C)) or len(D)!=len(set(D)): return None
    arr=list(W);arr[i],arr[j]=C,D
    return tuple(arr)

assert tuple(len(set(a)&set(b)) for a,b in combinations(G,2))==(6,6,6)
assert not set.intersection(*map(set,G))
T,roads=expand(G)
E=ec(T)
assert len(E)==78 and len(set.union(*(set(x) for x in T)))==63 and max(E.values())==1
for p in T:
    assert all(sum(v in e for e in E)==1 for v in (p[0],p[-1]))
total=0;swaps_total=0
for i,P in enumerate(G):
    Q,R=(G[j] for j in range(3) if i!=j)
    for u,v,PP,RR in cuts(P,Q,R):
        U,J=nat_arms(P,PP,RR,u,v)
        assert len(J)==2 and not hall(U)
        count=0
        for x,y in combinations(range(6),2):
            for z in sorted(set(U[x][1:-1])&set(U[y][1:-1])):
                W=swap(U,x,y,z)
                if W is None:continue
                count+=1
                assert not hall(W),(i,u,v,x,y,z)
        print("candidate and legal one-swap choices: all Hall fail",i,u,v,count)
        swaps_total+=count; total+=1
assert total==12
print("natural/one-swap negative exact candidates, legal moves",total,swaps_total)
P,Q,R=T
U,J=nat_arms(P,Q,R,1,16) # middle corridor on P
assert J==(1,27,16)
for x,y,z in ((21,19,5),(19,20,4)):
    idx={row[-1]:j for j,row in enumerate(U)}
    V=swap(U,idx[x],idx[y],z)
    assert V is not None and ec(V)==ec(U)
    U=V
U=tuple(sorted(U[:3],key=lambda row:row[-1])+sorted(U[3:],key=lambda row:row[-1]))
assert hall(U)==["102"],hall(U)
pair=(1,0,2)
rows=tuple(U[i][::-1]+J[1:]+U[3+j][1:] for i,j in enumerate(pair))
assert all(len(p)==len(set(p)) and set(ec((p,)))<=set(E) for p in rows)
slack=ec(rows)-E
assert all(ec(rows)[e]>=E[e] for e in E)
assert slack==Counter({e:2 for e in ec((J,))})
print("two-swap recovery: row lengths",tuple(len(p)-1 for p in rows))
print("expanded rows",rows)
print("exact surplus",sorted(slack.items()))
