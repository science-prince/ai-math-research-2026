#!/usr/bin/env python3
"""Auxiliary path/cycle owners and forest skip certificates."""
from itertools import product
from random import Random
from collections import defaultdict
from json import dumps

def build(specs):
    rows=[]
    comps=[]
    for kind,k in specs:
        assert k>=1+(kind=="C")
        off=len(rows);rows.extend([] for _ in range(k))
        E=[("e",off,j) for j in range(k-(kind=="P"))]
        for j,e in enumerate(E):
            rows[off+j].append(e)
            rows[off+(j+1)%k].append(e)
        P=[]
        for j in range(k):
            p=[("p",off+j,i) for i in range(3-len(rows[off+j]))]
            rows[off+j].extend(p);P.extend(p)
        assert all(len(a)==3 and len(set(a))==3 for a in rows[off:])
        comps.append((kind,off,k,E,P))
    return rows,comps
def assigns(comp,skip=None,phase=0):
    kind,off,k,E,P=comp
    assert (kind=="P")==(skip is not None)
    owner={p:p[1] for p in P if p!=skip}
    if kind=="C":
        owner.update({e:off+((j+phase)%k) for j,e in enumerate(E)})
    else:
        root=(skip[1]-off) if skip[0]=="p" else skip[2]
        for j,e in enumerate(E):
            if e!=skip:owner[e]=off+(j+1 if j<root else j)
    return owner
def exhaustive(comp,rows,skip):
    _,off,k,E,P=comp
    sites=list(set(P+E)-({skip} if skip is not None else set()))
    cc=defaultdict(int);n=0
    available=[[h for h in range(off,off+k) if t in rows[h]] for t in sites]
    def dfs(i):
        nonlocal n
        if len(sites)==i:
            n+=1;return
        for h in available[i]:
            if cc[h]==2:continue
            cc[h]+=1;dfs(i+1);cc[h]-=1
    dfs(0)
    return n

def cubic_stub(U,M,end):
    """U consists of actual spine indices. M excludes any unpaired endpoint."""
    n=len(U)
    coord={p:i for i,p in enumerate(U)}
    adj=[[] for _ in range(n+(len(end)==1))]
    lineLen=U[-1]+1
    endpoints={0,n-1}
    stub=tuple(coord[p] for p in end)
    assert len(set(stub))==len(stub) and set(stub)<=endpoints
    cleanChord=[(coord[a],coord[b],2) for a,b in M]
    ix=0
    def insert(a,b,w,tag):
        nonlocal ix
        adj[a].append((b,w,ix,tag));adj[b].append((a,w,ix,tag));ix+=1
        return ix-1
    for i in range(n-1):insert(i,i+1,U[i+1]-U[i],"actual")
    for a,b,w in cleanChord:insert(a,b,w,"actual")
    if len(end)==1:
        p=stub[0];q=n-1-p
        flag_a,flag_b=p,n
        flag=insert(p,n,0,"closure")
        insert(q,n,0,"closure")
        dummy=insert(p,n,0,"dummy")
    else:
        flag_a,flag_b=n-1,0
        flag=insert(n-1,0,0,"closure")
        dummy=insert(n-1,0,0,"dummy") if len(end)==2 else -1
    assert all(len(a)==3 for a in adj)
    allbits=(1<<len(adj))-1
    values=[]
    def search(x,seen,distance,with_dummy):
        if seen==allbits:
            for y,w,i,tag in adj[x]:
                if y==flag_a and i!=flag:
                    assert not with_dummy and i!=dummy
                    values.append(distance+w-(lineLen-1))
            return
        for y,w,i,tag in adj[x]:
            if i!=flag and not seen>>y&1:
                search(y,seen|(1<<y),distance+w,with_dummy or i==dummy)
    search(flag_b,(1<<flag_a)|(1<<flag_b),0,False)
    assert len(values)>0 and len(values)%2==0 and 0 in values
    return sorted(values)

# A literal all-odd, no consecutive-contact fixture. The odd component on
# {1,5,9,11,12} avoids both endpoints. Omit 11; endpoint hubs leave 0,14 unpaired.
rows=[{0,2,7},{0,3,13},{1,5,11},{1,9,12},{4,8,14},{6,10,14}]
M=[(2,7),(3,13),(1,5),(9,12),(4,8),(6,10)]
U=[i for i in range(15) if i!=11]
assert all(a in row and b in row and all(j+1 not in row for j in row) for (a,b),row in zip(M,rows))
assert sorted(x for a in M for x in a)==[i for i in U if i not in (0,14)]
assert all(any(sum(x in rr for rr in rows)==1 for x in row) for row in rows)
v=cubic_stub(U,M,[0,14])
assert min(v)>=0 and max(v)>0
print("literal all odd (two endpoint roots), one interior skip, gains",v)

rows2=[{0,2,6},{0,7,11},{3,9,12},{5,8,12},{1,10,13},{4,10,13}]
M2=[(6,2),(11,7),(12,9),(8,5),(13,1),(10,4)]
assert all(set(a)<=h and all(x+1 not in h for x in h) for a,h in zip(M2,rows2))
w=cubic_stub([i for i in range(14) if i!=3],M2,[0])
assert w==[0,2,3,3,4,4]
print("literal single endpoint root, one interior skip, gains",w)

R=Random(287155)
audit={0:0,1:0,2:0}
for _ in range(1024):
    k=R.randrange(4,15,2)
    gaps=[1+R.randrange(4) for _ in range(k-1)]
    U=[0]
    for g in gaps:U.append(U[-1]+g)
    defect=R.randrange(3)
    end=[] if defect==0 else [R.choice([U[0],U[-1]])] if defect==1 else [U[0],U[-1]]
    if defect==1:
        # Augmented count must be even; retaining an extra nonpath-paired site
        # creates an odd number of real sites, then the fresh closure vertex.
        U.insert(len(U)-1,U[-2]+1)
        for j in range(len(U)-1):
            if U[j]>=U[j+1]:U[j+1]=U[j]+1
        if end[0]!=0:end=[U[-1]]
    T=list(set(U)-set(end));T.sort();R.shuffle(T)
    M=list(zip(T[::2],T[1::2]))
    v=cubic_stub(U,M,end)
    audit[defect]+=1
print("random conditioned full-cycle parity and no dummy use",audit)

# Infinite all-odd endpoint-root family: component j has two hubs with
# sites A_j, A'_j and B_j, B'_j and one shared X_j.
for m in range(3,97):
    C=[(j,) for j in range(m)]
    word=[(0,"X")]+[(j,t) for j in range(1,m) for t in ("a","b","A","B")]+[(j,"X") for j in range(1,m-1)]+[(0,t) for t in ("a","b","A","B")]+[(m-1,"X")]
    pos={p:i for i,p in enumerate(word)}
    frows=[{pos[(j,"X")],pos[(j,a)],pos[(j,b)]} for j in range(m) for a,b in (("a","A"),("b","B"))]
    omit={pos[(j,"B")] for j in range(1,m-1)}
    F=[(pos[(j,"a")],pos[(j,"A")]) for j in range(m)]
    F+= [(pos[(j,"b")],pos[(j,"B" if j in (0,m-1) else "X")]) for j in range(m)]
    U=[i for i in range(len(word)) if i not in omit]
    used=[x for ab in F for x in ab]
    assert sorted(used)==U[1:-1]
    assert all(all(x+1 not in row for x in row) for row in frows)
    assert all(set(p)<=r for p,r in zip(F[:m],frows[::2])) and all(set(p)<=r for p,r in zip(F[m:],frows[1::2]))
    assert all(word[p-1][0]+1==word[p+1][0] for p in omit)
    assert all(q-p>=2 for p,q in zip(sorted(omit),sorted(omit)[1:]))
    if m==3:
        bs=cubic_stub(U,F,[0,U[-1]])
        assert min(bs)>=0 and max(bs)>0
        print("template m=3 gains",bs)
print("all-odd endpoint-root family m=3..96, max spine sites 480, all hubs degree 3, no consecutive contacts")
