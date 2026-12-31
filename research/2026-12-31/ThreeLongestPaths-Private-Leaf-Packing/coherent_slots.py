"""Construct and exactly audit the coherent-track k=1 and k=2 certificates."""
from collections import Counter, deque
from itertools import pairwise, combinations

def edge(u,v): return min(u,v),max(u,v)
def edges(w): return tuple(edge(u,v) for u,v in pairwise(w))
def bag(paths): return Counter(e for path in paths for e in edges(path))

def mk(i):
    # 8 old P/Q common vertices. For the k=2 witness Q has inversion 1/2.
    Porder=tuple(range(8))
    Qorder=(0,2,1,3,4,5,6,7) if i==2 else Porder
    node=8
    def rail(order,side):
        nonlocal node
        lookup={}
        T=[node,order[0]];node+=1
        for j,(u,v) in enumerate(pairwise(order)):
            n=1
            if side==0 and j==4:
                n=5 if i==2 else 6
            if side==1 and j==(4 if i==2 else 3):
                n=6
            a=tuple(range(node,node+n));node+=n
            lookup[j]=a
            T.extend(a+(v,))
        T.append(node);node+=1
        return tuple(T),lookup
    P,a=rail(Porder,0); Q,b=rail(Qorder,1)
    marks=a[4]+((a[1][0],) if i==2 else ())+b[(4 if i==2 else 3)]
    assert len(marks)==12
    R=[node,marks[0]];node+=1
    for z in marks[1:]:
        R.extend((node,z));node+=1
    R.append(node)
    Z=(0,3,4,5,6,7) if i==2 else Porder
    return P,Q,tuple(R),Z

def slots(P,Z):
    ends=[P.index(z) for z in Z]
    return [P[:ends[0]+1]]+[P[x:y+1] for x,y in pairwise(ends)]+[P[ends[-1]:]]

def concat(ts):
    z=ts[0]
    for a in ts[1:]:
        assert z[-1]==a[0]
        z=z+a[1:]
    return z

def bridge(S,R,E):
    gs={}
    for u,v in E:
        gs.setdefault(u,[]).append(v);gs.setdefault(v,[]).append(u)
    check=set(S)
    todo=deque((u,(u,)) for u in S)
    while todo:
        v,T=todo.popleft()
        if v in R:return T
        for u in sorted(gs[v]):
            if u not in check:
                check.add(u);todo.append((u,T+(u,)))
    raise AssertionError("union disconnected")

def join(u,v):
    assert u[-1]==v[0]
    return u+v[1:]

def certify(P,Q,R,Z):
    slots0=slots(P,Z); slots1=slots(Q,Z)
    tracks=list(zip(slots0,slots1))
    assert all(a[0]==b[0] for a,b in tracks[1:])
    assert all(a[-1]==b[-1] for a,b in tracks[:-1])
    pol=set(P)&set(Q)
    assert not pol&set(R)
    for a,b in tracks:
        assert (set(a)&pol)==(set(b)&pol)
    choices=[]
    candidates=[]
    for i,(a,b) in enumerate(tracks):
        hits_a=[j for j,z in enumerate(R) if z in a]
        hits_b=[j for j,z in enumerate(R) if z in b]
        if not hits_a or not hits_b:
            choices.append(0 if not hits_a else 1)
        else:
            candidates.extend((abs(x-y),i,x,y) for x in hits_a for y in hits_b)
            choices.append(None)
    if not candidates:
        S=concat([pair[c] for pair,c in zip(tracks,choices)])
        T=concat([pair[1-c] for pair,c in zip(tracks,choices)])
        assert not set(S)&set(R)
        J=bridge(S,R,set(bag((P,Q,R))))
        s=S.index(J[0]);r=R.index(J[-1])
        U=join(join(S[:s+1],J),R[r:])
        V=join(join(S[s:][::-1],J),R[:r+1][::-1])
        assert bag((U,V,T))==bag((P,Q,R))+Counter(edges(J)+edges(J))
        return 1,(U,V,T),J,None,0
    _,i,x,y=min(candidates)
    J=R[x:y+1] if x<y else R[y:x+1][::-1]
    a,b=tracks[i]
    apos=a.index(J[0]);bpos=b.index(J[-1])
    assert not (set(a)|set(b))&set(J[1:-1])
    assert set(a[:apos])&pol==set(b[:bpos])&pol
    C=[]
    external_touched=0
    for j,(a1,b1) in enumerate(tracks):
        if i==j:
            C.append(None);continue
        hit=[bool(set(t)&set(J)) for t in (a1,b1)]
        assert not all(hit)
        external_touched += int(any(hit))
        C.append(1 if hit[0] else 0)
    aleft=a[:apos+1]; aright=a[apos:]
    bleft=b[:bpos+1]; bright=b[bpos:]
    U=join(join(aleft,J),bright)
    V=join(join(bleft,J[::-1]),aright)
    rr=[]
    for idx,M in enumerate((U,V,a,b)):
        rr.append(concat([M if j==i else pair[C[j] if idx<2 else 1-C[j]]
                          for j,pair in enumerate(tracks)]))
    rr.extend((R,R))
    assert bag(rr)==bag((P,Q,R,P,Q,R))+Counter(edges(J)+edges(J))
    return 2,rr,J,i,external_touched

for i in (1,2):
    P,Q,R,Z=mk(i)
    A=(P,Q,R)
    E=set(bag(A))
    assert sorted(len(set(p)&set(q)) for p,q in combinations(A,2))==[6,6,8]
    assert max(bag(A).values())==1
    assert not set(P)&set(Q)&set(R)
    assert all(sum(v in e for e in E)==1 for p in A for v in (p[0],p[-1]))
    k,rows,J,slot,touch=certify(P,Q,R,Z)
    # Independent checks below use only explicit output rows and Counters.
    for row in rows:
        assert len(row)==len(set(row)) and set(edges(row))<=E
    m0=bag(A);m1=bag(rows)
    assert len(rows)==3*k and all(m1[e]>=k*m0[e] for e in E)
    surplus={e:m1[e]-k*m0[e] for e in E if m1[e]>k*m0[e]}
    assert surplus and sum(surplus.values())==2*(len(J)-1)
    print("CASE",i,"vertices",len(set.union(*(set(p) for p in A))),"edges",len(E))
    print("input",A)
    print("k, J, slot, outside slots hit",k,J,slot,touch)
    print("rows",tuple(rows))
    print("surplus",sorted(surplus.items()))

# The same shared middle edge with empty tails occurs in both orientations.
Z=(2,3)
P=(0,1,2,3);Q=(4,5,2,3);R=(1,6,5)
for A,B,W in ((P,Q,Z),(P[::-1],Q[::-1],Z[::-1])):
    k,rr,J,i,touch=certify(A,B,R,W)
    assert k==2 and J==(1,6,5) and i in (0,len(W))
    E=set(bag((A,B,R)))
    assert all(len(row)==len(set(row)) and set(edges(row))<=E for row in rr)
    print("terminal slot with shared edge and zero tail",i,J)

# The equal-prefix condition is necessary for this crossing construction.
A=(0,1,2,3,4);B=(0,3,5,1,4);J=(2,6,5)
U=join(join(A[:3],J),B[2:])
V=join(join(B[:3],J[::-1]),A[2:])
assert U.count(1)==2 and V.count(3)==2
print("unequal interior prefix sets: crossed walk repeats old vertices 1 and 3")
