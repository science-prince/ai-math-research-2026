#!/usr/bin/env python3
"""Independent exact replay; only the reduced 0..3 graph is explicitly built."""
from collections import defaultdict, deque
from itertools import product
import random

def local4(w):
    L=len(w)
    if any(w[i]==w[j] and j-i<=w[i] for i in range(L) for j in range(i+1,min(L,i+1+w[i]))):
        return False
    req = {}
    for i,d in enumerate(w):
        a, b = i-d-1, i+d+1
        if a >= 0 and w[a]!=d:
            if b < L:
                if w[b]!=d:
                    return False
            else:
                if d==0 or (b in req and req[b]!=d):
                    return False
                req[b] = d
    return True

def mandatory_left_collision(w):
    requirements={}
    for i,d in enumerate(w):
        j,k=i-d-1,i+d+1
        if j<0 and k<len(w) and w[k]!=d:
            if j in requirements and requirements[j]!=d:
                return True
            requirements[j]=d
    return False

for m in range(3,513):
    w=tuple(map(int,str(12*10**m)))
    assert w == (1,2)+(0,)*m
    assert local4(w) and mandatory_left_collision(w)
print('12000 family: 510 positive numeral instances pass the four tests and fail mandatory-left consistency')
counts=[]
for L in range(1,6):
    cases=(tuple(map(int,str(n))) for n in range(10**(L-1),10**L))
    found=[w for w in cases if local4(w) and mandatory_left_collision(w)]
    counts.append(len(found))
    if L==5:
        assert found and found[0]==(1,2,0,0,0)
assert counts[:4]==[0,0,0,0]
print('mandatory-left obstruction counts (1..5 digits):',counts)

period=tuple(map(int,'1213200300'))
def required_check(w,n):
    positions=defaultdict(list)
    for i,d in enumerate(w):
        positions[d].append(i)
    for d,p in positions.items():
        for j,i in enumerate(p):
            if i>=n:
                break
            left = i-p[j-1] if j else float('inf')
            right = p[j+1]-i if j+1<len(p) else float('inf')
            if min(left,right)!=d+1:
                return False
    return True
assert required_check(period*1001,10000)
assert all(period[(7+10*m)%10]==3 and period[(8+10*m)%10]==0 for m in range(10000))
lengths=[1,9]+[10*k for k in range(2,80)]
ds=(period*((sum(lengths)+9)//10))[:sum(lengths)]
words=[]
i=0
for L in lengths:
    assert ds[i]!=0
    words.append(ds[i:i+L])
    i+=L
assert words[:2]==[(1,),tuple(map(int,'213200300'))]
assert len(set(words))==80
assert tuple(d for w in words for d in w)==ds
print('period: 10000 legal positions, 10000 occurrences of bare 30, 80 explicit distinct term words')

def step(st,d,R):
    w=st+(d,)
    center=w[R]
    if center!=-1:
        off=center+1
        if w[R-off]!=center and w[R+off]!=center:
            return None
        if any(w[R+j]==center or w[R-j]==center for j in range(1,off)):
            return None
    return w[1:]

def follow(st,w,R):
    for d in w:
        st=step(st,d,R)
        if st is None:
            return None
    return st

def build(M):
    R=M+1
    initial=(-1,)*(2*R)
    graph={}
    q=deque([initial])
    seen={initial}
    while q:
        u=q.popleft()
        graph[u]=[]
        for d in range(M+1):
            v=step(u,d,R)
            if v is None:
                continue
            graph[u].append((d,v))
            if v not in seen:
                seen.add(v)
                q.append(v)
    return initial,graph

def predecessors(G,allowed,seed):
    rev=defaultdict(list)
    for u in allowed:
        for _,v in G[u]:
            if v in allowed:
                rev[v].append(u)
    reach=set(seed)
    q=deque(reach)
    while q:
        v=q.popleft()
        for u in rev[v]:
            if u not in reach:
                reach.add(u)
                q.append(u)
    return reach

def live_fixed_point(G):
    pool=set(G)
    while True:
        seed={u for u in pool if any(d!=0 and v in pool for d,v in G[u])}
        new=predecessors(G,pool,seed)
        if new==pool:
            return new
        pool=new

def live_scc(G):
    rev=defaultdict(list)
    for u in G:
        for _,v in G[u]:
            rev[v].append(u)
    visited=set()
    finish=[]
    for root in G:
        if root in visited:
            continue
        visited.add(root)
        stack=[(root,iter(G[root]))]
        while stack:
            u,adj=stack[-1]
            entry=next(adj,None)
            if entry is None:
                finish.append(u)
                stack.pop()
                continue
            _,v=entry
            if v not in visited:
                visited.add(v)
                stack.append((v,iter(G[v])))
    label={}
    for i,root in enumerate(reversed(finish)):
        if root in label:
            continue
        q=[root]
        label[root]=i
        while q:
            u=q.pop()
            for v in rev[u]:
                if v not in label:
                    label[v]=i
                    q.append(v)
    seed={u for u in G if any(d!=0 and label[u]==label[v] for d,v in G[u])}
    return predecessors(G,set(G),seed)

def next_boundary(G,live,state):
    return state is not None and any(d!=0 and v in live for d,v in G[state])

for M in [0,1,2,3]:
    R=M+1
    initial,G=build(M)
    live=live_scc(G)
    assert live==live_fixed_point(G)
    print('alphabet 0..%d: %d reachable states, %d edges, %d live states' %
          (M,len(G),sum(map(len,G.values())),len(live)))
    for n in range(1,9):
        for w in product(range(M+1),repeat=n):
            assert ((follow(initial,w,R) is not None) ==
                    required_check(w,max(0,n-R)))
    if M==3:
        assert follow(initial,(1,),R) in live
        assert any(follow(u,(3,0),R) in live for u in G)
        assert not any(next_boundary(G,live,follow(u,(3,0),R)) for u in G)
        k=0
        for L in lengths:
            k+=L
            assert next_boundary(G,live,follow(initial,ds[:k],R))
print('all reduced-alphabet prefixes of lengths 1..8 agree between rolling and nearest-neighbor checks')
print('reduced 0..3 graph distinguishes bare factor 30 from possible whole term 30')
rng=random.Random(284516)
R=10
for _ in range(25000):
    n=rng.randrange(1,81)
    w=tuple(rng.randrange(10) for _ in range(n))
    assert (follow((-1,)*(2*R),w,R) is not None)==required_check(w,max(0,n-R))
print('25000 seeded full-decimal rolling-window comparisons passed (full graph not built)')
