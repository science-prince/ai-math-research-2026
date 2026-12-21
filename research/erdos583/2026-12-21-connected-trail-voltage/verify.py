from itertools import combinations
from collections import defaultdict
import random

def canon(x,y): return (x,y) if x<y else (y,x)

def spanning_cycle(n, E):
    adj=[[] for _ in range(n)]
    cycle=None
    for i,(a,b) in enumerate(E):
        pred={a:(-1,-1)}; stack=[a]
        for x in stack:
            for y,j in adj[x]:
                if y not in pred:
                    pred[y]=(x,j); stack.append(y)
        if b not in pred:
            adj[a].append((b,i)); adj[b].append((a,i))
        elif cycle is None:
            cycle=[(i,a,b)]
            while b!=a:
                p,j=pred[b]; cycle.append((j,b,p)); b=p
    if cycle is None: return
    seen={0}; todo=[0]
    for x in todo:
        for y,_ in adj[x]:
            if y not in seen: seen.add(y); todo.append(y)
    if len(seen)==n: return cycle

def split(n,E):
    adj=[[] for _ in range(n+1)]; F=E[:]
    for u,v in E: adj[u].append((v,0)); adj[v].append((u,0))
    odd=[v for v in range(n) if len(adj[v])%2]; z=n
    F.extend((v,z) for v in odd)
    adj=[[] for _ in adj]
    for i,(u,v) in enumerate(F):
        adj[u].append((v,i)); adj[v].append((u,i))
    tour=[]; seen=set(); stack=[(z if odd else 0,-1)]
    while stack:
        x,i=stack[-1]
        while adj[x] and adj[x][-1][1] in seen: adj[x].pop()
        if adj[x]:
            y,j=adj[x].pop(); seen.add(j); stack.append((y,j))
        else: tour.append(stack.pop())
    assert len(seen)==len(F)
    trails=[]; seq=[]; ids=[]
    for v,j in reversed(tour):
        if v==z:
            if seq:
                assert ids; trails.append((seq,ids)); seq=[]; ids=[]
        else:
            if seq: ids.append(j)
            seq.append(v)
    if seq: trails.append((seq,ids))
    assert sorted(i for _,ids in trails for i in ids)==list(range(len(E)))
    assert all(ids for _,ids in trails)
    endpoints=[v[i] for v,_ in trails for i in (0,-1)]
    if odd: assert sorted(endpoints)==odd
    else: assert len(trails)==1 and endpoints[0]==endpoints[1]
    assert len({v[0] for v,_ in trails})==len(trails)
    return trails

def certificate(n,E,cycle):
    trails=split(n,E)
    ends={}; owner=[]; rows=[]
    for v,ids in trails:
        offset=len(owner); owner+=v
        row=list(range(offset,offset+len(v))); rows.append(row)
        for i,x,y in zip(ids,row,row[1:]):
            ends[i]=(x,y) if owner[x]<owner[y] else (y,x)
            assert tuple(owner[a] for a in ends[i])==E[i]
    odd=[]
    for i,_,_ in cycle: odd+=ends[i]
    special=next(k for k in odd if odd.count(k)==1)
    L=len(owner); A=L+2*len(E); size=1<<(4*A-1).bit_length()
    rules=[[] for _ in owner]
    def add(terms):
        co=defaultdict(int)
        for i,s in terms: co[i]+=s
        cc=tuple((k,c) for k,c in sorted(co.items()) if c)
        assert cc
        rules[cc[-1][0]].append(cc)
    for a,b in combinations(range(L),2): add(((a,1),(b,-1)))
    classes=defaultdict(list)
    for i,e in enumerate(E): classes[e].append(i)
    for ids in classes.values():
        for i,j in combinations(ids,2):
            a,b=ends[i]; c,d=ends[j]; add(((b,1),(a,-1),(d,-1),(c,1)))
    p=[]
    for i,f in enumerate(rules):
        assert len(f)<A
        forbidden=set()
        for r in f:
            v=-sum(c*p[k] for k,c in r[:-1]); c=r[-1][1]
            if v%c==0: forbidden.add(v//c)
        p.append(next(v for v in range(int(i==special),2*A,2) if v not in forbidden))
    shift=[p[b]-p[a] for a,b in (ends[i] for i in range(len(E)))]
    mon=sum(shift[i]*(1 if a<b else -1) for i,a,b in cycle)
    assert mon%2
    G=[]
    for (a,b),t in zip(E,shift):
        G.extend(canon(a*size+x,b*size+(x+t)%size) for x in range(size))
    m=size//2
    G.extend((a*size+x,a*size+x+m) for a in range(n) for x in range(m))
    assert len(set(G))==len(G)
    t_of={owner[row[0]]:row for row in rows}
    P=[]
    for a in range(n):
        row=t_of.get(a)
        for x in range(m):
            if row is None: P.append([a*size+x,a*size+x+m])
            else:
                z=x-p[row[0]]
                l=[owner[t]*size+(z+p[t])%size for t in row]
                r=[owner[t]*size+(z+m+p[t])%size for t in row]
                P.append(l[::-1]+r)
    repeats=sum(len(set(owner[t] for t in row))!=len(row) for row in rows)
    return size,G,P,repeats,mon

def audit(n,size,E,G,P):
    N=n*size
    assert len(P)==N//2
    Q=[]
    for pa in P:
        assert 2<=len(pa)==len(set(pa)) and all(0<=v<N for v in pa)
        Q.extend(canon(x,y) for x,y in zip(pa,pa[1:]))
    assert sorted(G)==sorted(Q)
    adj=[[] for _ in range(N)]
    deg=[1]*n
    for x,y in E: deg[x]+=1; deg[y]+=1
    for x,y in G: adj[x].append(y); adj[y].append(x)
    assert all(len(a)==deg[i//size] for i,a in enumerate(adj))
    assert N>6 and max(deg)>=3 and all(N-1-len(a)>2 for a in adj)
    seen={0}; todo=[0]
    for x in todo:
        for y in adj[x]:
            if y not in seen: seen.add(y); todo.append(y)
    assert len(seen)==N

def two(d,size):
    m=size//2
    G=[(x,size+(x+t)%size) for x in range(size) for t in range(d)]
    G += [(u+x,u+x+m) for u in (0,size) for x in range(m)]
    def track(x):
        return [v for j in range((d+1)//2) for v in ((x-j)%size,size+(x+j)%size)]
    P=[track(x)[::-1]+track(x+m) for x in range(m)]
    P += [[size+x,size+x+m] for x in range(m)]
    audit(2,size,[(0,1)]*d,G,P)

def main():
    allgraphs=[]; rng=random.Random(122161)
    for n in (3,4,5):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            allgraphs.append((n,[e for j,e in enumerate(E) if (mask>>j)&1]))
    for n in range(2,9):
        E=list(combinations(range(n),2))
        for k in range(50):
            allgraphs.append((n,sorted(rng.choices(E,k=rng.randint(n,min(3*n,25))))))
    for d in range(2,21): allgraphs.append((2,[(0,1)]*d))
    counts=[0]*6
    for n,E in allgraphs:
        cycle=spanning_cycle(n,E)
        if cycle is None: continue
        s,G,P,r,mon=certificate(n,E,cycle)
        audit(n,s,E,G,P)
        counts[0]+=1; counts[1]+=len(G); counts[2]+=len(P); counts[3]+=r>0
        counts[4]+=all(sum(v in e for e in E)%2 for v in range(n))
        counts[5]+=len(E)>len(set(E))
    for d in range(3,50,2):
        for s in (d+1,d+7): two(d,s)
    print("general,edges,paths,repeated-fibre,all-even,multiplicity:",*counts)
    print("unbounded two-fibre family: 48 dense fixtures checked, including n=8 and d=49")
    n=2; E=[(0,1)]*9
    s,G,P,r,mon=certificate(n,E,spanning_cycle(n,E))
    print("nine parallel edges: fibre, vertices, edges, paths, repeated trails, odd voltage:",
          s,n*s,len(G),len(P),r,mon)
if __name__=='__main__': main()
