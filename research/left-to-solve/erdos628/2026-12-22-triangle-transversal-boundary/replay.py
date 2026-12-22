"""Exact five-cycle matching-pattern replay, without solver or network."""
from functools import lru_cache
from itertools import combinations, permutations
from collections import Counter
N = 12
PAIRS = tuple((2*i,2*i+1) for i in range(5))
EDGES = tuple(combinations(range(N),2))
EDGE = {e:1<<i for i,e in enumerate(EDGES)}
def edge(a,b):
    return EDGE[tuple(sorted((a,b)))]
def bit(seq):
    return sum(1<<x for x in seq)
def unpack(S):
    return tuple(i for i in range(17) if (S>>i)&1)
def cycle(seq):
    return sum(edge(x,y) for x,y in zip(seq,seq[1:]+seq[:1]))
def ideal_components(V, E, sizes):
    """Choose components by their minima and integer sizes of each type."""
    if not V:
        assert not sizes
        yield E
        return
    a=V[0]
    for size in sorted(set(sizes)):
        todo=list(sizes);todo.remove(size)
        for others in combinations(V[1:],size-1):
            S=(a,)+others
            if any(x in S and y in S for x,y in PAIRS):
                continue
            T=tuple(x for x in V if x not in S)
            if size==3:
                choices=(sum(edge(x,y) for x,y in combinations(S,2)),)
            elif size==2:
                choices=(edge(*S),)
            else:
                assert size==5
                choices=tuple(cycle((a,)+p) for p in permutations(others) if p[0]<p[-1])
            for M in choices:
                yield from ideal_components(T,E|M,tuple(todo))
@lru_cache(None)
def choices(window,b):
    if b==6: types=((3,5),(3,3,2))
    elif b==7: types=((2,2,2,2),)
    else: raise ValueError(b)
    V=windows[window]
    return tuple(sorted({E for t in types for E in ideal_components(V,0,t)}))
windows = tuple(
   tuple(x for x in range(N) if x not in PAIRS[i]+PAIRS[(i+1)%5])
   for i in range(5))
regions = tuple(sum(edge(x,y) for x,y in combinations(V,2)) for V in windows)
assert regions[0]|regions[1]|regions[2]|regions[3]|regions[4] == (1<<len(EDGES))-1

def stitch(b):
    states={0}; known=0
    steps=[]
    for i,region in enumerate(regions):
        shared=known&region;tab={}
        for x in choices(i,b):
            tab.setdefault(x&shared,[]).append(x)
        states={x|y for x in states for y in tab.get(x&shared,())}
        known |= region
        steps.append((len(choices(i,b)),len(states)))
    print('b=',b,'local and prefix/global counts:',steps,flush=True)
    return states

def graph_for(mask):
    # H=G[U+C]; only the induced complement within U is supplied.
    adj=[0]*17
    def link(i,j):
        adj[i]|=1<<j;adj[j]|=1<<i
    for i,j in EDGES:
        if not mask&edge(i,j):link(i,j)
    for k in range(5):
        link(12+k, 12+(k+1)%5)
        for i in range(N):
            if i not in PAIRS[k]:link(i,12+k)
    return adj

def graph_checks(states,b):
    count=Counter()
    method_count=Counter()
    for m in states:
        adj=graph_for(m)
        @lru_cache(None)
        def cliques(S):
            if not S: return 0
            v=(S&-S).bit_length()-1
            T=S^(1<<v)
            return max(cliques(T),1+cliques(T&adj[v]))
        @lru_cache(None)
        def proper(S,k):
            if not S:return True
            if k==0:return False
            if S.bit_count()<=k:return True
            if cliques(S)>k:return False
            v=max(unpack(S),key=lambda x:(adj[x]&S).bit_count())
            free=(S^(1<<v))&~adj[v]
            sub=free
            while True:
                if cliques(sub)<=1 and proper(S^(sub|(1<<v)),k-1):return True
                if not sub:break
                sub=(sub-1)&free
            return False
        allv=(1<<17)-1
        if cliques(allv)>=b:
            count['already K_b']+=1
            continue
        possible=False
        for T in combinations(range(17),3):
            S=bit(T)
            if cliques(S)==3 and not proper(allv^S,b-1):
                possible=True
                break
        if possible:
            count['already a (3,b) split']+=1
            continue
        count['unexcluded']+=1
        method_count[next(k for k in range(4,12) if proper(allv,k))]+=1
    print('b=',b,'graph checks:',sorted(count.items()),'survivor chromatic:',sorted(method_count.items()),flush=True)

if __name__=='__main__':
    for b in (6,7):
        ans=stitch(b)
        graph_checks(ans,b)

