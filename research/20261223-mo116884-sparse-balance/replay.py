from collections import Counter, defaultdict
from itertools import combinations
from math import comb

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def all_subsets(bits):
    board=0
    while True:
        yield board
        board=(board-bits)&bits
        if not board:
            return

def analyze(vs, edge_list, board):
    adj=[[] for _ in range(vs)]
    mask=board
    while mask:
        low=mask & -mask
        a,b=edge_list[low.bit_length()-1]
        adj[a].append(b); adj[b].append(a); mask-=low
    color=[-1]*vs
    parts=[]
    for a in range(vs):
        if color[a] >= 0:
            continue
        stack=[a]
        color[a]=0
        c=[1,0]
        while stack:
            u=stack.pop()
            for z in adj[u]:
                if color[z] < 0:
                    color[z]=1-color[u]; c[color[z]]+=1; stack.append(z)
                elif color[u]==color[z]:
                    return None
        parts.append(tuple(c))
    return parts,color

def cut_size_min(n, parts):
    possible={0}
    for x,y in parts:
        possible={k+v for k in possible for v in (x,y)}
    return min(abs(n-x) for x in possible)

graphs=boards=weighted_cells=balance_checks=rare_cells=0
for n in range(1,4):
    N=2*n
    ed=list(combinations(range(N),2))
    contain=[0]*N
    for k,(a,b) in enumerate(ed):
        contain[a]|=1<<k;contain[b]|=1<<k
    cuts=defaultdict(list)
    for side in range(1<<N):
        allowed=sum(1<<k for k,(a,b) in enumerate(ed) if ((side>>a)^(side>>b))&1)
        for board in all_subsets(allowed):
            cuts[board].append(side)
            boards+=1
    simple=Counter()
    recanonical=Counter()
    edge_and_n2=Counter()
    for board in range(1<<len(ed)):
        res=analyze(N,ed,board)
        if res is None:
            assert board not in cuts
            continue
        parts,_=res
        graphs+=1
        views=cuts.pop(board)
        k=len(parts)
        edges=board.bit_count()
        I=sum(a+b==1 for a,b in parts)
        H=sum(a+b==2 for a,b in parts)
        gap=cut_size_min(n,parts)
        assert len(views)==1<<k
        assert gap==min(abs(n-cut.bit_count()) for cut in views)
        simple[edges,I,gap]+=1
        recanonical[edges,I,gap]+=len(views)*(1<<(N-k))
        edge_and_n2[edges]+=H
        if sum(a+b>=2 for a,b in parts)==1:
            for cut in views:
                j=cut.bit_count()-n
                X=sum(1 for a in range(N) if (cut>>a)&1 and not board&contain[a])
                Y=I-X
                assert gap==max(j-X,-Y-j,0)
                for d in range(n+1):
                    assert (gap<=d)==(-Y-d<=j<=X+d)
                    if d:
                        assert (gap==d)==(j in (X+d,-Y-d))
                    balance_checks+=1
    assert not cuts
    assert recanonical==Counter({k:v*(1<<N) for k,v in simple.items()})
    for e,v in edge_and_n2.items():
        # Pick the endpoints of a marked isolated edge, then any bipartite remainder.
        if n==1:
            rem=int(e==1)
        else:
            rem=sum(vv for (ee,_,_),vv in prev.items() if ee==e-1)
        assert v==C(N,2)*rem
        rare_cells+=1
    weighted_cells+=len(simple)
    prev=simple

print(f"Labelled bipartite graphs {graphs}, ordered-cut boards {boards}, debiased exact cells {weighted_cells}.")
print(f"One-nontrivial-component balance predicates {balance_checks}; marked isolated-edge uncolored coefficient cells {rare_cells}.")

fixture_boards=moment_cells=edge_cells=0
for a in range(1,5):
    for b in range(1,5):
        D=a*b
        ed=[(x,a+y) for x in range(a) for y in range(b)]
        isol=Counter()
        k2=Counter()
        k22=Counter()
        for board in range(1<<D):
            parts,_=analyze(a+b,ed,board)
            E=board.bit_count()
            x=sum(not board & (((1<<b)-1)<<(u*b)) for u in range(a))
            y=sum(not board & sum(1<<(u*b+v) for u in range(a)) for v in range(b))
            assert x+y==sum(z+w==1 for z,w in parts)
            I2=sum(z+w==2 for z,w in parts)
            isol[E,x,y]+=1
            k2[E]+=I2
            k22[E]+=I2*(I2-1)
            fixture_boards+=1
        for E in range(D+1):
            for r in range(a+1):
                for s in range(b+1):
                    ct=sum(C(x,r)*C(y,s)*v for (m,x,y),v in isol.items() if m==E)
                    assert ct==C(a,r)*C(b,s)*C((a-r)*(b-s),E)
                    moment_cells+=1
            assert k2[E]==a*b*C((a-1)*(b-1),E-1)
            assert k22[E]==a*(a-1)*b*(b-1)*C((a-2)*(b-2),E-2)
            edge_cells+=2
print(f"Fixed-cut boards {fixture_boards}, joint isolate moment cells {moment_cells}, marked edge/pair cells {edge_cells}.")

interval_cases=0
for x in range(16):
    for y in range(16):
        for d in range(8):
            js=set(range(-y-d,x+d+1))
            expanded={j for j in range(-40,41) if any(abs(j-x+t)<=d for t in range(x+y+1))}
            assert js==expanded and len(js)==x+y+2*d+1
            if d:
                assert js-set(range(-y-d+1,x+d))=={-y-d,x+d}
            interval_cases+=1
print(f"Integer feasible-window counts {interval_cases}.")
print("OK")
