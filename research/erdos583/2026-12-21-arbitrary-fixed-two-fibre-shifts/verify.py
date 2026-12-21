from collections import Counter, deque
from math import gcd
def cut(s, shifts):
    d=len(shifts); assert d and d%2
    g=[(shifts[(i+1)%d]-shifts[i])%s for i in range(d)]
    if d==1: g=[s]
    assert min(g)>0 and sum(g)==s
    u=[sum(g[(j+t)%d] for t in range(1,d,2)) for j in range(d)]
    assert all(u[j]+u[(j+1)%d]==s-g[j] for j in range(d))
    j=next(j for j in range(d) if 2*max(u[j],u[(j+1)%d])<s)
    j=(j+1)%d
    return shifts[j:]+shifts[:j]
def group(s, turns, root):
    assert len(set(turns))==len(turns)
    run=cut(s,sorted(turns if root==0 else [(-a)%s for a in turns]))
    rows=[]
    for c in range(s):
        x=c
        track=[root*s+x]
        for i,a in enumerate(run):
            x=(x+((-1)**i)*a)%s
            track.append((root^((i+1)%2))*s+x)
        assert len(track)==len(set(track)) and len(track)==len(turns)+1
        rows.append(track)
    h=s//2
    assert all(not set(rows[i])&set(rows[i+h]) for i in range(h))
    return [rows[i][::-1]+rows[i+h] for i in range(h)]
def edge(a,b):return tuple(sorted((a,b)))
def check(s,S):
    d=len(S); assert d>=2
    h=s//2
    paths=group(s,S if d%2 else S[:1],0)
    if d%2: paths.extend([s+x,s+x+h] for x in range(h))
    else: paths.extend(group(s,S[1:],1))
    assert len(paths)==s and all(len(p)>=2 and len(p)==len(set(p)) for p in paths)
    want=Counter(edge(x,s+(x+a)%s) for x in range(s) for a in S)
    want.update(edge(p*s+x,p*s+x+h) for p in (0,1) for x in range(h))
    got=Counter(edge(a,b) for p in paths for a,b in zip(p,p[1:]))
    assert got==want and len(want)==s*(d+1) and set(want.values())=={1}
    adj=[[] for _ in range(2*s)]
    for a,b in got: adj[a].append(b);adj[b].append(a)
    assert all(len(ns)==d+1 for ns in adj)
    seen={0}; q=deque([0])
    while q:
        for y in adj[q.popleft()]:
            if y not in seen: seen.add(y);q.append(y)
    connected=len(seen)==2*s
    assert connected==(gcd(s,h,*(a-S[0] for a in S))==1)
    cdeg=2*s-d-2
    if cdeg<3:
        assert (s,d,cdeg)==(4,4,2)
        assert all(any(y//s!=x//s for y in adj[x]) for x in range(2*s))
        assert all(sum(y//s==x//s for y in adj[x])==1 for x in range(2*s))
    return connected,len(want),len(paths)
tot=[0]*5
for s in range(4,15,2):
    out=[0]*5
    for mask in range(1<<s):
        d=mask.bit_count()
        if d<2: continue
        c,e,p=check(s,[i for i in range(s) if mask>>i&1])
        for i,inc in enumerate((1,c,d%2,e,p)):out[i]+=inc
    print(s,*(out))
    tot=[x+y for x,y in zip(tot,out)]
assert tot[0]==21780
print('total',*tot)
assert all((2*x-y-z)%8 for x,y,z in ((0,1,3),(1,0,3),(3,0,1)))
print('non-affine-consecutive',check(8,[0,1,3]))
print('even',check(8,[0,1,3,6]))
