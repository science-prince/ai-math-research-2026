"""Regenerate the fixture; check whole chains and exact local nonexistence."""
from collections import Counter
from pathlib import Path
import itertools
import json

W = json.loads(Path(__file__).with_name("deficit4_fixture.json").read_text())
left, right = tuple(W["left"]), tuple(W["right"])

def seed():
    all_edges = set()
    for d in range(0, 16, 4):
        all_edges.update((d+a,d+b,d+1+(a+b-2)%3) for a,b in itertools.product(range(1,4),repeat=2))
        all_edges.add((d+3,d+3,d+3))
        all_edges.update(tuple(d+(t if j==i else 0) for j in range(3))
                         for i,t in itertools.product(range(3),(1,2)))
    return all_edges

def cross(a,b,i):
    return a[:i]+(b[i],)+a[i+1:], b[:i]+(a[i],)+b[i+1:]

base=seed()
for u,v,j in W["switches"]:
    u,v=tuple(u),tuple(v)
    assert u in base and v in base and all(x%4 for x in u+v)
    x,y=cross(u,v,j)
    assert x not in base and y not in base and x!=y
    base.difference_update((u,v))
    base.update((x,y))
E=tuple(sorted(base))
M,N=tuple(E[i] for i in W["M"]),tuple(E[i] for i in W["N"])
col=dict(zip(E,W["colors"],strict=True))
assert len(E)==64 and len(M)==len(N)==14
assert len(set(M)|set(N))==28
assert set(M)=={e for e in E if col[e]==4} and set(N)=={e for e in E if col[e]==5}
assert all(col[e] in range(6) for e in E)
assert left in E and right in E and col[left]==col[right]<4
assert all(x%4 for x in left+right)

def connected(F):
    Q=sorted(F)
    root=Q[0]
    seen={root}
    q=[root]
    for x in q:
        for y in Q:
            if y not in seen and any(a==b for a,b in zip(x,y)):
                seen.add(y)
                q.append(y)
    return len(seen)==len(Q)

assert connected(E) and connected(set(E)-{left,right})

def heavy(F):
    fibres={}
    for e in F:
        for i,x in enumerate(e): fibres.setdefault((i,x),set()).add(e)
    components=[]
    for h in fibres.values():
        if len(h)<3: continue
        parts=[i for i,c in enumerate(components) if h & c]
        for i in reversed(parts): h=h|components.pop(i)
        components.append(h)
    return sorted(map(len,components)),fibres,components

res=set(E)-(set(M)|set(N))
sizes,fibres,_=heavy(res)
assert sizes==[3,3,4,4,4,4,4]
assert all(len(fibres[i,x])==2 for e in (left,right) for i,x in enumerate(e))

def local(maxskip,reverse=False):
    rows=[[ (b,16 if (a,b,c)==left else 17 if (a,b,c)==right else c)
           for a,b,c in E if a==i ] for i in (range(15,-1,-1) if reverse else range(16))]
    nodes=0
    def dfs(i,bseen,cseen,k):
        nonlocal nodes
        nodes+=1
        if i==16:return k==0
        if k and dfs(i+1,bseen,cseen,k-1):return True
        return any(dfs(i+1,bseen|(1<<b),cseen|(1<<c),k)
                   for b,c in rows[i] if not (bseen>>b&1 or cseen>>c&1))
    return dfs(0,0,0,maxskip),nodes

x=local(1); y=local(1,True); z=local(2)
assert x==(False,5085) and y==(False,5046) and z[0]
print("relaxed block, 15 picks absent:",x[1],"forward visits;",y[1],"reverse visits")
print("14 picks positive control:",z[1],"forward visits")

def shift(e,t):return tuple(x+16*t for x in e)
def chain(t):
    f={shift(e,j):c for j in range(t) for e,c in col.items()}
    for j in range(t-1):
        a,b=shift(right,j),shift(left,j+1)
        c,d=f.pop(a),f.pop(b)
        assert c==d
        x,y=cross(a,b,2)
        assert x not in f and y not in f and x!=y
        f[x]=f[y]=c
    return f

for t in (1,2,3,4,8,16,25):
    f=chain(t)
    assert len(f)==64*t and connected(f)
    F=Counter((i,a) for e in f for i,a in enumerate(e))
    assert len(F)==48*t and set(F.values())=={4}
    C=Counter((i,a,c) for e,c in f.items() for i,a in enumerate(e))
    assert set(C.values())=={1}
    assert sum(c==4 for c in f.values())==sum(c==5 for c in f.values())==14*t
    d=f.keys()-{e for e,c in f.items() if c>=4}
    bins,h,parts=heavy(d)
    assert bins==sorted(sizes*t)
    tag={e:j for j,p in enumerate(parts) for e in p}
    # No low-only triple needs a colouring inference here: the literal colours
    # check every triple. Check exterior degree on the actual retained core.
    for e,j in tag.items():
        ext=set().union(*(h[i,x] for i,x in enumerate(e))) & tag.keys()
        assert sum(tag[f]!=j for f in ext)<=2
    for s in range(4*t):
        S={e:sum(x==4*s for x in e) for e in f}
        assert set(S.values())=={0,2}
    print("chain",t,"blocks;",len(f),"triples; exact defect",4*t,
          "(matching upper bound from local finite search, attained by literal matchings); valid six colours")
