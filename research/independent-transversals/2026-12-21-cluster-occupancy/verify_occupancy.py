from itertools import product
from math import prod
from collections import defaultdict, Counter
from random import Random

def fixture(m=3, detail=False):
    d,n=20,2*m
    hist=defaultdict(lambda:[[],[]]); rows=[[] for _ in range(n)]
    part={}
    for p in range(n):
        for j in (p//2,(p//2+1)%m):
            sizes=(15,5) if p%2==0 else (5,15)
            for s,k in enumerate(sizes):
                for i in range(k):
                    v=(p,j,s,i)
                    hist[j][s].append(v); rows[p].append(v); part[v]=p
    adj={v:set() for v in part}
    def edge(a,b):
        adj[a].add(b);adj[b].add(a)
    for j,(a,b) in hist.items():
        assert len(a)==len(b)==2*d
        for i,u in enumerate(a):
            for t in range(d-1):
                edge(u,b[(i+t)%(2*d)])
    remove=set()
    for j in range(m-1):
        u=(2*j,j,0,0); v=(2*(j+1),j+1,0,1)
        edge(u,v); remove.add(u)
    def components(allowed):
        todo=set(allowed); c=[]
        while todo:
            u=todo.pop();seen={u}; q=[u]
            for v in q:
                fresh=todo&adj[v]
                todo-=fresh; seen|=fresh;q.extend(fresh)
            c.append(seen)
        return c
    assert max(map(len,adj.values()))==d and len(components(part))==1
    assert len({part[v] for v in remove})==m-1
    left=components(set(part)-remove)
    assert sorted(map(len,left))==[4*d-1]*(m-1)+[4*d]
    assert all(len({v[1] for v in q})==1 and len({v[0] for v in q})==4 for q in left)
    assert all(a[2]!=b[2] for a in (set(part)-remove) for b in adj[a] if b not in remove)
    reg=[Counter((v[1],v[2]) for v in row if v not in remove) for row in rows]
    for w in reg:
        assert len(w)==4
        assert sorted(w.values()) in ([5,5,15,15],[5,5,14,15])
    # Ratio argument 70≤g²≤75 and each row touches exactly two blocks.
    assert 70*9>=625 and 70*20**2>75*19**2 and 80*10 < 21*39
    quotient={tuple(sorted((part[u],part[v]))) for u in adj for v in adj[u] if part[u]!=part[v]}
    data=(n,d,reg,sorted(map(len,left)),len(quotient))
    return (data, rows, adj) if detail else data

def two_counts(reg):
    pc=[[j for j in range(len(reg)//2) if w[j,0]] for w in reg]
    g=0
    for f in product(*pc):
        factor=1
        for j in set(f):
            ix=[i for i,k in enumerate(f) if k==j]
            factor*=prod(reg[i][j,0] for i in ix)+prod(reg[i][j,1] for i in ix)
        g+=factor
    h=0
    for route in product(*(tuple(w) for w in reg)):
        if len(set(route))!=len({j for j,s in route}):
            continue
        h+=prod(w[c] for w,c in zip(reg,route))
    assert g==h
    return g

def exact_six(rows, adj):
    def choices(part_sets):
        return [t for t in product(*part_sets)
                if t[0] not in adj[t[1]] and t[0] not in adj[t[2]]
                and t[1] not in adj[t[2]]]
    right=choices(rows[3:])
    raw={v:bytearray((len(right)+7)//8) for r in rows[3:] for v in r}
    for i,t in enumerate(right):
        for v in t:
            raw[v][i//8]|=1<<(i%8)
    masks={v:int.from_bytes(bits,"little") for v,bits in raw.items()}
    forbid={}
    for row in rows[:3]:
        for v in row:
            mask=0
            for u in adj[v]:
                mask |= masks.get(u,0)
            forbid[v]=mask
    left=choices(rows[:3])
    return len(left),len(right),sum(len(right)-(forbid[a]|forbid[b]|forbid[c]).bit_count()
                                    for a,b,c in left)

def amgm_tests():
    rng=Random(3302)
    ncheck=0
    for n in range(2,7):
        for trial in range(20):
            m=rng.randrange(1,4)
            a=[[rng.randrange(1,5) for _ in range(m)] for _ in range(n)]
            b=[[rng.randrange(1,5) for _ in range(m)] for _ in range(n)]
            left=right=0
            for f in product(range(m),repeat=n):
                actual=1
                for j in set(f):
                    indices=[i for i,jj in enumerate(f) if j==jj]
                    actual*=prod(a[i][j]**2 for i in indices)+prod(b[i][j]**2 for i in indices)
                lower=2**len(set(f))*prod(a[i][j]*b[i][j] for i,j in enumerate(f))
                assert actual>=lower
                left+=actual
                right+=lower
                ncheck+=1
            assert left>=right
    return ncheck

if __name__=="__main__":
    assert 200*19**4 < 11*40**4
    assert 2**34*5**120 > 6**120
    assert 70*9>=625 and 70*20**2>75*19**2 and 80*10 < 21*39
    for m in range(3,8):
        n,d,rows,sizes,quotient=fixture(m)
        w=two_counts(rows) if m<=5 else None
        if w is not None:
            assert w>2*d**n
        print(n,d,sizes,quotient,w)

    data, rows,adj=fixture(detail=True)
    left,right,value=exact_six(rows,adj)
    assert (left,right,value)==(44169,44195,826765190)
    assert exact_six([rows[i] for i in (0,2,4,1,3,5)],adj)[2]==value
    assert value>=two_counts(data[2])
    print("Exact original six-part graph (half-tuples and full count):",left,right,value)
    print("Independent AMGM choice profiles (positive square inputs):",amgm_tests())
