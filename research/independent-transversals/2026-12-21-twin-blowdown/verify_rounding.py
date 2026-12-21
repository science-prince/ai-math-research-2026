"""Exact reallocation and C24 witness checks. Python standard library only."""
from itertools import product
from math import prod
from random import Random

r = Random(24117)
n = 12
counts = [0, 0, 0]  # graphs, endpoint comparisons, strict first-shore decreases

def transposed(p):
    return [p.index(j) for j in range(n)]

def avail_pref(rows):
    out = []
    for row in rows:
        v = [0]
        for mask in range(1, 1 << n):
            a = mask & -mask
            v.append(v[mask ^ a] + row[a.bit_length() - 1])
        out.append(v)
    return out

def score(a, b, p, prefs):
    aa = [[j for j, z in enumerate(row) if z] for row in a]
    ans = 0
    for x in product(*aa):
        veto = 0
        for k in x:
            veto |= (1 << k) | (1 << p[k])
        ans += prod(a[i][x[i]] for i in range(3)) * prod(sum(row) - B[veto]
              for row, B in zip(b, prefs))
    return ans

def cycle(a, q):
    g = [[] for _ in range(3 + n)]
    for i in range(3):
        for j in range(n):
            if a[i][j] % q:
                g[i].append(3+j)
                g[3+j].append(i)
    assert all(len(x) >= 2 for x in g if x)
    if not any(g):
        return []
    k = next(i for i, nbr in enumerate(g) if nbr)
    path = [k]
    while True:
        prev = path[-2] if len(path) >= 2 else -1
        k = next(j for j in g[path[-1]] if j != prev)
        if k in path:
            C = path[path.index(k):] + [k]
            assert 4 <= len(C)-1 <= 6 and (len(C)-1) % 2 == 0
            return [(min(i, j), max(i, j)-3, (-1)**u)
                    for u, (i, j) in enumerate(zip(C, C[1:]))]
        path.append(k)

def round_one(a, b, p, q):
    pre = avail_pref(b)
    f = score(a, b, p, pre)
    c_tot = [sum(row[j] for row in a) for j in range(n)]
    while C := cycle(a, q):
        m = min((a[i][j] % q if s==1 else q-a[i][j]%q) for i,j,s in C)
        v = min((q-a[i][j] % q if s==1 else a[i][j]%q) for i,j,s in C)
        candidates = [[row.copy() for row in a] for _ in range(2)]
        for W, t in zip(candidates, [-m, v]):
            for i,j,s in C:
                W[i][j] += t*s
            assert all(min(row)>=0 and sum(row)==4*q for row in W)
            assert [sum(row[j] for row in W) for j in range(n)] == c_tot
            assert sum(x%q!=0 for row in W for x in row)<sum(x%q!=0 for row in a for x in row)
        x, y = [score(W, b, p, pre) for W in candidates]
        assert v*x+m*y<=(m+v)*f   # unnormalized simultaneous secant
        f, a = (x, candidates[0]) if x<=y else (y,candidates[1])
        counts[1]+=1
    return f, a

def random_placement(q):
    u = [j for j in range(n) for _ in range(q)]
    r.shuffle(u)
    return [[u[4*q*i:4*q*(i+1)].count(j) for j in range(n)] for i in range(3)]

for case in range(180):
    q = 2+(case%5)
    a, b = random_placement(q), random_placement(q)
    p=list(range(n));r.shuffle(p)
    ip=transposed(p)
    first=score(a,b,p,avail_pref(b))
    assert first==score(b,a,ip,avail_pref(a))
    mid,A=round_one(a,b,p,q)
    last,B=round_one(b,A,ip,q)
    assert first>=mid>=last>=128*q**6
    aa = [[[j for _ in range(z//q)] for j,z in enumerate(row)] for row in A]
    bb = [[[j for _ in range(z//q)] for j,z in enumerate(row)] for row in B]
    a2=[[x for ys in row for x in ys] for row in aa]
    b2=[[x for ys in row for x in ys] for row in bb]
    direct=sum(not any(y in (x,p[x]) for x in xs for y in ys)
               for xs in product(*a2) for ys in product(*b2))
    assert direct*q**6==last
    counts[0]+=1
    counts[2]+=(first>mid)

lc=list(map(int,"001020111222"));rc=list(map(int,"221001220011"))
p=list(range(1,n))+[0];ip=transposed(p)
L=[[i for i in range(n) if lc[i]==a] for a in range(3)]
R=[[i for i in range(n) if rc[i]==a] for a in range(3)]
assert all(len(row)==4 for row in L+R)
assert len({(lc[i],rc[j]) for i in range(n) for j in [i,p[i]]})==9
for own,other,m in [(L,rc,p),(R,lc,ip)]:
    for row in own:
        assert any(other[i]==other[m[i]] for i in row)
        assert any(other[i]!=other[m[i]] for i in row)
witness=sum(not any(j in (i,p[i]) for i in xx for j in yy)
            for xx in product(*L) for yy in product(*R))
assert witness==454
print(f"{counts[0]} two-shore rounding fixtures; {counts[1]} exact endpoint secants; "
      f"{counts[2]} strict first-shore improvements; 180 independent direct count replays")
print("Single C24 witness (L=001020111222, R=221001220011): 454; "
      "all nine part pairs; every part has both dedicated and mixed vertices.")
