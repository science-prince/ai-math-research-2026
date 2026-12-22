#!/usr/bin/env python3
"""Independent exact checks: normalized proof, literal tuples, and forest DP."""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

R = Random(192213)

def key(u,v):
    return tuple(sorted((u,v)))

class Instance:
    def __init__(self, n, d, edges):
        self.n, self.d, self.m = n, d, 2*d
        self.e = set(edges)
        N = n*self.m
        self.row = [set() for _ in range(N)]
        self.sup = [set() for _ in range(n)]
        for u,v in self.e:
            assert 0 <= u < v < N
            assert u//self.m != v//self.m  # ignore intrapart edges
            self.row[u].add(v); self.row[v].add(u)
            self.sup[u//self.m].add(v//self.m)
            self.sup[v//self.m].add(u//self.m)
        assert all(len(x) <= d for x in self.row)
    def vertices(self, i):
        return range(i*self.m, (i+1)*self.m)
    def count_literal(self, apex=None):
        domains = [list(self.vertices(i)) for i in range(self.n)]
        if apex is not None:
            domains[apex//self.m] = [apex]
        # Input truth is an explicit list of forbidden unordered vertex pairs.
        return sum(all(u not in pick or v not in pick for u,v in self.e)
                   for pick in product(*domains))
    def count_incremental(self, apex=None):
        domains = [list(self.vertices(i)) for i in range(self.n)]
        if apex is not None:
            domains[apex//self.m] = [apex]
        masks = tuple(sum(1 << i for i in row) for row in self.row)
        @lru_cache(None)
        def go(level, bad):
            if level == self.n:
                return 1
            return sum(
                go(level+1, ((bad | masks[v]) >> ((level+1)*self.m)) << ((level+1)*self.m))
                for v in domains[level] if not bad >> v & 1)
        return go(0,0)
    def forest(self, apex, cond):
        """Returns components with roots chosen by maximum forbidden count, or None."""
        labels = set(range(self.n))-{apex}
        ret = []
        while labels:
            u=min(labels)
            S, q={u}, [u]
            for v in q:
                for w in self.sup[v] & labels - S:
                    S.add(w); q.append(w)
            if sum(len(self.sup[v] & S) for v in S) != 2*(len(S)-1):
                return None
            labels -= S
            root = max(S, key=lambda z:(cond[z],-z))
            children = {z:[] for z in S}
            q, seen = [root], {root}
            for v in q:
                for w in sorted(self.sup[v] & S - seen):
                    seen.add(w); q.append(w); children[v].append(w)
            ret.append((root,children))
        return ret
    def apex_check(self, apex, literal=False):
        m,d = self.m,self.d
        total, qualified, Lmin = 0, True, 100000
        for x in self.vertices(apex):
            a = [len(self.row[x] & set(self.vertices(i))) for i in range(self.n)]
            assert sum(a) <= d
            f = self.forest(apex,a)
            if f is None: return None
            L = sum(sum(not v for v in C.values()) for _,C in f)
            Lmin = min(Lmin,L)
            qualified &= L >= 2
            ag = 1
            E = Fraction(1)
            for root,C in f:
                sizesd = {i:Fraction(a[i],d) for i in C}
                s = sum(sizesd.values())
                u = sizesd[root]
                w = (2-u)*prod(1-t for i,t in sizesd.items() if i!=root)
                assert 2*w >= (2-s)**2
                assert sum(max(0,len(z)-1) for z in C.values()) == sum(not z for z in C.values())-1
                base = prod(Fraction(1)-z for i,z in sizesd.items() if i!=root)
                E *= 2**(sum(not z for z in C.values())-1)*(2-u)*base
                @lru_cache(None)
                def below(i,y):
                    if x in self.row[y]: return 0
                    A = [Fraction(a[j],d) for j in C[i]]
                    B = [Fraction(len(self.row[y] & set(self.vertices(j))),d) for j in C[i]]
                    assert sum(B) <= 1
                    assert 2*prod(2-u1-v1 for u1,v1 in zip(A,B)) >= 2**len(A)*prod(1-u1 for u1 in A)
                    return prod(sum(below(j,z) for z in self.vertices(j)
                                    if z not in self.row[y]) for j in C[i])
                ag *= sum(below(root,y) for y in self.vertices(root))
            assert ag >= d**(self.n-1)*E >= d**(self.n-1)*Fraction(2)**(L-2)
            assert ag == self.count_incremental(x)
            if literal: assert ag == self.count_literal(x)
            total += ag
        assert total == self.count_incremental()
        if qualified: assert total >= 2*d**self.n
        return total, Lmin, qualified

def graph_from_support(n,d,E,rng=R,add_more=True):
    E={key(*p) for p in E}
    used=[0]*(2*d*n); z=set()
    for i,j in sorted(E, key=lambda _ : rng.random()):
        z1 = [(u,v) for u in range(2*d*i,2*d*i+2*d) if used[u]<d
              for v in range(2*d*j,2*d*j+2*d) if used[v]<d]
        if not z1: return None
        u,v=rng.choice(z1); z.add((u,v)); used[u]+=1; used[v]+=1
    if add_more:
        cand=[(u,v) for i,j in E for u in range(2*d*i,2*d*i+2*d)
              for v in range(2*d*j,2*d*j+2*d)]
        rng.shuffle(cand)
        for u,v in cand:
            if used[u]<d and used[v]<d and (u,v) not in z and rng.randrange(5)<4:
                z.add((u,v)); used[u]+=1; used[v]+=1
    return Instance(n,d,z)

def matchings_remain(L,m):
    if not L:
        yield ()
    else:
        x,*tail=L
        yield from matchings_remain(tail,m)
        for y in tail:
            if x//m != y//m:
                for M in matchings_remain([z for z in tail if z!=y],m):
                    yield ((x,y),)+M

def pseudoforest(I):
    L=set(range(I.n))
    while L:
        a=min(L); B,q={a},[a]
        for u in q:
            for v in I.sup[u] & L - B:
                q.append(v); B.add(v)
        L -= B
        if sum(len(I.sup[u] & B) for u in B)>2*len(B): return False
    return True

def random_support(n):
    E=set()
    for i in range(2,n):
        if R.randrange(7): E.add(key(i,R.randrange(1,i)))
    # At least one link from every component to the apex, plus extra arbitrary links.
    E.update((0,i) for i in range(1,n) if R.randrange(5)<4)
    return E

def grid():
    def comps(k,b):
        if k==0:
            yield ()
            return
        for a in range(b+1):
            for v in comps(k-1,b-a): yield (a,)+v
    checks=0
    for k in range(1,8):
        for A in comps(k,12):
            u,*O=sorted(A,reverse=True)
            assert 2*(24-u)*prod(12-t for t in O)*12 >= (24-sum(A))**2 * 12**(k-1)
            checks+=1
    return checks

def run():
    apex_total=0; branch=0; incomplete=0; maxleaves=0; pseudo=0
    exact=0; literal=0
    for n in (3,4,5):
        for E in matchings_remain(list(range(2*n)),2):
            I=Instance(n,1,E)
            if pseudoforest(I):
                a=I.count_incremental()
                b=I.count_literal()
                assert a==b>=2
                pseudo+=1
                exact+=a==2
            if n<=5:
                z=I.apex_check(0)
                if z is not None:
                    apex_total+=int(z[2]); incomplete+=int(not z[2])
    for _ in range(480):
        n,d = R.randint(4,8),R.randint(2,4)
        E=random_support(n)
        I=graph_from_support(n,d,E)
        if I is None: continue
        lit = (n<=6 and d<=3 and _<180)
        z=I.apex_check(0,literal=lit)
        assert z is not None
        apex_total+=int(z[2]); incomplete+=int(not z[2]); literal+=lit
        maxleaves=max(maxleaves,z[1])
        branch+=sum(len(S-{0})>=3 for S in I.sup[1:])>0
        if pseudoforest(I):
            assert I.count_incremental()>=2*d**n
            pseudo+=1
    # Deterministic theta support K_{2,4}, tree after deleting label 0.
    for d in range(2,6):
        E={(h,j) for h in [0,1] for j in range(2,6)}
        I=graph_from_support(6,d,E)
        assert I is not None and not pseudoforest(I)
        assert any(len({w//I.m for w in row}) >= 2 for row in I.row)
        t,l,ok=I.apex_check(0,True)
        assert ok and l>=3
        print('theta K2,4: d, count, minimum rooted leaves =',d,t,l)
    # d-regular tight divided cycles, in contrast to the conditional triangle.
    for n,d in [(3,1),(4,2),(5,3),(8,5),(17,2),(31,1)]:
        m=2*d
        E={key(i*m+d+u,((i+1)%n)*m+v) for i in range(n) for u in range(d) for v in range(d)}
        I=Instance(n,d,E)
        assert I.count_incremental()==2*d**n
        if n<6: assert I.count_literal()==2*d**n
        exact+=1
    E={key(x,y) for x in (0,1) for y in (4,8)}
    E|={key(5+i,9+j) for i in range(3) for j in range(3) if (i-j)%3 != 0}
    I=Instance(3,2,E)
    assert I.count_literal(0)==3<4
    assert I.count_literal()==26
    print('triangle: 3 extensions through selected apex vertex (d^(n-1)=4); total 26')
    print('grid scalar checks',grid())
    print('pseudoforest exact controls',pseudo,'tight controls',exact)
    print('apex forest qualified',apex_total,'and other diagnostics',incomplete,
          'random branching controls',branch,'random literal',literal,'max min-leaf',maxleaves)

if __name__ == '__main__': run()
