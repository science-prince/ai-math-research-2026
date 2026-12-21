from functools import lru_cache
from itertools import combinations, product

def path_edges(e, reflect=0, cycle=False):
    E=[]
    for i in range(e):
        j=(i+1)%e if cycle else i+1
        E.append((i//2,j//2) if (i+reflect)%2==0 else (j//2,i//2))
    return E

# All allowable palette choices for a prescribed small bipartite incidence
# component when S is the complement of its line graph. This exact recursion
# is independent of the path-pairing proof. A block spanning two cells is legal
# iff the cells share an old label. A retained old label is used at most once.
def pareto(vals):
    lsmall=1000
    out=[]
    for l,r in sorted(set(vals)):
        if r<lsmall:
            out.append((l,r))
            lsmall=r
    return tuple(out)

@lru_cache(None)
def exact(e, cycle, flip):
    E=path_edges(e, flip, cycle)
    # Check representation (edge indices unique; cycles even).
    assert len(set(E)) == e, (e,cycle,flip,E)
    L={v:1<<i for i,v in enumerate(sorted({l for l,r in E}))}
    R={v:1<<i for i,v in enumerate(sorted({r for l,r in E}))}
    @lru_cache(None)
    def recurse(M,lold,rold):
        if not M: return ((0,0),)
        a=(M&-M).bit_length()-1
        la,ra=E[a]
        groups=[(1<<a,L[la],R[ra])]
        for j in range(a+1,e):
            if not (M>>j)&1: continue
            lj,rj=E[j]
            if la==lj: groups.append(((1<<a)|(1<<j),L[la],0))
            if ra==rj: groups.append(((1<<a)|(1<<j),0,R[ra]))
        q=[]
        for m,l,r in groups:
            for x in (l,0) if l and not (lold&l) else (0,):
                for y in (r,0) if r and not (rold&r) else (0,):
                    q.extend((p+(not x),z+(not y)) for p,z in recurse(M^m,lold|x,rold|y))
        return pareto(q)
    return recurse((1<<e)-1,0,0)

def combine(profile,s):
    possible={(0,0)}
    for e,cy,f in profile:
        a=exact(e,cy,f)
        possible={(l+x,r+y) for l,r in possible for x,y in a if l+x<=s and r+y<=s}
        if not possible: return False
    return bool(possible)

def components(es):
    incidence={}
    for i,(l,r) in enumerate(es):
        incidence.setdefault((0,l),[]).append(i)
        incidence.setdefault((1,r),[]).append(i)
    if max(map(len,incidence.values()),default=0)>2: return None
    undone=set(range(len(es))); out=[]
    while undone:
        seen=set(); verts=set(); pending=[min(undone)]
        while pending:
            i=pending.pop()
            if i in seen: continue
            seen.add(i); undone.remove(i)
            l,r=es[i]
            for u in ((0,l),(1,r)):
                verts.add(u)
                pending+=incidence[u]
        ep=[side for side,label in verts if len(incidence[(side,label)])==1]
        cyclic=not ep
        direction=0 if cyclic or 0 in ep else 1
        out.append((len(seen),cyclic,direction))
    return out

bb=list(product(range(4),repeat=2))
checked=0; blocked=0
for m in range(1<<16):
    if m.bit_count()>6: continue
    p=components([e for i,e in enumerate(bb) if m>>i&1])
    if p is None: continue
    no=m.bit_count()==6 and all((l==2 and not c) or (l==4 and c) for l,c,f in p)
    assert combine(p,1) != no, (m,p)
    checked+=1; blocked+=no
print('Independent exact four-by-four incidence masks:',checked,'nongluable:',blocked)

# Profile test for larger budgets: exact component Pareto sets and a separate
# convolution, not the constructive near-balance proof in the write-up.
types=[(e,c,f) for e in range(1,10) for c in (0,1)
       if not c or (e>=4 and e%2==0) for f in ((0,) if c else (0,1))]
types=sorted(types)
def profiles(total, idx=0):
    if not total:
        yield []; return
    for j in range(idx,len(types)):
        p=types[j]
        if p[0]>total: break
        for tail in profiles(total-p[0],j):
            yield [p]+tail
scanned=0; obstructions=0
for s in range(1,7):
    for p in profiles(4*s+2):
        no=all((l==2 and not c) or (l==4 and c) for l,c,f in p)
        assert combine(p,s) != no, (s,p)
        scanned+=1; obstructions+=no
print('Larger exact-size component profiles:',scanned,'nongluable:',obstructions)

# Freeze a palette attachment and then validate its boundary partition without
# reference to the table of arithmetic costs in the proof.
def validate(e,cycle,flip, omitted):
    E=path_edges(e,flip,cycle)
    order=[i for i in range(e) if i not in omitted]
    usedL=set(); usedR=set()
    def submit(g,l,r):
        if l is not None:
            assert all(E[x][0]==l for x in g) and l not in usedL
            usedL.add(l)
        if r is not None:
            assert all(E[x][1]==r for x in g) and r not in usedR
            usedR.add(r)
    for i in omitted: submit([i],*E[i])
    count=[0,0]
    groups=[]
    while order:
        a=order.pop(0); b=order.pop(0); groups.append((a,b))
    for a,b in groups:
        la,ra=E[a]; lb,rb=E[b]
        if la==lb:
            submit([a,b],la,None); count[1]+=1
        else:
            assert ra==rb
            submit([a,b],None,ra); count[0]+=1
    return tuple(count)

long=0
for e in range(3,105):
    for flip in (0,1):
        if e%2:
            for j in range((e-1)//2+1):
                x=validate(e,False,flip,[2*j]); assert sum(x)==(e-1)//2
                assert sorted(x)==sorted((j,(e-1)//2-j))
                long+=1
        elif e>=4:
            m=e//2-1
            for j in range(1,m+1):
                x=validate(e,False,flip,[0,2*j+1]); assert sorted(x)==sorted((j,m-j))
                long+=1
            if e>=6:
                for j in range(1,m):
                    x=validate(e,True,flip,[0,2*j+1]); assert sorted(x)==sorted((j,m-j))
                    long+=1
print('Literal path/cycle constructions:',long)

# Triples of removal components: their residual balanced options are checked
# by the same independent component allocation, across all small boundaries.
triples=0
for s in range(2,17):
    for q in range(s+1):
        p=2*s+1-2*q
        for i in range(4):
            j=3-i
            if i>p or j>q: continue
            for f in range(p-i+1):
                residual=[(2,0,0)]*f+[(2,0,1)]*(p-i-f)+[(4,1,0)]*(q-j)+[(3,0,0)]*j
                assert combine(residual,s-1)
                triples+=1
print('Independent three-component removal profiles:',triples)

# Literal equality-structure graphs from the degree proof. This does not
# assert those graphs are counterexamples: all must meet the fresh-S escape.
degree_fixtures=0
for s in range(3,24,2):
    d=(s+1)//2
    for q in range(d,s+1):
        p=2*s+1-2*q
        blocks=[4]*q+[2]*p
        sizes={idx:t for idx,t in enumerate(blocks)}
        V=[(i,j) for i,t in enumerate(blocks) for j in range(t)]
        def adj(x,y):
            i,j=x; k,h=y
            if (i<d)!=(k<d): return False
            if i!=k: return True
            return i>=d and sizes[i]==4 and abs(j-h)==2
        deg={x:sum(adj(x,y) for y in V) for x in V}
        assert max(deg.values())==2*s-2
        for x,y,z in combinations(V,3):
            if len({x[0],y[0],z[0]})==3:
                assert adj(x,y) or adj(y,z) or adj(x,z)
        offs={}
        r=0
        for i in range(d,len(blocks)):
            offs[i]=r; r+=blocks[i]//2
        assert r==s and d<=s
        def col(x):
            i,j=x
            return i if i<d else offs[i]+j//2
        assert all(not adj(x,y) or col(x)!=col(y) for x,y in combinations(V,2))
        degree_fixtures+=1
print('Sparse degree-equality layout positive controls:',degree_fixtures)
