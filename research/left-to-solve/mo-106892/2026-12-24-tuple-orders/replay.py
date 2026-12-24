from itertools import product, combinations
from collections import Counter

def masks(n):
    E = [(i,j) for i in range(n) for j in range(n)]
    V = tuple(range(1<<(n*n)))
    D = [tuple((i,j) for k,(i,j) in enumerate(E) if z>>k&1) for z in V]
    def profile(x,y):
        return sum(1<<k for k,(i,j) in enumerate(E) if x[i]<y[j])
    def comp(a,b):
        return sum(1<<k for k,(i,j) in enumerate(E)
                   if any((i,u) in D[a] and (u,j) in D[b] for u in range(n)))
    return E,V,D,profile,comp

def prescribed(n,K,profile):
    """Directly label triples; do NOT use the middle-rank or composition test."""
    vals=list(product(range(K),repeat=n))
    bucket=[[profile(x,y) for y in vals] for x in vals]
    return {(A,B,C) for a,row in enumerate(bucket) for b,A in enumerate(row)
            for c,(B,C) in enumerate(zip(bucket[b],row))}

def check_n2():
    n=2; E,V,D,profile,comp=masks(n)
    universes=[set(),*(prescribed(n,K,profile) for K in range(1,6))]
    allposet={(a,b,c) for a,b,c in product(V,repeat=3) if comp(a,b)&c==comp(a,b)}
    antichains = [tuple(x for x in V if z>>x&1) for z in range(1<<16)
                  if all(x&y not in (x,y) for x,y in combinations((x for x in V if z>>x&1),2))]
    assert len(antichains)==168
    score=Counter()
    separating=[]
    positive_poset_tables=set()
    egs= {}
    for F in antichains:
        lift = [any(f&x==f for f in F) for x in V]
        def trans(profs):
            return not any(lift[a] and lift[b] and not lift[c] for a,b,c in profs)
        def irreflexive():
            # All two-element strict partial orders: empty, or one of the two directions.
            return not any(lift[a] for a in (0,2,4))
        seen = tuple(trans(profs) for profs in universes[1:])
        cp = all(lift[comp(a,b)] for a,b in product(F,repeat=2))
        assert cp==trans(allposet)
        rank = all(lift[profile(tuple(min([2*w[j] for j in range(n) if (i,j) in D[a]]+[2*n]) for i in range(n)),
                                tuple(max([2*w[i]+2 for i in range(n) if (i,j) in D[b]]+[0]) for j in range(n)))]
                   for w in product(range(n),repeat=n) for a,b in product(F,repeat=2))
        assert rank==seen[-1]
        lap=(irreflexive(), seen.index(False)+1 if not all(seen) else 0, cp)
        score[lap]+=1
        if lap == (True,0,False): separating.append(F)
        if irreflexive() and cp: positive_poset_tables.add(sum(1<<a for a in V if lift[a]))
        if lap not in egs or (len(F),F)<(len(egs[lap]),egs[lap]):
            egs[lap]=F
    print('triples by K',*[len(p) for p in universes[1:]],'3-layer profiles',len(allposet))
    for k in sorted(score):
        print(k,score[k],egs[k])
    assert separating == [(5,6,10),(3,6,12),(6,11,13)]
    assert sum(v for (irre,fail,_),v in score.items() if irre and fail==0)==42
    assert sum(v for (irre,_,po),v in score.items() if irre and po)==39

    # Unique truth-table restrictions for all Boolean formulas on the realizable masks.
    realizable = sorted({a for a,_,_ in universes[5]})
    msk = {v:1<<i for i,v in enumerate(realizable)}
    irrmask = sum(msk[x] for x in (0,2,4))
    hp = []
    for K in range(1,6):
        trans_rules = set((msk[a]|msk[b],msk[c]) for a,b,c in universes[K]
                          if c not in (a,b))
        hp.append(sum(all((f&ante)!=ante or (f&cons)!=0 for ante,cons in trans_rules)
                      for f in range(1<<len(realizable)) if f&irrmask==0))
    print('chain-only positive families:',separating)
    assert hp == [2048,880,174,55,52] and len(realizable)==14
    p_rules = set(((1<<a)|(1<<b),1<<c) for a,b,c in allposet if c not in (a,b))
    admissible = [f for f in range(1<<16) if f&((1<<0)|(1<<2)|(1<<4))==0
                  and all((f&ante)!=ante or f&cons for ante,cons in p_rules)]
    assert set(admissible) == positive_poset_tables
    extensions = {tuple(bool(f>>a&1) for a in realizable) for f in admissible}
    assert len(admissible)==39 and len(extensions)==26
    print('all-Boolean strict tables by K:',hp,'realizable pair masks:',len(realizable))
    print('all-Boolean strict poset tables:',len(admissible),'distinct chain restrictions:',len(extensions))
    return score,egs


def compress_examples():
    def label(xs,ys,zs):
        u=tuple(sorted(xs+ys))
        from bisect import bisect_left
        return tuple(tuple(bisect_left(u,t) for t in s) for s in (xs,ys,zs))
    def compare(a,b):
        return tuple(i<j for i in a for j in b)
    def check(triple):
        x,y,z=triple
        a,b,c=label(x,y,z)
        assert min(a+b+c)>=0 and max(a+b+c)<=2*len(x)
        assert compare(x,y)==compare(a,b)
        assert compare(y,z)==compare(b,c)
        assert compare(x,z)==compare(a,c)
    cub=list(product(range(8),repeat=2))
    for tt in product(cub,repeat=3): check(tt)
    from random import Random
    rng=Random(420106892)
    for n in range(1,13):
        for _ in range(1000):
            check(tuple(tuple(rng.randrange(4*n)-2*n for _ in range(n)) for _ in range(3)))
    print('all-formula profile-preserving compressions:',len(cub)**3+12000)

def matching_testing(n,K):
    """Literal independent test by evaluating all bijections, then squaring adjacency."""
    ks=range(n)
    from itertools import permutations
    ps=[p for p in permutations(ks) if p!=tuple(ks)]
    ts=tuple(product(range(K),repeat=n))
    adj=[]
    for x in ts:
        mask=0
        for i,y in enumerate(ts):
            if any(all(x[k]<y[p[k]] for k in ks) for p in ps):
                mask|=1<<i
        adj.append(mask)
    assert all((a>>i)&1==0 for i,a in enumerate(adj))
    for i,a in enumerate(adj):
        b=a
        while b:
            h=b&-b
            j=h.bit_length()-1
            if c:=adj[j]&~a:
                return ts[i],ts[j],ts[(c&-c).bit_length()-1]
            b-=h
    return None

def permanent_less(x,y):
    """Subset DP, not the explicit permutation route used by matching_testing."""
    n=len(x)
    dp=[0]*(1<<n)
    dp[0]=1
    for used in range(1,(1<<n)):
        k=used.bit_count()-1
        dp[used]=sum(dp[used^(1<<j)] for j in range(n) if (used>>j&1) and x[k]<y[j])
    return dp[-1]

def sharp_tests():
    for n in (2,3):
        assert matching_testing(n,2*n) is None
        w=matching_testing(n,2*n+1)
        assert w is not None
        print('exact positive-DNF sharp chain threshold n=',n,'known:',2*n+1,'exhaustive witness:',w)
    for n in range(2,16):
        x=tuple(range(0,2*n,2))
        z=tuple(range(2,2*n+2,2))
        y=(3,1,*range(5,2*n,2))
        assert permanent_less(x,y)==permanent_less(y,z)==permanent_less(x,z)==1
        assert not all(a<b for a,b in zip(x,y))
        assert not all(a<b for a,b in zip(y,z))
        assert all(a<b for a,b in zip(x,z))
    print('permanent-DP extreme witness verified n=2..15')

def negative_example():
    E,V,D,profile,comp=masks(3)
    full=V[-1]
    a=profile((2,0,0),(1,1,3))
    b=profile((2,0,0),(1,3,3))
    assert a&b==a and a!=b and b!=full
    assert a == full ^ 3 and b == full ^ 1
    for u,v in product((a,full),repeat=2): assert comp(u,v)==full
    assert all((2,2) in D[u] for u in (a,full))
    print('nonmonotone universally strict truth table: chain witnesses',a,b,full)

def inequalities_tests():
    from random import Random
    rng=Random(13425)
    def eval(n,P):
        E=[(i,j,int(k==2)) for (i,j),k in zip(product(range(n),repeat=2),P) if k]
        # Direct independent assignments.
        ranks=[q for q in product(range(n),repeat=n)
               if all(q[j]>=q[i]+w for i,j,w in E)]
        direct=min((max(q) for q in ranks),default=None)
        # Simultaneous single-edge relaxation from all vertices combines strict and weak arrows.
        d=[0]*n
        for _ in range(n):
            new=d[:]
            for i,j,w in E: new[j]=max(new[j],d[i]+w)
            if new==d: break
            d=new
        else:
            assert direct is None
            return
        assert direct==max(d)
        # Second label construction: count distinguishable predecessor vertices with positive paths.
        cone=[[[i==j,False] for j in range(n)] for i in range(n)]
        for i,j,w in E: cone[i][j][w]=True
        updated=True
        while updated:
            updated=False
            for i,k in product(range(n),repeat=2):
                for l in (0,1):
                    if not cone[i][k][l]: continue
                    for j,w in product(range(n),range(2)):
                        if cone[k][j][w] and not cone[i][j][l|w]:
                            cone[i][j][l|w]=True
                            updated=True
        rr=tuple(sum(cone[i][j][1] for i in range(n)) for j in range(n))
        assert rr in ranks
    for P in product(range(3),repeat=9): eval(3,P)
    for _ in range(1536): eval(4,[rng.randrange(3) for _ in range(16)])
    print('mixed-inequality systems checked:',3**9+1536)

def embedded_2plus2():
    """A concrete finite embedding check of product order vs interval precedence."""
    _,V,D,profile,_=masks(2)
    labels=list(product(range(8),repeat=2))
    wanted={(0,1),(2,3)}
    def seek(F):
        table=[[any(a&profile(x,y)==a for a in F) for y in labels] for x in labels]
        def visit(l):
            if len(l)==4: return [labels[j] for j in l]
            k=len(l)
            for a in range(len(labels)):
                if a in l or table[a][a]: continue
                if all(table[b][a]==((j,k) in wanted) and table[a][b]==((k,j) in wanted)
                       for j,b in enumerate(l)):
                    if p:=visit(l+[a]): return p
            return None
        return visit([])
    a,b=seek((9,)),seek((15,))
    assert a is not None and b is None
    print('2+2 embeds in conjunction of diagonal comparisons:',a,'but not interval precedence')
    
if __name__=='__main__':
    check_n2()
    compress_examples()
    sharp_tests()
    negative_example()
    inequalities_tests()
    embedded_2plus2()
