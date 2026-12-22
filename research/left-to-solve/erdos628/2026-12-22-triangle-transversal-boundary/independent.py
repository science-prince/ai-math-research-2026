"""Independent equality replay: permute graph templates, then check orbit coverage.

This implementation does not import or execute the first replay. It uses triangular
edge positions and inclusion-exclusion, not the first replay's graph-color search.
"""
from functools import lru_cache
from itertools import combinations, permutations, product

N, C = 12, 5
EDGES = tuple(combinations(range(N),2))
def bit(i,j):
    if i>j:i,j=j,i
    return 1 << (j*(j-1)//2+i)
def mask(E):
    return sum(bit(i,j) for i,j in E)
def trans(m,p):
    return mask((p[i],p[j]) for i,j in EDGES if m&bit(i,j))
def cycle(v):
    return tuple(zip(v, v[1:]+v[:1]))
CASES = {
    6: (
        (623900986532046928,320,(0,1,2)),
        (2495639062048841858,320,(0,1,3)),
        (36893494034289170066,16,(0,1,10)),
        (36929557946960712336,160,(0,1,2)),
        (36893494034297432402,16,(0,1,10)),
        (36929557946968975632,160,(0,1,2)),
    ),
    7: ((36893489333975385360,32,(0,1,2)),),
}

def partitions(b):
    if b==6:
        return ((range(3),range(3,8)),(range(3),range(3,6),range(6,8)))
    return tuple((range(0,2), range(2,4), range(4,6), range(6,8)) for _ in (0,))

def local_patterns(b):
    S=set()
    for typ in partitions(b):
        typ=tuple(tuple(c) for c in typ)
        assert sorted(i for c in typ for i in c)==list(range(8))
        E=tuple(e for c in typ for e in (cycle(c) if len(c)>2 else (c,)))
        for p in permutations(range(8)):
            owner=[0]*8
            for i,comp in enumerate(typ):
                for c in comp:owner[p[c]]=i
            if any(owner[k]==owner[k+1] for k in (0,2,4)):continue
            S.add(mask((p[i],p[j]) for i,j in E))
    return S

def whole(b):
    windows=[tuple(x for x in range(N) if x//2 not in (e,(e+1)%C))
             for e in range(C)]
    regs=[mask(combinations(W,2)) for W in windows]
    paths=local_patterns(b)
    opts=[tuple(trans(m,W) for m in paths) for W in windows]
    # trans uses EDGES on 12 positions; the local mask has no bit >=28,
    # so only its eight-vertex edge positions are accessed in W.
    result=set()
    sizes=[0]*6
    # Deliberately traverse in a different window order from replay.py.
    def go(global_m, known, done):
        sizes[len(done)]+=1
        if len(done)==5:
            result.add(global_m)
            return
        W=min((i for i in (2,4,1,3,0) if i not in done),
              key=lambda i: -((known&regs[i]).bit_count()))
        shared=known&regs[W]
        for out in opts[W]:
            if ((global_m^out)&shared)==0:
                go(global_m|out,known|regs[W],done+(W,))
    go(0,0,())
    return len(paths),result,sizes

def model(m):
    def e(i,j):
        if i==j:return False
        if i<12 and j<12:return not m&bit(i,j)
        if i>=12 and j>=12:return (i-j)%5 in (1,4)
        u,c=sorted((i,j))
        return u//2!=c-12
    return e

def orbit(m):
    O=set()
    base=model(m)
    for d,s,t in product((1,-1),range(5),range(64)):
        p=tuple((2*((d*(i//2)+s)%5)+(i%2))^((t>>(i//2))&1)
                if i<10 else i^((t>>5)&1) for i in range(12))
        z=trans(m,p)
        q=p+tuple(12+(d*i+s)%5 for i in range(5))
        assert sorted(q)==list(range(17))
        new=model(z)
        assert all(base(i,j)==new(q[i],q[j]) for i,j in combinations(range(17),2))
        O.add(z)
    return O

def exact_cover_count(m,b,T):
    adj=model(m)
    assert all(adj(i,j) for i,j in combinations(T,2))
    V=tuple(i for i in range(17) if i not in T)
    # Number of ordered (b-1)-tuples of independent sets whose union is all V.
    # They may overlap: existence of such a cover is equivalent to colorability.
    near=[sum(1<<j for j,u in enumerate(V) if adj(v,u)) for v in V]
    I=[0]*(1<<len(V)); I[0]=1
    total=0
    for s in range(len(I)):
        if s:
            p=s&-s; rest=s^p; j=p.bit_length()-1
            I[s]=I[rest]+I[rest&~near[j]]
        sign=1 if (len(V)-s.bit_count())%2==0 else -1
        total+=sign*I[s]**(b-1)
    return total

def main():
    for b,local,n in ((6,220,992),(7,68,32)):
        actual,models,sizes=whole(b)
        assert actual==local and len(models)==n
        certified=set()
        for rep,expected,T in CASES[b]:
            O=orbit(rep)
            assert len(O)==expected and O.isdisjoint(certified)
            certified|=O
            v=exact_cover_count(rep,b,T)
            assert v==0
            print('b=',b,'representative=',rep,'orbit=',len(O),'triangle=',T,'cover count=',v)
        assert certified==models
        print('b=',b,'local masks=',actual,'globally enumerated=',len(models),
              'DFS nodes by depth=',sizes,'union of independently verified orbits=',len(certified))

if __name__=='__main__':
    main()

