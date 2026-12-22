"""Independent finite replay for the diamond-closure A109385 stage, stdlib only."""
from collections import deque
from functools import lru_cache
from itertools import permutations
from math import factorial

def bit(f,x):
    return (f>>x)&1

def runs_word(n, word):
    x=0
    while x<=n:
        if not bit(word,x):
            x+=1
            continue
        y=x
        while y<n and bit(word,y+1):
            y+=1
        yield x,y
        x=y+1

def flag_weight(n,a,b):
    return factorial(n)//(factorial(a)*factorial(b-a)*factorial(n-b))

def certificate(n, want_full=True):
    N=1<<n
    T=1<<N
    fact=factorial(n)
    w=[[flag_weight(n,a,b) if a<=b else 0 for b in range(n+1)] for a in range(n+1)]
    sym_word={j:sum(w[a][b] for a,b in runs_word(n,j)) for j in range(1<<(n+1))}
    S=max(sym_word.values())
    cubes=[(a,b) for a in range(N) for b in range(N) if a&b==a]
    idx={p:i for i,p in enumerate(cubes)}
    cube_members=[sum(1<<x for x in range(N) if a&x==a and x&b==x) for a,b in cubes]
    exts=[]
    for a,b in cubes:
        e=[]
        for i in range(n):
            j=1<<i
            if a&j:
                e.append(cube_members[idx[a^j,b]])
            if not b&j:
                e.append(cube_members[idx[a,b|j]])
        exts.append(e)
    proper_squares=[]
    for a in range(N):
        for i in range(n):
            for j in range(i+1,n):
                u,v=1<<i,1<<j
                if a&(u|v)==0:
                    proper_squares.append((a,u,v))
    sqs=[(a,u,v) for a,u,v in proper_squares for u,v in ((u,v),(v,u))]
    sq_lookup={x:i for i,x in enumerate(sqs)}
    incidence=[]
    for p in permutations(range(n)):
        chain=[0]
        for j in p: chain.append(chain[-1]|(1<<j))
        places=[]
        for l in range(n+1):
            for r in range(l,n+1):
                A,B=chain[l],chain[r]
                nxt=None if r==n else chain[r+1]
                prv=None if l==0 else chain[l-1]
                right=left=0
                # Right enlargement adds the right successor bit; left drops the left predecessor bit.
                if nxt is not None:
                    bad=nxt^B
                    for q in range(N):
                        if (A&q)!=A or (q&B)!=q:continue
                        for i in range(n):
                            good=1<<i
                            if good&B and not good&q:
                                right |= 1<<sq_lookup[q,good,bad]
                if prv is not None:
                    good=A^prv
                    for q in range(N):
                        if good&q or (A&(q|good))!=A or (q&B)!=q:continue
                        for j in range(n):
                            bad=1<<j
                            if bad!=good and bad&B and not bad&q:
                                left |= 1<<sq_lookup[q,good,bad]
                places.append((idx[A,B],w[l][r],prv,nxt,left,right))
        incidence.append((chain,places))
    factL=[];factR=[]
    for a,u,v in sqs:
        k=a.bit_count()
        factR.append(fact*((1<<k)*((1<<(n-k-1))-1))//(n-k-1))
        factL.append(fact*(((1<<(k+1))-1)*(1<<(n-k-2)))//(k+1))
    def bad_bits(f):
        return sum(1<<j for j,(a,u,v) in enumerate(sqs)
                   if bit(f,a) and bit(f,a|u) and bit(f,a|u|v) and not bit(f,a|v))
    bad_table=[bad_bits(f) for f in range(T)]
    def translate(f,z):
        o=0
        for x in range(N):
            if bit(f,x):o|=1<<(x^z)
        return o
    def signed_orientation(f):
        G=[[] for _ in range(n)]
        for a,u,v in proper_squares:
            empty=[x for x in (a,a|u,a|v,a|u|v) if not bit(f,x)]
            if len(empty)==1:
                i=u.bit_length()-1;j=v.bit_length()-1
                s=bit(empty[0],i)^bit(empty[0],j)
                G[i].append((j,s));G[j].append((i,s))
        z=[None]*n
        for i in range(n):
            if z[i] is not None:continue
            z[i]=0
            Q=deque([i])
            while Q:
                ix=Q.popleft()
                for j,s in G[ix]:
                    y=z[ix]^s
                    if z[j] is None:
                        z[j]=y;Q.append(j)
                    elif z[j]!=y:return None
        return sum(y<<i for i,y in enumerate(z))
    def binate(f):
        for j in range(n):
            u=1<<j;d={bit(f,a|u)-bit(f,a) for a in range(N) if not a&u}
            if -1 not in d or 1 not in d:return False
        return True
    def prime_flags(f):
        P=0
        for q,c in enumerate(cube_members):
            if (f&c)==c and all((f&e)!=e for e in exts[q]):P|=1<<q
        return P
    def is_symmetric(f):
        return all(bit(f,x)==bit(f,y) for x in range(N) for y in range(x)
                   if x.bit_count()==y.bit_count())
    for word,score in sym_word.items():
        F=sum(1<<x for x in range(N) if bit(word,x.bit_count()))
        assert prime_flags(F).bit_count()==score
    got=fullbin=goodbin=zero=eq=charge_events=0
    for f,D in enumerate(bad_table):
        z=signed_orientation(f)
        oracle=any(not bad_table[translate(f,t)] for t in range(N))
        assert oracle==(z is not None)
        B=binate(f)
        fullbin+=B
        if z is not None:
            got+=1
            goodbin+=B
        P=prime_flags(f)
        if z is not None:
            F=translate(f,z)
            assert not bad_table[F] and prime_flags(F).bit_count()==P.bit_count()
            assert P.bit_count()<=S
            if P.bit_count()==S:
                assert is_symmetric(F)
                eq+=1
        if not want_full:continue
        total=aligned=0
        LD=[0]*len(sqs);RD=[0]*len(sqs)
        for chain,places in incidence:
            cA=0
            for q,a,prv,nxt,le,ri in places:
                if not bit(P,q):continue
                total+=a
                if nxt is not None and bit(f,nxt):
                    allowed=ri&D
                    assert allowed
                    RD[(allowed&-allowed).bit_length()-1]+=a
                    charge_events+=1
                elif prv is not None and bit(f,prv):
                    allowed=le&D
                    assert allowed
                    LD[(allowed&-allowed).bit_length()-1]+=a
                    charge_events+=1
                else:
                    cA+=a
            aligned+=cA
            word=sum(bit(f,x)<<k for k,x in enumerate(chain))
            assert cA<=sym_word[word]<=S
        assert total==fact*P.bit_count()
        assert aligned<=fact*S
        assert total==aligned+sum(LD)+sum(RD)
        assert all(x<=factL[j] and (x==0 or bit(D,j)) for j,x in enumerate(LD))
        assert all(x<=factR[j] and (x==0 or bit(D,j)) for j,x in enumerate(RD))
        assert total<=fact*S+sum(factL[j]+factR[j] for j in range(len(sqs)) if bit(D,j))
        zero+=not D
    print("n",n,"functions",T,"binate",fullbin,"orientable",got,"binate-orientable",goodbin,
          "orientable-maximizers",eq,"dimension bound",S,"defect-charge events",charge_events,flush=True)
    if n==4:
        f=985
        assert binate(f) and signed_orientation(f) is None
        sid={}
        for a,u,v in proper_squares:
            miss=[x for x in (a,a|u,a|v,a|u|v) if not bit(f,x)]
            if len(miss)!=1:continue
            i=u.bit_length()-1;j=v.bit_length()-1
            e=bit(miss[0],i)^bit(miss[0],j)
            assert sid.setdefault((i,j),e)==e
        assert sid[(0,2)]^sid[(0,3)]^sid[(2,3)]==1
        g=6648
        assert not bad_table[g] and binate(g)
        path=(8,12,4,5,7,3,11)
        assert all(bit(g,t) for t in path)
        assert all((a^b).bit_count()==1 for a,b in zip(path,path[1:]))
        assert (8&9)==8 and (9&11)==9 and not bit(g,9)
        print("985: disallowed by triangle 0-2-3-0, no oppositely signed parallel edges")
        print("6648: diamond-closed binate and nonconvex connected truth component",path)

def verify_hybrid():
    """Independently count all product-chain symmetrizations for small fixtures."""
    n=4
    N=1<<n
    boxes=[]
    for lo in range(N):
        for hi in range(N):
            if lo&hi!=lo:continue
            def box(a,b):
                return sum(1<<x for x in range(N) if x&a==a and x&b==x)
            q=box(lo,hi)
            supers=tuple(box(a,b) for a in range(N) for b in range(N)
                         if a&lo==a and hi&b==hi and (a,b)!=(lo,hi))
            boxes.append((q,supers))
    @lru_cache(None)
    def count(f):
        return sum((q&f)==q and all((r&f)!=r for r in sup) for q,sup in boxes)
    good=exam=rescued=eq=0
    for m in (2,3):
        B=1<<m
        E=1<<(n-m)
        PS=list(permutations(range(m)))
        for f in sorted(set(range(0,1<<N,61))|{985,6648}):
            exam+=1
            for z in range(B):
                def F(e,x):
                    return bit(f,(e<<m)|(x^z))
                ok=all(not (F(e,a) and F(e,a|u|v) and F(e,a|u)!=F(e,a|v))
                       for e in range(E) for a in range(B)
                       for u in (1<<i for i in range(m)) for v in (1<<i for i in range(m))
                       if u<v and a&(u|v)==0)
                if ok:break
            else:
                continue
            good+=1
            T=0
            for p in PS:
                q=[0]
                for j in p:q.append(q[-1]|1<<j)
                fnew=sum(1<<((e<<m)|x) for e in range(E) for x in range(B)
                         if F(e,q[x.bit_count()]))
                T+=count(fnew)
            assert T>=len(PS)*count(f)
            eq+=T==len(PS)*count(f)
            if f==985 and m==3:rescued+=1
    assert rescued==1
    print("hybrid",exam,"fixtures,",good,"orientation-compatible,",eq,"average ties;",
          "frustrated four-bit 985 rescued with one distinguished coordinate")

if __name__=="__main__":
    for n in range(1,5):
        certificate(n)
    verify_hybrid()
