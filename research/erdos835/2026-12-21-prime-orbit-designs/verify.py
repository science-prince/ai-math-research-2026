"""Exact checks of invariant Johnson quotient patterns only; no full coloring."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt
from functools import reduce

def mask(it):
    return sum(1 << i for i in it)

def subsets(n,k):
    return tuple(mask(x) for x in combinations(range(n), k))

def hit(s, B):
    return sum(s & b == s for b in B)

def submasks(b):
    a=b
    while True:
        yield a
        if not a: return
        a=(a-1)&b

def parity(p):
    return sum(x>y for x,y in combinations(p,2))%2

def apply_mask(p,m):
    return mask(i for j,i in enumerate(p) if m>>j&1)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def exact_power(n,p):
    while n%p==0:
        n//=p
    return n==1

def incidence_audit(m,a,q,c):
    """Compare all invariant incidences with independently computed actual lambda_s mod q."""
    k=m*q+a; p=k+1; cf=a+1
    assert prime(p)
    mac=subsets(2*m,m); fix=subsets(2*a,a)
    table=Counter()
    for C,A in product(mac,fix):
        label=c(C,A)
        assert 0<=label<cf
        for T,U in product(submasks(C),submasks(A)):
            table[T,U,label]+=1
    audit=0
    for T,U in product(range(1<<(2*m)),range(1<<(2*a))):
        j,f=T.bit_count(),U.bit_count()
        s=j*q+f
        if s>=k: continue
        e,r=divmod(comb(2*k-s,k-s),p)
        assert not r
        # Compare actual binomial first, without assuming the single-digit formula.
        for h in range(cf):
            assert table[T,U,h]%q==e%q,(m,a,q,T,U,h,table[T,U,h],e)
            audit+=1
    return audit

def q5_systems():
    all3=set(subsets(6,3)); A2=subsets(6,2)
    anchors=[b for b in all3 if b&1]
    designs=set()
    for bits in product(range(2),repeat=len(anchors)):
        B=frozenset((63-b) if t else b for b,t in zip(anchors,bits))
        if all(hit(s,B)==2 for s in A2): designs.add(B)
    assert len(designs)==12
    rep=min(designs,key=lambda S:tuple(sorted(S)))
    S=Counter()
    for p in permutations(range(6)):
        B=frozenset(apply_mask(p,t) for t in rep)
        S[B]+=1
        if B==rep:
            assert parity(p)==0
        elif B==all3-rep:
            assert parity(p)==1
    assert set(S)==designs and set(S.values())=={60}
    audit=incidence_audit(3,1,5,lambda C,A:int(C not in rep)^(A==2))
    print('q5: 12 labelled (6,3,2) half-designs in one orbit; sign preserves/switches; full congruences',audit)

def factclass(a):
    # Pair partitions of four points, labelled by the mate of 0.
    S=a if a&1 else 15^a
    return (S^1).bit_length()-2

def q7_systems():
    P=list(permutations(range(3)))
    latin=[L for L in product(P,repeat=3) if all(set(a)=={0,1,2} for a in zip(*L))]
    assert len(latin)==12
    base=tuple(tuple((i+j)%3 for j in range(3)) for i in range(3))
    good=[]
    for a,b,c in product(P,repeat=3):
        if all(base[a[i]][b[j]]==c[base[i][j]] for i in range(3) for j in range(3)):
            assert len({parity(a),parity(b),parity(c)})==1
            good.append((a,b,c))
    assert len(good)==18
    for p in permutations(range(4)):
        induced=tuple(factclass(apply_mask(p,b)) for b in (3,5,9))
        assert parity(p)==parity(induced)
    audit=incidence_audit(2,2,7,lambda C,A:base[factclass(C)][factclass(A)])
    print('q7: 12 Latin squares, 18 base autotopisms, parity constraint; full congruences',audit)

def q3_steiner():
    # Explicit inversive S(3,4,10): orbit of P^1(F_3) inside P^1(F_9),
    # with coordinates u+v*i, i^2=-1 over F_3.
    V=range(10); all10=(1<<10)-1
    def add(a,b): return (a%3+b%3)%3+3*((a//3+b//3)%3)
    def mul(a,b):
        x,y=a%3,a//3; v,w=b%3,b//3
        return (x*v-y*w)%3+3*((x*w+y*v)%3)
    inv=[0]+[next(b for b in range(1,9) if mul(a,b)==1) for a in range(1,9)]
    def mob(x,a,b,c,d):
        p,q=(a,c) if x==9 else (add(mul(a,x),b),add(mul(c,x),d))
        return 9 if q==0 else mul(p,inv[q])
    S={mask(mob(x,a,b,c,d) for x in (0,1,2,9))
       for a,b,c,d in product(range(9),repeat=4) if mul(a,d)!=mul(b,c)}
    assert len(S)==30 and all(hit(A,S)==1 for A in subsets(10,3))
    color={min(S):0}; stack=list(color)
    for x in stack:
        for y in S:
            if x&y:continue
            if y not in color:
                color[y]=1-color[x]
                stack.append(y)
            assert color[x]!=color[y]
    assert len(color)==30
    V5=subsets(10,5); V4=subsets(10,4)
    forced={B:color[A] for A in S for B in V5 if A&B==A}
    assert len(forced)==180 and all(forced[B]!=forced[all10^B] for B in forced)
    pairs=[b for b in V5 if b&1 and b not in forced]
    pi={b:i for i,b in enumerate(pairs)}
    assert len(pairs)==36
    rows=[]
    for A in V4:
        if A in S: continue
        want=3; coeff=[]
        for B in V5:
            if A&B!=A: continue
            if B in forced: want-=forced[B]
            elif B in pi: coeff.append((pi[B],1))
            else: coeff.append((pi[all10^B],-1)); want-=1
        rows.append((want,coeff))
    solutions=[]
    def rec(x):
        while True:
            change=False
            for b,c in rows:
                left=b-sum(s*x[i] for i,s in c if x[i]!=-1)
                free=[(i,s) for i,s in c if x[i]==-1]
                lo=sum(min(0,s) for i,s in free)
                hi=sum(max(0,s) for i,s in free)
                if not lo<=left<=hi: return
                if free and left in (lo,hi):
                    for i,s in free: x[i]=int((left==hi)==(s>0))
                    change=True
            if not change: break
        if -1 not in x:
            solutions.append(x)
            return
        i=x.index(-1)
        for t in (0,1):
            y=x[:]; y[i]=t; rec(y)
    rec([-1]*len(pairs))
    assert len(solutions)==2
    assert all(x!=y for x,y in zip(*solutions))
    for x in solutions:
        assign=forced.copy()
        for m,h in zip(pairs,x):assign[m]=h;assign[all10^m]=1-h
        assert len(assign)==252 and sum(assign.values())==126
        assert all(assign[b]!=assign[all10^b] for b in assign)
        B={b for b in assign if assign[b]}
        D={A:hit(A,B) for A in V4}
        assert set(A for A,d in D.items() if d!=3)==S
        assert Counter(D.values())==Counter({0:15,3:180,6:15})
        audit=incidence_audit(5,1,3,lambda C,A:assign[C]^(A==2))
    print('q3: sharp 30 monochromatic stars in modular model; two completions of one SQS bipartition; full congruences',audit)

def arithmetic():
    for m in range(1,251):
        gs=reduce(gcd,(comb(m+t,t) for t in range(1,m+1)))
        expect=next((p for p in range(2,m+2) if prime(p) and exact_power(m+1,p)),1)
        assert gs==expect
    bad=[]
    for k in range(3,111):
        if not prime(k+1):continue
        for q in range(3,k+2,2):
            if not prime(q):continue
            m,a=divmod(k,q); r=a+1
            if not m or not 1<=2*a<q or not prime(r):continue
            if q>m+1 or ((m+1)%r==0 and q>(m+1)//r):
                if not exact_power(m+1,r): bad.append((k,q,m,a))
    assert len(bad)==31
    assert bad[:3]==[(30,7,4,2),(30,13,2,4),(36,7,5,1)]
    assert (78,7,11,1) in bad
    print('31 eliminated point-cycle profiles with k<=110 and prime fixed-side r; first examples',bad[:3])
    print('Binomial gcd exactly matches prime-power test for m=1..250.')

if __name__=='__main__':
    q5_systems()
    q7_systems()
    q3_steiner()
    arithmetic()
