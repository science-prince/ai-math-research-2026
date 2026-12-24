from collections import defaultdict
from itertools import product
from math import gcd

def reps(p):
    return [x for x in range(1,p) if gcd(x,p)==1]

def band(x,m,p):
    return (m*x)//p

def weighted(a,x):
    return sum(c*t for c,t in zip(a,x))

def replay_transfer():
    covered=large=small=quad=solutions=0
    largest=0
    for p in range(5,37):
        R=reps(p)
        for a in product(range(-4,5),repeat=3):
            C=sum(a)
            m=sum(map(abs,a))-1
            if m<1 or C%p==0:
                continue
            covered+=1
            if p<=m:
                assert len(R)==len(set(R)) and all(x<m for x in R)
                assert all(weighted(a,(x,x,x))%p!=0 for x in R)
                small+=1
                continue
            large+=1
            groups=defaultdict(list)
            N=sum(-u for u in a if u<0)
            for x in R:
                j=band(x,m,p)
                assert 0<=j<m and 0<(m*x)%p<p
                qj=(j*C-N+m)//m
                assert C*x-p*qj!=0
                groups[j].append(x)
            for j,V in groups.items():
                qj=(j*C-N+m)//m
                # Independent direct tuple congruence, then recompute the lifted integer identity.
                for x in product(V,repeat=3):
                    quad+=1
                    T=weighted(a,x)
                    if T%p==0:
                        solutions+=1
                        largest=max(largest,abs(T//p))
                        assert T==p*qj
                        y=[C*v-p*qj for v in x]
                        assert all(y) and weighted(a,y)==0
    print("general transfer: modulus/coefficient cases",covered,"large",large,"small",small)
    print("general transfer: tuples checked",quad,"modular solutions",solutions,"max abs quotient",largest)

def chi(n):
    assert n
    n=abs(n)
    e=0
    while n%2==0:
        n//=2
        e+=1
    return e%3

def c13(x,p):
    # Direct independent implementation of the five half-open interval colors.
    if 5*x<p: w,q,off=0,0,0
    elif 25*x<12*p: w,q,off=1,1,3
    elif 25*x<13*p: return 6,2,None
    elif 5*x<4*p: w,q,off=3,2,7
    else: w,q,off=4,3,10
    return off+chi(3*x-p*q),w,q

def replay_124():
    pairs=triples=pcount=0
    cmax=0
    for p in range(5,212):
        if p%3==0:
            continue
        pcount+=1
        R=reps(p)
        Cs={x:c13(x,p) for x in R}
        cmax=max(cmax,len({u[0] for u in Cs.values()}))
        assert all(0<=v[0]<13 for v in Cs.values())
        reverse=defaultdict(list)
        for z in R:reverse[(4*z)%p].append(z)
        for x,y in product(R,repeat=2):
            pairs+=1
            for z in reverse[(2*y-x)%p]:
                triples+=1
                assert (x-2*y+4*z)%p==0
                cx,j,q=Cs[x]
                cy,k,r=Cs[y]
                cz,l,s=Cs[z]
                if j==k==l:
                    assert j!=2 and q==r==s==(x-2*y+4*z)//p
                    assert (3*x-p*q)-2*(3*y-p*q)+4*(3*z-p*q)==0
                assert not(cx==cy==cz)
    print("13-color replay: moduli",pcount,"unit pairs",pairs,"solution triples",triples,"max colors used",cmax)
    scans=0
    for p in range(5,502,2):
        A=[t+(-2*t)%p+(4*t)%p for t in range(1,p)]
        scans+=len(A)
        m=p//4+1
        assert min(A)==A[m-1]==3*m
    print("positive lifts: odd moduli 5..501; multipliers checked",scans)
    count=0
    for p in (17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197):
        assert p%3==2
        n=p-1
        cycle=[1]
        for _ in range(n+1):
            cycle.append((-2*cycle[-1])%p)
        assert cycle[n]==cycle[0] and n%3!=0
        for j in range(n):
            x,y,z=cycle[j:j+3]
            assert gcd(x,p)==gcd(y,p)==gcd(z,p)==1
            assert (y+2*x)%p==0 and (-z+4*x)%p==0
            count+=1
    print("three-color obstruction: 21 fixed primes, forced adjacent/skip pairs",count)
    for m in range(1,7):
        candidates=defaultdict(set)
        for x,y,z in product(range(1,31),repeat=3):
            j=band(x,m,31)
            if j==band(y,m,31)==band(z,m,31) and (x-2*y+4*z)%31==0:
                candidates[j].add((x-2*y+4*z)//31)
        assert (max(map(len,candidates.values()),default=0)>1)==(m<6)
    print("p=31: equal widths 1..5 ambiguous; six bands single-anchor")

if __name__=="__main__":
    replay_transfer()
    replay_124()
