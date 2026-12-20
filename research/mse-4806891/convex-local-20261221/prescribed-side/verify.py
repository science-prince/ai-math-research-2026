from itertools import product
from math import isqrt, gcd

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

C = ((0,0),(1,0),(0,1),(1,1))
def four(L,x,y):
    return tuple((x-a*L)**2+(y-b*L)**2 for a,b in C)

def root_mod(z,p,k):
    M=p**k
    z %= M
    if z==0: return 0
    if p==2:
        return next(r for r in range(M) if r*r % M == z)
    v=0
    while z%p==0: z//=p; v+=1
    assert v%2==0
    r=next(r for r in range(1,p) if r*r%p==z%p)
    P=p
    for _ in range(1,k-v):
        r += ((z-r*r)//P * pow(2*r,-1,p)%p)*P
        P *= p
    return r*p**(v//2)

def certify_lift(p,x,y,k=5):
    P=p**k
    Q=four(1,x,y)
    zeros=[i for i,z in enumerate(Q) if z%p==0]
    assert len(zeros)<=2
    G=[(2*(x-C[i][0])%p,2*(y-C[i][1])%p) for i in zeros]
    goals=[p**(2*(j+1)) for j in range(len(zeros))]
    if len(zeros)==1 and G==[(0,0)]:
        x,y=C[zeros[0]]
        x+=p
    else:
        if len(zeros)==2:
            (a,b),(c,d)=G
            inv=pow(a*d-b*c,-1,p)
        for j in range(1,k):
            mod=p**j
            T=[goals[h]-four(1,x,y)[i] for h,i in enumerate(zeros)]
            assert all(t%mod==0 for t in T)
            if len(T)==2:
                u,v=[t//mod for t in T]
                dx,dy=(d*u-b*v)*inv%p,(a*v-c*u)*inv%p
            elif len(T)==1:
                a,b=G[0]
                u=T[0]//mod
                dx,dy=(u*pow(a,-1,p)%p,0) if a else (0,u*pow(b,-1,p)%p)
            else:
                dx=dy=0
            x+=mod*dx; y+=mod*dy
    Q=four(1,x,y)
    for i,q in zip(zeros,goals): assert Q[i]%P==q
    rr=tuple(root_mod(z,p,k) for z in Q)
    assert all((r*r-z)%P==0 for r,z in zip(rr,Q))
    return len(zeros)

# Quadratic-set difference lemma, independently by explicit pair enumerations.
ps=[p for p in range(5,252) if prime(p)]
for p in ps:
    S={r*r%p for r in range(p)}
    A={y for y in range(p) if (y*y+1)%p in S}
    missing=set(range(p))-{(a-b)%p for a in A for b in A}
    assert missing==({3,4} if p==7 else set())
    if p%4==3:
        assert len(A)==(p-1)//2
        assert (4*sum(a*a for a in A)-1)%p==0
        assert (16*sum(a**4 for a in A)+3)%p==0
    else: assert len(A)==(p+1)//2

# Direct finite necessary-condition replay and all-residue general lift samples.
for p,m in [(2,16),(3,3)]:
    sq={r*r%m for r in range(m)}
    for L,x,y in product(range(m),repeat=3):
        if not (L%p or x%p or y%p) or any(z%m not in sq for z in four(L,x,y)):
            continue
        if p==2:
            assert L%4==0 and ((x%4==0 and y%2==1) or (y%4==0 and x%2==1))
        else:
            assert L%3==0 and ((x%3==0)!=(y%3==0))
pslift=[p for p in ps if p<=89]
cases=[0,0,0]
for p in pslift:
    S={r*r%p for r in range(p)}
    for x,y in product(range(p),repeat=2):
        Q=tuple(z%p for z in four(1,x,y))
        if set(Q)<=S:
            cases[certify_lift(p,x,y)] += 1

# CRT exhibit for a given side, including local primitive root/coordinate tuples.
def local(L,p,k):
    M=p**k
    if L%p==0:
        X,Y=1,0
    else:
        S={r*r%p for r in range(p)}
        A={y for y in range(p) if (y*y+1)%p in S}
        y=next(y for y in A if (y-1)%p in A)
        x=0
        # Choose compatible p-adic lifts in two dimensions, k may be <5.
        G=[i for i,z in enumerate(four(1,x,y)) if z%p==0]
        if len(G)==1 and (x,y)==C[G[0]]:
            x+=p
        else:
            goals=[p**(2+j*2) for j in range(len(G))]
            for j in range(1,k):
                mod=p**j
                x,y=next(
                    (x+a*mod,y+b*mod) for a,b in product(range(p),repeat=2)
                    if all((four(1,x+a*mod,y+b*mod)[i]-g)%(mod*p)==0
                           for i,g in zip(G,goals)))
        X,Y=L*x%M,L*y%M
    Z=tuple(root_mod(z,p,k) for z in four(L,X,Y))
    assert not (L%p==X%p==Y%p==0)
    assert all((q-r*r)%M==0 for q,r in zip(four(L,X,Y),Z))
    return (X,Y,*Z)

def crt(rows):
    M=1
    for mod,_ in rows: M*=mod
    return M,tuple(sum((M//mod)*pow(M//mod,-1,mod)*vals[i]
                       for mod,vals in rows)%M for i in range(6))
for L in [12,24,60,84,132,720,1008,5148]:
    pp=[(2,7),(3,5),(5,5),(7,3),(11,2),(13,3),(19,2)]
    M,(x,y,*r)=crt([(p**k,local(L,p,k)) for p,k in pp])
    assert all((z-s*s)%M==0 for z,s in zip(four(L,x,y),r))
    assert gcd(L,gcd(x,y))==1
    assert gcd(L,gcd(gcd(r[0],r[1]),gcd(r[2],r[3])))==1

print(len(ps),"odd primes in difference-set audit;",len(pslift),"in five-digit lifting audit")
print("unit-side residue pairs by number of zero corners:",cases)
print("all 4096 mod-16 and 27 mod-3 triples checked; 8 primitive CRT examples checked")
