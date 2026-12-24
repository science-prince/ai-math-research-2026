"""Independent exact arithmetic replay; no writes or network."""
from array import array
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

def by_proper_divisors(N):
    a = array('I', [1]) * (N + 1)
    a[0] = a[1] = 0
    for d in range(2, N // 2 + 1):
        for n in range(2*d, N + 1, d):
            a[n] += d
    return a

def by_prime_powers(N):
    lp, pp, sig, a = (array('I', [0]) * (N + 1) for _ in range(4))
    sig[1] = pp[1] = 1
    primes = []
    for n in range(2, N+1):
        if lp[n] == 0:
            lp[n], pp[n], sig[n] = n, n, n+1
            primes.append(n)
        a[n] = sig[n] - n
        for p in primes:
            m = n*p
            if m > N:
                break
            lp[m] = p
            if p == lp[n]:
                pp[m] = p*pp[n]
                sig[m] = sig[n] + pp[m]*sig[n//pp[n]]
                break
            pp[m], sig[m] = p, (p+1)*sig[n]
    return a, lp

def walk_cycles(a):
    visits = bytearray(len(a))
    cycles = []
    for n in range(1, len(a)):
        if visits[n]:
            continue
        trail = []
        x = n
        while 0 < x < len(a) and visits[x] == 0:
            visits[x] = 1
            trail.append(x)
            x = a[x]
        if 0 < x < len(a) and visits[x] == 1:
            v = tuple(trail[trail.index(x):])
            if len(v) > 2:
                j = v.index(min(v))
                cycles.append(v[j:] + v[:j])
        for x in trail:
            visits[x] = 2
    return sorted(cycles)

def peel_cycles(a):
    indeg = array('I', [0])*len(a)
    for x in range(1, len(a)):
        y = a[x]
        if 0 < y < len(a):
            indeg[y] += 1
    queue = deque(j for j in range(1, len(a)) if indeg[j] == 0)
    while queue:
        y = a[queue.popleft()]
        if 0 < y < len(a):
            indeg[y] -= 1
            if indeg[y] == 0:
                queue.append(y)
    cycles = []
    for n in range(1,len(a)):
        if not indeg[n]:
            continue
        v, x = [], n
        while indeg[x]:
            assert indeg[x] == 1
            indeg[x] = 0
            v.append(x)
            x = a[x]
        assert x == n and n == min(v)
        if len(v) > 2:
            cycles.append(tuple(v))
    return cycles

def vp(n,p):
    assert n > 0
    t = 0
    while n%p == 0:
        n //= p
        t += 1
    return t

def sigma_fixture(N=8_500_000):
    first = by_proper_divisors(N)
    second, lp = by_prime_powers(N)
    assert first == second
    A, B = walk_cycles(first), peel_cycles(second)
    assert A == B
    print('contained divisor-graph census n=1..', N, 'cycles',len(A),
          'sum divisible by 10',sum(sum(v)%10==0 for v in A),sep=' ')
    for v in A:
        y = tuple(x+first[x] for x in v)
        assert all(first[x] == v[(i+1)%len(v)] for i,x in enumerate(v))
        if len(v)%2 == 0:
            assert sum(y[::2]) == sum(v) == sum(y[1::2])
        else:
            assert sum(y[::2])-sum(y[1::2])==2*v[0]
        if sum(v)%5:
            f = [j for j,t in enumerate(y) if t%5]
            assert f
            if len(f)==1:
                j=f[0];assert len(v)%2==1 and y[j]%5==(2*v[j])%5!=0
        print('cycle', v[0], len(v), max(v), sum(v), sum(v)%10, tuple(t%5 for t in y))
    hist = Counter()
    L=100_000
    for n in range(1,L+1):
        s=n+first[n]
        t2,t5=vp(s,2),vp(s,5)
        x=n
        ab2=ab5=0
        while x>1:
            p=lp[x]
            e=vp(x,p);x//=p**e
            if p!=2 and e%2:
                ab2+=vp(p+1,2)+vp(e+1,2)-1
            if p==2:
                if (e+1)%4==0:
                    ab5+=1+vp((e+1)//4,5)
            elif p%5==1:
                ab5+=vp(e+1,5)
            elif p%5!=0:
                v=2 if p%5==4 else 4
                if (e+1)%v==0:
                    ab5+=vp(p**v-1,5)+vp((e+1)//v,5)
        assert (ab2,ab5)==(t2,t5)
        if t2==0:
            a=vp(n,2); u=n//2**a
            assert isqrt(u)**2==u
        hist[(t2,t5)]+=1
    print('literal valuation/control',L,'pairs',[(k,sum(c for (a,b),c in hist.items() if a==k),
            hist[k,0]) for k in range(7)])

def spectrum():
    cases=checks=0
    for m in (2,3,4,5,7):
        for k in range(1,7):
            by=Counter()
            for X in product(range(m),repeat=k):
                D=tuple((X[i]+X[(i+1)%k])%m for i in range(k))
                by[(D,sum(X)%m)] += 1
                if k%2==0:
                    assert sum(D[::2])%m==sum(D[1::2])%m==sum(X)%m
                else:
                    assert (sum(D[::2])-sum(D[1::2]))%m==2*X[0]%m
                checks+=1
            alt=Counter()
            for D in product(range(m),repeat=k):
                T=sum(D[::2])-sum(D[1::2])
                starts=range(m) if k%2==0 and T%m==0 else (
                    [x for x in range(m) if (2*x-T)%m==0] if k%2 else [])
                if k%2:
                    assert len(starts)==(gcd(2,m) if T%gcd(2,m)==0 else 0)
                for s in starts:
                    at=s;S=0
                    for d in D:
                        S+=at;at=(d-at)%m
                    assert at==s
                    alt[(D,S%m)]+=1
                cases+=1
            assert by==alt
    print('cyclic linear residue documents',cases,'literal vertex/spectrum rows',checks)

def class_cells():
    fixtures=0
    for k,r in ((1,0),(2,1),(3,2),(4,3),(5,4)):
        Q=2**(k+1)*5**(r+1)
        ct=Counter((vp(u+1,2),vp(u+1,5)) for u in range(1,Q) if gcd(u,Q)==1)
        for j in range(1,k+1):
            for h in range(r+1):
                W=Fraction(1,2**j)*(Fraction(3,4) if h==0 else Fraction(1,5**h))
                assert Fraction(ct[j,h],Q*2//5)==W
                fixtures+=1
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        a={(p+1)*pow(p,-1,q)%q for p in range(1,q-1)}
        assert a==set(range(2,q))
        fixtures+=q-2
    print('exact CRT and unit ratio fixtures',fixtures)

def local_table(q):
    result=Counter()
    for a,b,A,B,d,e in product(range(q),repeat=6):
        if (d*e-a*b)%q:
            continue
        D=(a*B+b*A-A*B)%q
        if not D:
            continue
        # Brute cross-multiplied coefficients and variant direct rational sum.
        inv=next(i for i in range(1,q) if D*i%q==1)
        ps=[(B*(a+x)*inv-1)%q for x in (d,e)]
        qs=[(A*(b+x)*inv-1)%q for x in (d,e)]
        T=a+b+d+e
        r=(A*B*b*T*inv**2+B*(a-b)*inv-1)%q
        u=(A*B*a*T*inv**2+A*(b-a)*inv-1)%q
        if 0 in (*ps,*qs,r,u):
            continue
        X=a*prod(ps);Y=a*r;Z=b*prod(qs);W=b*u
        rhs=A*B*T*(a*B+b*A)
        assert (D*D*(X+Y+Z+W)-rhs)%q==0
        assert (X+Y-A*prod(p+1 for p in ps))%q==0
        assert (Y+Z-A*(r+1))%q==0
        assert (Z+W-B*prod(p+1 for p in qs))%q==0
        assert (W+X-B*(u+1))%q==0
        result[(bool(a),bool(b),rhs%q!=0)] += 1
    return result

def table_other(q):
    ans=Counter()
    for a,b,A,B in product(range(q),repeat=4):
        D=(a*b-(A-a)*(B-b))%q
        if D==0:
            continue
        for d in range(q):
            es=[a*b*pow(d,q-2,q)%q] if d else (range(q) if a*b%q==0 else [])
            for e in es:
                # Check six primality nonzero clauses without using divisions.
                T=a+b+d+e
                if any(v%q==0 for v in (B*(a+d)-D,B*(a+e)-D,A*(b+d)-D,A*(b+e)-D,
                    A*B*b*T+B*(a-b)*D-D**2,A*B*a*T+A*(b-a)*D-D**2)):
                    continue
                ans[(bool(a),bool(b),A*B*T*(A*B+D)%q!=0)] += 1
    return ans

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factor_value(factors):
    n=prod(p**e for p,e in factors)
    sigma=prod(sum(p**i for i in range(e+1)) for p,e in factors)
    assert all(prime(p) for p,e in factors)
    return n,sigma

def borho_examples():
    # Moews catalogue: original Borho example, a D-unit good control,
    # and published 5-defective cycle. Compact factorized data, not a new search.
    for idx,ac,bc,aux in [
        (10,[(3,3),(5,1),(7,1)],[(3,3),(5,1),(11,1)],[83,359,79,263,31643,20183]),
        (40,[(2,1),(7,1),(11,1),(13,1),(59,1)],[(2,1),(7,1),(11,1),(23,1)],[727,1297,1609,21559,992441,33049169]),
        (66,[(2,1),(7,1),(223,1),(5,1),(11,1)],[(2,1),(7,1),(223,1),(23,1)],[3121,73589,4013,215417,288231067,689238587]),
    ]:
        a,A=factor_value(ac); b,B=factor_value(bc)
        p,P,q,Q,r,u=aux
        assert p!=P and q!=Q and all(prime(t) for t in aux)
        assert all(a%t for t in (p,P,r)) and all(b%t for t in (q,Q,u))
        D=a*b-(A-a)*(B-b);assert D>0
        d,e=(Fraction(D*t-(B-b)*A,B) for t in (p,P))
        assert d.denominator==e.denominator==1 and d*e==a*b and min(d,e)>0
        T=a+b+d+e
        assert [Fraction(A*(b+j),D)-1 for j in (d,e)]==[q,Q]
        assert Fraction(A*B*b*T,D**2)+Fraction(B*(a-b),D)==r+1
        assert Fraction(A*B*a*T,D**2)+Fraction(A*(b-a),D)==u+1
        X,Y,Z,W=a*p*P,a*r,b*q*Q,b*u
        assert (X+Y,Y+Z,Z+W,W+X)==(A*(p+1)*(P+1),A*(r+1),B*(q+1)*(Q+1),B*(u+1))
        S=X+Y+Z+W
        assert D**2*S==A*B*T*(a*B+b*A)
        print('Moews/Borho index',idx,'sum',S,'residue',S%10,'D',D,'parameter divisors',(int(d),int(e)))
    for m in (2,3,5,7):
        a,b=local_table(m),table_other(m);assert a==b
        print('formal Borho residue field',m,'eligible',sum(a.values()),
              'nonzero S',sum(c for k,c in a.items() if k[2]),
              'unit bases bad',a[True,True,True])

if __name__ == '__main__':
    class_cells()
    spectrum()
    borho_examples()
    sigma_fixture()
