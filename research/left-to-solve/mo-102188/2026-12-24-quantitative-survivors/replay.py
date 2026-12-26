from bisect import bisect_right, insort
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import permutations
from math import factorial

def rank_step(old, m):
    new = Counter()
    masks = [(1 << i)-1 for i in range(2*m+1)]
    for marked, multiplicity in old.items():
        for i in range(2*m):
            after_birth = (marked & masks[i]) | (1 << i) | ((marked >> i) << (i+1))
            for j in range(2*m+1):
                q = after_birth >> j
                if q:
                    q ^= q & -q
                after_service = (after_birth & masks[j]) | (q << (j+1))
                new[after_service] += multiplicity
    return new

def simulation(order):
    live = [order[0]]
    for i in range(1, len(order), 2):
        birth, service = order[i:i+2]
        insort(live, birth)
        hit = bisect_right(live, service)
        if hit < len(live):
            del live[hit]
    return len(live)

def hall(order):
    births = (order[0],) + order[1::2]
    services = order[2::2]
    mask = []
    for i, b in enumerate(births):
        mask.append(sum(1 << j for j, a in enumerate(services) if j+1 >= i and a < b))
    values = [0] * (1 << len(births))
    for i in range(1, len(values)):
        b = i & -i
        values[i] = values[i ^ b] | mask[b.bit_length()-1]
    return max(i.bit_count()-m.bit_count() for i, m in enumerate(values))

def all_miss_poset(n):
    # Linear extensions of births below each later service's rank.
    full = (1 << (2*n-1))-1
    prereq = [0]
    births = 1
    for i in range(1,n):
        prereq.append(0)
        births |= 1 << (2*i-1)
        prereq.append(births)
    @lru_cache(None)
    def calc(done):
        if done == full:
            return 1
        return sum(calc(done | (1 << i)) for i, m in enumerate(prereq)
                   if not done >> i & 1 and (m & done) == m)
    return calc(0)

def mass(f):
    return sum(a/Q(i+1) for i,a in enumerate(f))

def maximum_density_step(f):
    g = [Q(0)] * (len(f)+2)
    for i, a in enumerate(f):
        coef = a*(1+Q(1,i+1))
        g[i+1] += coef
        g[i+2] -= coef
    return g

def grid_checks():
    total = 0
    for k in range(17):
        h=Q(k,32)
        l, u=Q(1,2)-h,Q(1,2)+h
        # At discontinuities make the pivot a closed graph value.
        functions = [lambda x: u if x >= l else 0,
                     lambda x: 1 if x > u else l]
        for i in range(33):
            for j in range(33):
                x,y=Q(i,32),Q(j,32)
                if l < x < u and l < y < u:
                    assert y <= functions[0](x)
                    assert y > functions[1](x)
                    total += 2
        assert l*u==(1-l)*(1-u)==Q(1,4)-h*h
        assert (u-l)**2==4*h*h
    return total

def depth_checks():
    cases=0
    for L in range(1,129):
        lam=Q((L+1)**4,3*L+1)
        actual=lam
        for j in range(L):
            ell=L-j
            central=actual/ell
            assert actual == lam*Q(ell,L*4**j)
            assert 4**j*central==lam/L
            actual*=Q(ell-1,4*ell)
            cases+=1
        assert actual==0
    return cases

def main():
    state=Counter({1:1})
    rare=[Q(1)]
    hashes=[]
    perm_checks=0
    hall_checks=0
    for n in range(1,11):
        histogram=[0]*(n+1)
        for m,v in state.items():
            histogram[m.bit_count()]+=v
        assert sum(histogram)==factorial(2*n-1)
        p=mass(rare)
        weighted=sum(k*a for k,a in enumerate(histogram))
        q=tuple(histogram)
        assert p*factorial(2*n-1)==q[-1]
        assert all_miss_poset(n)==q[-1]
        hashes.append((n,q))
        if n<=5:
            independent=Counter()
            for order in permutations(range(2*n-1)):
                c=simulation(order)
                independent[c]+=1
                perm_checks+=1
                if n<=4 or perm_checks%69==0:
                    assert hall(order)==c
                    hall_checks+=1
            assert tuple(independent[i] for i in range(n+1))==q
        print('N',n,'rank masks',len(state),'histogram',q,'mean',Q(weighted,factorial(2*n-1)))
        if n<10:
            state=rank_step(state,n)
            rare=maximum_density_step(rare)
    print('literal permutations',perm_checks,'Hall subset checks',hall_checks)
    print('middle-square point checks',grid_checks(),'exact depth allocations',depth_checks())
    print('rank histogram SHA256',sha256(repr(hashes).encode()).hexdigest())
    print('PASS')

if __name__=='__main__':
    main()
