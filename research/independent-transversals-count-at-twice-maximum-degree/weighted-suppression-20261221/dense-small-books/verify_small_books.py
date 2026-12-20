"""Exact verifier independent of the analytic rooted-bound proof."""
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction as Q
from random import Random

def supported(t, root, marks):
    pages = sum(i >= 2 for i in marks)
    poles = len(marks) - pages
    if t >= 4:
        return True
    if root < 2:
        return t >= 3 or poles > 0 or pages <= 1
    if t == 2:
        return not marks
    return Q(3,2)**poles * Q(3,4)**pages >= 1

def arms(t):
    return [(0,1)] + [(i,j) for i in (0,1) for j in range(2,t+2)]

def verify_matchings(t):
    n = t+2
    valid_arms = arms(t)
    allowed = [0]*(2*n)
    for j,k in valid_arms:
        for v in (2*j,2*j+1):
            for w in (2*k,2*k+1):
                allowed[v] |= 1 << w
                allowed[w] |= 1 << v
    @lru_cache(None)
    def matching_configs(free):
        if not free:
            return ((),)
        b = free & -free
        v = b.bit_length()-1
        rest = free ^ b
        out = list(matching_configs(rest))
        nbrs = allowed[v] & rest
        while nbrs:
            bit = nbrs & -nbrs
            nbrs ^= bit
            w = bit.bit_length()-1
            out.extend(((v,w),)+base for base in matching_configs(rest ^ bit))
        return tuple(out)
    @lru_cache(None)
    def mark_sums(xs):
        return tuple(sum(2**((deg & mask).bit_count()) for deg in xs)
                     for mask in range(1<<(n-1)))

    choices = list(product((0,1),repeat=n))
    roots = []
    for k in range(n):
        other = [i for i in range(n) if i != k]
        roots.append((other, [(m,m.bit_count()) for m in range(1<<(n-1))
            if supported(t,k,[other[i] for i in range(n-1) if (m>>i)&1])]))
    configs = matching_configs((1<<(2*n))-1)
    checks = 0
    for edges in configs:
        deg = 0
        good = []
        for v,w in edges: deg |= (1<<v)|(1<<w)
        for C in choices:
            if all(C[v//2] != v%2 or C[w//2] != w%2 for v,w in edges):
                good.append(C)
        for k,(other,masks) in enumerate(roots):
            for c in (0,1):
                ds = []
                for C in good:
                    if C[k] == c:
                        dS=0
                        for l,j in enumerate(other): dS |= ((deg>>(2*j+C[j]))&1)<<l
                        ds.append(dS)
                vals = mark_sums(tuple(sorted(ds)))
                spend = (deg>>(2*k+c))&1
                for m,j in masks:
                    assert 4*3**j*vals[m] >= 3*(2-spend)*4**j,(t,edges,k,c,m)
                    checks += 1
    print('matchings', t, len(configs), checks, flush=True)

def verify_fractional():
    R=Random(130800)
    checks=0
    endpoints=0
    # Two points per part, exact weights of denominator six.
    den=6
    for t in (2,3,4,5):
        n=t+2
        opts=list(product((0,1),repeat=n))
        for rep in range(420):
            pairs=[(2*i+a,2*j+b) for i,j in arms(t) for a,b in product((0,1),repeat=2)]
            if rep%4 == 0: pairs=[(v,w) for v,w in pairs if (v//2,w//2)!=(0,1)]
            R.shuffle(pairs)
            G={};deg=[0]*(2*n)
            for v,w in pairs:
                k=min(den-deg[v],den-deg[w])
                k=R.randrange(k+1) if rep%3 else k
                if k:
                    G[v,w]=k
                    deg[v]+=k
                    deg[w]+=k
            vals=[]
            for C in opts:
                V=tuple(2*i+c for i,c in enumerate(C))
                W=1
                for v,w in combinations(V,2):
                    W*=den-G.get((v,w),0)
                if W: vals.append((C,V,W))
            for root in range(n):
                allothers=[j for j in range(n) if j!=root]
                for marks in ([],allothers,[j for j in allothers if R.randrange(2)]):
                    if not supported(t,root,marks):continue
                    for c in (0,1):
                        total=0
                        for C,V,W in vals:
                            if C[root]!=c:continue
                            U=W
                            for j in marks:U*=3*(den+deg[V[j]])
                            total+=U
                        D=den**(n*(n-1)//2)*(4*den)**len(marks)
                        assert 4*den*total>=3*(2*den-deg[2*root+c])*D,(t,rep,root,marks,c)
                        endpoints+=1
            checks+=1
    print('fractional templates and mark-root choices',checks,endpoints,flush=True)

def verify_algebra():
    scale=8
    total=0; critical=0
    for P in range(scale,2*scale+1):
      for Qv in range(P,2*scale+1):
        if P+Qv<3*scale:continue
        u=Q(P+Qv-2*scale,scale)
        for a0 in range(P+1):
          for a1 in range(P-a0+1):
            for b0 in range(min(Qv,2*scale-a0)+1):
              for b1 in range(min(Qv-b0,2*scale-a1)+1):
                if a0+b0<a1+b1:continue
                m1=min(P-a0-a1,2*scale)
                m2=Qv-b0-b1
                for a2,b2 in {(0,0),(m1,min(m2,2*scale-m1)),
                              (min(m1,2*scale-min(m2,2*scale)),min(m2,2*scale))}:
                  if a0+b0<a2+b2:continue
                  D=a0*b0+a1*b1+a2*b2
                  if 9*D > 9*P*Qv-8*scale*(P+Qv-2*scale):
                    assert u<Q(13,10) and Q(a0+b0,scale)>Q(19,10)
                    critical+=1
                  total+=1
    assert critical>0
    print('collision cap lattice cases and active critical cases',total,critical,flush=True)

if __name__ == '__main__':
    verify_algebra()
    for t in (2,3,4):verify_matchings(t)
    verify_fractional()
