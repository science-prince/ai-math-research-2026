from collections import Counter
import math

def trace_all(maxn):
    # Trace(A(u)^n) via Cayley-Hamilton: A^2=(1+u)A-(u-1)I.
    previous, current = [2], [1, 1]
    yield 0, previous
    if maxn:
        yield 1, current
    for n in range(2, maxn+1):
        new = [0]*(n+1)
        for i, x in enumerate(current):
            new[i]+=x
            new[i+1]+=x
        for i, x in enumerate(previous):
            new[i]+=x
            new[i+1]-=x
        assert min(new) >= 0 and sum(new) == 1 << n
        previous, current = current, new
        yield n, current

def open_paths(n):
    counts = [0]*(n+1)
    for a in (0,1):
        d = Counter({(a,0): 1})
        for _ in range(n-1):
            f = Counter()
            for (b,e), v in d.items():
                f[(0,e)] += v
                f[(1,e+b)] += v
            d=f
        for (b,e),v in d.items():
            counts[e+a*b]+=v
    return counts

def spin_energy_mask(n,x):
    mask=(1<<n)-1
    rot=((x<<1)&mask)|(x>>(n-1))
    return (x&rot).bit_count()

def ones_before(r,j):
    h=1<<j
    q,b=divmod(r,2*h)
    return q*h+max(0,b-h)

def match_runs(A,B):
    i=j=0
    ra,rb=A[0],B[0]
    while i<len(A) and j<len(B):
        v=min(ra,rb)
        if v: yield i,j,v
        ra-=v
        rb-=v
        if ra==0:
            i+=1
            if i<len(A): ra=A[i]
        if rb==0:
            j+=1
            if j<len(B): rb=B[j]
    assert sum(A)==sum(B)
    assert all(x==0 for x in A[i:]) and all(x==0 for x in B[j:])

def order_numerators(C,a,b):
    n=len(C)-1
    m=[0]*n
    start=0
    for e,num in enumerate(C):
        if num:
            end=start+num
            w=a**e*b**(n-e)
            for j in range(n):
                m[j]+=w*(ones_before(end,j)-ones_before(start,j))
            start=end
    return m

def hb(p):
    if p<=0 or p>=1: return 0.
    return -(p*math.log(p)+(1-p)*math.log1p(-p))

def spectral(a,b):
    t=a/b
    w=(t-1+math.hypot(t-1,2.))/2
    w_prime=w*w/(1+w*w)
    mu=t*w_prime/(1+w)
    var=mu*(1+t*w_prime*(2/(w*(1+w*w))-1/(1+w)))
    s=math.log(t)
    h=math.log1p(w)-s*mu
    lo,hi=0.,.5
    for _ in range(80):
        m=(lo+hi)/2
        if hb(m)<h: lo=m
        else: hi=m
    q=(lo+hi)/2
    return mu,var,h,q

def limit_coefficient(a,b):
    _,v,_,_=spectral(a,b)
    step=.002
    def f(x):
        p=.5*math.erfc(x/math.sqrt(2))
        return hb(p/2)-p*math.log(2)
    integr=step*sum(f(i*step) for i in range(-4500,4501))
    return -math.log(a/b)*math.sqrt(v)*integr/math.log(2)

def diagnostics(C,a,b):
    n=len(C)-1
    weights=[a**e*b**(n-e) for e in range(n+1)]
    D=sum(c*w for c,w in zip(C,weights))
    log_z=math.log(D)-n*math.log(b)
    s=math.log(a/b)
    log_p=[s*e-log_z for e in range(n+1)]
    source_entropy=-sum((c*w/D)*lp for c,w,lp in zip(C,weights,log_p))
    _,_,_,q=spectral(a,b)
    log_q=[k*math.log(q)+(n-k)*math.log1p(-q) for k in range(n+1)]
    B=[math.comb(n,k) for k in range(n+1)]
    fwd=rev=0.
    for e,k,v in match_runs(C,B):
        delta=log_p[e]-log_q[k]
        fwd+=v*weights[e]/D*delta
        rev-=math.exp(math.log(v)+log_q[k])*delta
    m=order_numerators(C,a,b)
    loss=sum(hb(x/D) for x in m)-source_entropy
    assert fwd>=-1e-11 and rev>=-1e-11 and loss>=-1e-11
    return loss/math.sqrt(n), fwd, rev

def run():
    hist=fixtures=ordercells=overlapcells=0
    for n,C in trace_all(768):
        if n in range(1,25) or n in (32,64,96):
            assert C==open_paths(n)
            hist+=1
        if n in range(1,13):
            count=Counter(spin_energy_mask(n,x) for x in range(1<<n))
            assert C==[count[e] for e in range(n+1)]
            ewords=sorted(spin_energy_mask(n,x) for x in range(1<<n))
            kw=sorted(x.bit_count() for x in range(1<<n))
            direct=Counter(zip(ewords,kw))
            matched={(e,k):v for e,k,v in match_runs(C,[math.comb(n,k) for k in range(n+1)])}
            assert direct==matched
            overlapcells+=len(direct)
            for a,b in ((1,2),(2,3),(1,10),(3,4)):
                w=[a**e*b**(n-e) for e in ewords]
                given=order_numerators(C,a,b)
                directbits=[sum(v for i,v in enumerate(w) if (i>>j)&1) for j in range(n)]
                assert given==directbits
                assert all(2*v<=sum(w) for v in given)
                fixtures+=1
                ordercells+=n
        if n in (24,48,96,192,384,768):
            for a,b in ((1,2),(1,5)):
                rb,df,dr=diagnostics(C,a,b)
                print(f"n={n:3d} t={a}/{b} order_gap/sqrt(n)={rb:.9f}  KL_forward={df:.9f}  KL_reverse={dr:.9f}")
    print(f"exact_trace_vs_open_paths={hist}  exhaustive_histograms=12  exact_order_fixtures={fixtures}  exact_bit_marginal_cells={ordercells}  exact_rank_overlap_cells={overlapcells}")
    for a,b in ((1,2),(1,5)):
        print(f"t={a}/{b} rate={spectral(a,b)[2]:.9f}  matched_q={spectral(a,b)[3]:.9f}  predicted_order_coeff_nat={limit_coefficient(a,b):.9f}")

if __name__ == '__main__':
    run()
