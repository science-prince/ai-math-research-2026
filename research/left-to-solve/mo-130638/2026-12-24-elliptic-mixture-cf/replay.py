#!/usr/bin/env python3
"""Exact rational, independent core replay for the AGM-tail extension."""
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt

BITS = 120
GRID = 1 << BITS

def floor_q(x):
    return Q((x*GRID).__floor__(), GRID)

def ceil_q(x):
    return Q((x*GRID).__ceil__(), GRID)

def root_bounds(x):
    assert x >= 0
    q = isqrt((x*(GRID*GRID)).__floor__())
    y = Q(q, GRID)
    return y, y if y*y == x else Q(q+1, GRID)

@dataclass(frozen=True)
class IV:
    l: Q
    h: Q

    @staticmethod
    def bounds(l, h):
        l, h = Q(l), Q(h)
        assert l <= h
        return IV(floor_q(l), ceil_q(h))

    @staticmethod
    def get(x):
        return x if isinstance(x, IV) else IV.bounds(x, x)

    def __add__(self, rhs):
        rhs = IV.get(rhs)
        return IV.bounds(self.l+rhs.l, self.h+rhs.h)
    __radd__ = __add__

    def __neg__(self):
        return IV(-self.h, -self.l)

    def __sub__(self, rhs):
        return self + (-IV.get(rhs))

    def __rsub__(self, lhs):
        return IV.get(lhs) + (-self)

    def __mul__(self, rhs):
        rhs = IV.get(rhs)
        vals = [self.l*rhs.l,self.l*rhs.h,self.h*rhs.l,self.h*rhs.h]
        return IV.bounds(min(vals),max(vals))
    __rmul__ = __mul__

    def __truediv__(self, rhs):
        rhs = IV.get(rhs)
        assert 0 < rhs.l or rhs.h < 0
        return self * IV.bounds(1/rhs.h, 1/rhs.l)

    def sq(self):
        return IV.bounds(0 if self.l <= 0 <= self.h else min(self.l**2,self.h**2),
                         max(self.l**2,self.h**2))

    def sqrt(self):
        assert self.l >= 0
        return IV(root_bounds(self.l)[0],root_bounds(self.h)[1])

    def hit(self, rhs):
        rhs = IV.get(rhs)
        return max(self.l, rhs.l) <= min(self.h,rhs.h)

def g_i(t):
    s = (1-t.sq()).sqrt()
    return t.sq()/(1+s).sq()

def H_landen(t, n=28):
    p, h = IV.get(1), IV.get(0)
    for _ in range(n):
        p = p*t/2
        h += p
        t = g_i(t)
    # Further factors ≤1/2. Return h+[0,p_hi], not point estimate.
    return h + IV.bounds(0,p.h)

def q_bounds(a, u, v):
    # u and v are adjacent points of the integration grid.
    f = lambda t: t*t+a*a*(1-t)*(1-t)
    m = a*a/(1+a*a)
    return IV.bounds(f(min(v,max(u,m))),max(f(u),f(v)))

def quad(a,b,boxes=384):
    # Differences with the discrete orbit path: this is direct positive quadrature.
    # x=t/(1-t), I=integral dt/sqrt(Qa*Qb), J/I weighted by b² Qa/Qb.
    il=ih=jl=jh=Q(0)
    for j in range(boxes):
        u,v = Q(j,boxes),Q(j+1,boxes)
        qa,qb=q_bounds(a,u,v),q_bounds(b,u,v)
        di = IV.get(1)/(qa*qb).sqrt()
        dj = di*b*b*qa/qb
        il+=di.l; ih+=di.h; jl+=dj.l; jh+=dj.h
    return IV.bounds(jl,jh)/IV.bounds(il,ih)

def convolution(a,b,d):
    out=[Q(0)]*(d+1)
    for i,ai in enumerate(a):
        if not ai: continue
        for j,bj in enumerate(b[:d+1-i]):
            if bj: out[i+j]+=ai*bj
    return out

def composition(a,b,d):
    out, powb = [Q(0)]*(d+1), [Q(1)]+[Q(0)]*d
    for ai in a:
        if ai:
            out = [v+ai*w for v,w in zip(out,powb)]
        powb = convolution(powb,b,d)
        if not any(powb): break
    return out

def h_series(d):
    g=[Q(0)]*(d+1)
    for j in range(1,d//2+1):
        g[2*j]=Q(comb(2*j,j)//(j+1),4**j)
    g_alt=[Q(0)]*(d+1)
    g_alt[0]=Q(1)
    for k in range(1,d//2+1):
        g_alt[2*k]=sum(g_alt[2*j]*g_alt[2*k-2-2*j] for j in range(k))/4
    g_alt[0]=0
    assert g_alt==g
    h=[Q(0)]*(d+1)
    # Picard form; each iteration more than doubles first unsettled degree.
    for _ in range(d.bit_length()+2):
        hg=composition(h,g,d)
        h=[Q(0), (1+hg[0])/2] + [v/2 for v in hg[1:d]]
    power, h2 = [Q(0),Q(1)]+[Q(0)]*(d-1), [Q(0)]*(d+1)
    u=power
    for k in range(1,d.bit_length()+2):
        h2=[a+b/(2**k) for a,b in zip(h2,power)]
        u=composition(g,u,d)
        power=convolution(power,u,d)
        if not any(power): break
    assert h2==h
    assert all(v==0 if i%2==0 else v>0 for i,v in enumerate(h))
    assert sum(h)<1
    assert h[:9]==[0,Q(1,2),0,Q(1,16),0,Q(1,32),0,Q(41,2048),0]
    return h

def check_orbit(a,b,k,dr):
    aa,bb=IV.get(a),IV.get(b)
    x,y,z=[IV.get(q) for q in (a*a+k,b*b+k,k)]
    old_bound=None
    upper=None
    lower=None
    exact_gaps=0
    normalized=0
    for n in range(9):
        w=2**n
        assert (x-z).hit(aa.sq()*w) and (y-z).hit(bb.sq()*w)
        d=(aa.sq()-bb.sq())*w/2
        assert (x-y).hit(2*d)
        xn=(x+y)/2
        assert (x-xn).hit(d)
        if n<3:
            t=(aa-bb)/(aa+bb)
            h=H_landen(t)
            # L = x - drop*(1+H(t)); interval paths run separately.
            bound=x-d*(1+h)
            assert dr.hit(bound-k)
            if old_bound is not None: assert old_bound.hit(bound)
            old_bound=bound
            normalized+=1
        r=((x-z)*(y-z)).sqrt()
        x,y,z=xn,z+r,z-r
        aa,bb=(aa+bb)/2,(aa*bb).sqrt()
        exact_gaps+=1
        assert x.h>=y.l
        lower,upper=y.l-k,x.h-k
    assert old_bound.hit(IV(lower+k,upper+k))
    assert dr.hit(IV(lower,upper))
    return exact_gaps,normalized,(lower,upper)

def main():
    hs=h_series(127)
    gtests=0
    htests=0
    trans=[]
    for i in range(1,25):
        t=IV.get(Q(i,25))
        gval=g_i(t)
        assert gval.hit((1-(1-t.sq()).sqrt())/(1+(1-t.sq()).sqrt()))
        assert gval.h>=t.sq().l/4 and gval.l<=t.sq().h
        gtests+=1
        for d in (7,15,31,63,127):
            b=sum(hs[j]*t.l**j for j in range(d+1))
            xi=IV.bounds(b,b+t.h**(d+2)*(1-sum(hs[:d+1])))
            z=H_landen(t)
            assert xi.hit(z)
            htests+=1
        if i<13:
            t0=Q(i,25)
            assert H_landen(t).hit(IV.bounds(t0/2+t0**3/16,t0/2+t0**3/16+t0**5/2))
    seeds=[(Q(8+i,8),Q(1),Q((i%5)-2,3)) for i in range(1,17)]
    seeds += [(Q(a),Q(b),Q(-1,9)) for a,b in [(5,3),(7,4),(13,8),(21,13),(8,1),(16,1),(2,Q(1,4)),(1,Q(1,16))]]
    checks=ratios=0
    for a,b,k in seeds:
        dr=quad(a,b)
        count,m,bound=check_orbit(a,b,k,dr)
        checks+=count
        ratios+=m
        assert bound[1]-bound[0] < Q(1,10**18)
        trans.append((str(a),str(b),str(k),str(bound[0]),str(bound[1])))
    print("Catalan coefficients and independent convolution recurrence: 63 exact")
    print("Independent PGF constructions through degree 127; exact odd-support count:",sum(bool(q) for q in hs))
    print("Landen transform probes:",gtests,"; truncated PGF vs radical intervals:",htests)
    print("Widened original-orbit interval steps:",checks,"; normalized error intervals:",ratios)
    print("Direct rational I,J quadratures:",len(seeds)*384,"boxes;",len(seeds),"distinct orbit limit checks")
    print("orbit transcript SHA256:",sha256(repr(trans).encode()).hexdigest())
    print("PGF coefficient SHA256:",sha256(repr(hs).encode()).hexdigest())
    print("PASS")

if __name__=="__main__":
    main()
