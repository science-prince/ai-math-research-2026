"""Independent exact replay: direct triple recurrence and Catalan-series convolution."""
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random

N = 45
ONE = [F(1)] + [F(0)] * N
R = [F(0), F(1)] + [F(0)] * (N-1)

def pmul(a,b):
    ans = [F(0)] * (N+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N+1-i]):
                if y:
                    ans[i+j] += x*y
    return ans

def compose(a,b):
    ans = [F(0)] * (N+1)
    power = ONE
    for i,x in enumerate(a):
        if not any(power):
            break
        if x:
            ans = [w+x*y for w,y in zip(ans,power)]
        if i < N:
            power = pmul(power,b)
    return ans

def coefficients():
    phi = [F(0)] * (N+1)
    for k in range(1,N//2+1):
        phi[2*k] = F(comb(2*k,k), (k+1)*4**k)
    out, ratio, prod = [F(0)]*(N+1), R, ONE
    j = 0
    while any(prod):
        out = [a+b/F(2**(j+1)) for a,b in zip(out,prod)]
        ratio_next = compose(phi, ratio)
        prod, ratio = pmul(prod,ratio), ratio_next
        j += 1
    return phi, out, j

A9 = F(59,8192)
TAIL_MAX = F(791,4096)
def p3(r):
    r = F(r)
    return F(1,2)+r/4+r**3/32+r**5/64+41*r**7/4096

# Exact dyadic interval primitives, independent of the normalized error equation.
S = 2**640
def ceildiv(a,b):
    return -((-a)//b)
def const(x):
    x = F(x)*S
    return x.numerator//x.denominator, ceildiv(x.numerator,x.denominator)
def add(a,b):
    return a[0]+b[0], a[1]+b[1]
def sub(a,b):
    return a[0]-b[1], a[1]-b[0]
def halve(a):
    return a[0]//2, ceildiv(a[1],2)
def mul(a,b):
    values = [x*y for x,y in product(a,b)]
    return min(values)//S, ceildiv(max(values),S)
def sqrt(a):
    assert a[1] >= 0
    lower = max(0,a[0])*S
    upper = a[1]*S
    ll,uu = isqrt(lower),isqrt(upper)
    return ll, uu+int(uu*uu < upper)
def direct(a,b,z,n):
    xi,eta,ze = const(z+a),const(z+b),const(z)
    for _ in range(n):
        u,v = sub(xi,ze),sub(eta,ze)
        u,v = (max(0,u[0]),u[1]),(max(0,v[0]),v[1])
        assert u[1] >= u[0] and v[1] >= v[0]
        w = sqrt(mul(u,v))
        xi,eta,ze = halve(add(xi,eta)),add(ze,w),sub(ze,w)
    return F(eta[0],S), F(xi[1],S)
def ratio_enclosure(a,b):
    assert a >= b > 0
    ua,ub = sqrt(const(a)),sqrt(const(b))
    h = add(ua,ub)
    assert h[0] > 0
    d = (a-b)*S*S
    return d/h[1]**2,min(F(1),d/h[0]**2)
def predicted(a,b,z,l,h):
    assert a >= b > 0 and 0 <= l <= h <= 1
    d = a-b
    return z+a-d*(p3(h)+TAIL_MAX*h**9),z+a-d*(p3(l)+A9*l**9)

def check_interval(a,b,z,rl,rh):
    p,q = predicted(a,b,z,rl,rh)
    u,v = direct(a,b,z,14)
    assert p <= u <= v <= q, (a,b,z,float(rl),float(rh),float(p-u),float(v-q))

def main():
    phi,u,terms = coefficients()
    assert phi[:10] == [0,0,F(1,4),0,F(1,8),0,F(5,64),0,F(7,128),0]
    assert u[:10] == [F(1,2),F(1,4),0,F(1,32),0,F(1,64),0,F(41,4096),0,F(59,8192)]
    assert all(u[i] > 0 for i in range(1,N+1,2))
    assert not any(u[i] for i in range(2,N+1,2))
    assert sum(u) < 1 and p3(1)+TAIL_MAX == 1
    assert TAIL_MAX-A9 == F(1523,8192)
    print(f"Exact coefficient convolution: degree {N}, {terms} nonzero product terms, all checks passed.")
    rs = [F(i,1025) for i in range(1,1025)]
    rs += [r for k in range(2,11) for r in (F(1,10**k),1-F(1,10**k))]
    rs += [1-F(1,10**k) for k in (15,20,25,30,40,50,60)]
    for i,r in enumerate(rs):
        alpha,z = F(i%13+1,i%17+1),F(i%31-15,i%23+1)
        a,b = alpha*(1+r)**2,alpha*(1-r)**2
        rl,rh = ratio_enclosure(a,b)
        assert rl <= r <= rh
        check_interval(a,b,z,rl,rh)
    rng = Random(130638)
    for _ in range(256):
        a,b = sorted((F(rng.randint(1,10000),rng.randint(1,1000)) for _ in range(2)),reverse=True)
        z = F(rng.randint(-40,40),rng.randint(1,100))
        check_interval(a,b,z,*ratio_enclosure(a,b))
    print(f"Dyadic interval replay: {len(rs)} controlled ratios + 256 arbitrary seed pairs, each 14 direct triple steps (640-bit outward rounding).")
    for u,v in product(range(1,129),repeat=2):
        a,b,w = -u*u,-v*v,u*v
        p,q = F(a+b,2)+w,2*w
        assert p == -F((u-v)**2,2) and q > 0
        assert (p*q<0) == (u!=v)
    for n in range(-128,129):
        a,b = F(n),F(0)
        for j in range(12):
            a,b = (a+b)/2,F(0)
        assert a == F(n,2**12)
    print(f"Signed cases: {128**2:,} exact double-negative seeds, {2*128+1} axis orbits.")
    for i in range(1,33):
        a,z=F(i,33-i),F(i-16,9)
        lo,hi=direct(a,0,z,14)
        assert lo <= z <= hi and z+a-a*(p3(1)+TAIL_MAX) == z
        lo,hi=direct(a,a,z,14)
        assert lo <= z+a <= hi and (a-a)*(p3(0)+A9*0**9) == 0
    print("Endpoint replay: 32 degenerate-axis and 32 balanced rational seeds.")
    for r in (F(1,3),F(1,100)):
        d = 4*r
        width = (TAIL_MAX-A9)*d*r**9
        print(f"r={r}, scaled d={d}: exact bracket width {width} (~{float(width):.12g}).")
    print("PASS")

if __name__ == "__main__":
    main()
