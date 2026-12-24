"""Exact integer/rational replay of the geometric construction; no external deps."""
from fractions import Fraction as Q
from functools import cmp_to_key
from math import gcd, isqrt

RES = [(1, 0), (0, 1), (2, 1), (2, -1), (3, 1), (3, -1),
       (1, 2), (-1, 2), (1, 3), (-1, 3)]

def cross(a, b):
    return a[0]*b[1]-a[1]*b[0]

def plus(a,b):
    return (a[0]+b[0],a[1]+b[1])

def scale(k, v):
    return (k*v[0], k*v[1])

def sq(v):
    return v[0]*v[0]+v[1]*v[1]

def hemi(v):
    return 0 if v[1]>0 or (v[1]==0 and v[0]>0) else 1

def compare(a,b):
    if hemi(a)!=hemi(b):
        return hemi(a)-hemi(b)
    c=cross(a,b)
    return (c<0)-(c>0)

def direction(v):
    w=scale(1 if not hemi(v) else -1,v)
    g=gcd(*w)
    return w[0]//g, w[1]//g

def split(t):
    q,r=divmod(t,5)
    c=r%2
    return q+(r-3*c)//2,q+c

def parity_split(t):
    e=(abs(t)%2)*(1 if t>=0 else -1)
    return e,(t-e)//2

def correction(target, radius):
    x,y=target
    assert abs(x)<=2*radius+1 and abs(y)<=2*radius+1
    ex,hx=parity_split(x)
    ey,hy=parity_split(y)
    a,b=split(hx)
    c,d=split(hy)
    co=[ex,ey,a,a,b,b,c,c,d,d]
    ed=[scale(m,v) for m,v in zip(co,RES) if m!=0]
    assert all(sq(v)<=radius*radius for v in ed)
    assert tuple(map(sum,zip(*ed)))==target if ed else target==(0,0)
    assert len({direction(v) for v in ed})==len(ed)
    return ed

def nullvec(cols, nrows):
    """A nonzero rational null vector from a rectangular matrix with nullity>0."""
    k=len(cols)
    M=[[Q(c[i]) for c in cols] for i in range(nrows)]
    piv=[]
    for j in range(k):
        z=next((u for u in range(len(piv),nrows) if M[u][j]),None)
        if z is None:
            continue
        i=len(piv)
        M[i],M[z]=M[z],M[i]
        t=M[i][j]
        M[i]=[v/t for v in M[i]]
        for u in range(nrows):
            if u!=i and M[u][j]:
                t=M[u][j]
                M[u]=[v-t*w for v,w in zip(M[u],M[i])]
        piv.append(j)
        if len(piv)==nrows:
            break
    j=next(j for j in range(k) if j not in piv)
    v=[Q(0)]*k
    v[j]=Q(1)
    for i,l in enumerate(piv):
        v[l]=-M[i][j]
    assert any(v) and all(sum(v[j]*cols[j][i] for j in range(k))==0 for i in range(nrows))
    return v

def shrink(active, columns, signs, nrows):
    v=nullvec([columns[i] for i in active],nrows)
    t=min((1-signs[i])/w if w>0 else (-1-signs[i])/w
          for i,w in zip(active,v) if w)
    assert t>0
    for i,w in zip(active,v):
        signs[i]+=t*w
        assert -1<=signs[i]<=1
    short=[i for i in active if abs(signs[i])!=1]
    assert len(short)<len(active)
    return short

def rounding(vecs, radius):
    columns=[(x,y,isqrt(x*x+y*y)) for x,y in vecs]
    signs=[]
    active=[]
    # Maintain exactly zero in every processed prefix for each of three coordinates.
    fixed=[Q(0)]*3
    prior=0
    rounds=0
    for i, col in enumerate(columns):
        signs.append(Q(0))
        active.append(i)
        while len(active)>3:
            old=active
            active=shrink(old,columns,signs,3)
            for j in set(old)-set(active):
                for k in range(3):
                    fixed[k]+=signs[j]*columns[j][k]
            rounds+=1
        assert all(fixed[k]+sum(signs[j]*columns[j][k] for j in active)==0 for k in range(3))
    tail_rounds=0
    while len(active)>2:
        active=shrink(active,columns,signs,2)
        tail_rounds+=1
    for i in active:
        signs[i]=Q(1 if signs[i]>=0 else -1)
    ints=[int(s) for s in signs]
    assert all(s in (-1,1) for s in ints)
    pref=0
    for s,c in zip(ints,columns):
        pref+=s*c[2]
        prior=max(prior,abs(pref))
    assert prior<=6*radius
    edges=[scale(s,v) for s,v in zip(ints,vecs)]
    x,y=map(sum,zip(*edges))
    assert max(abs(x),abs(y))<=2*radius
    return edges,(-x,-y),rounds,tail_rounds,prior

def convex_hull(points):
    """Independent monotone-chain verification of every constructed boundary."""
    p=sorted(set(points))
    def edge(seq):
        out=[]
        for v in seq:
            while len(out)>1:
                a,b=out[-2:]
                if cross((b[0]-a[0],b[1]-a[1]),(v[0]-b[0],v[1]-b[1]))>0:
                    break
                out.pop()
            out.append(v)
        return out
    return edge(p)[:-1]+edge(p[::-1])[:-1]

def shoelace(vs):
    return sum(cross(a,b) for a,b in zip(vs,vs[1:]+vs[:1]))

def catalogue(radius):
    V=[]
    for y in range(radius+1):
        h=isqrt(radius*radius-y*y)
        for x in range(-h,h+1):
            if y==0 and x<=0:
                continue
            if gcd(x,y)==1:
                m=isqrt(radius*radius//(x*x+y*y))
                V.append(((x,y),scale(m,(x,y))))
    assert len({p for p,_ in V})==len(V)
    return sorted(V,key=cmp_to_key(lambda e,f: compare(e[0],f[0])))

def fixture(R):
    V=catalogue(R)
    reserved={direction(v) for v in RES}
    base=[v for u,v in V if u not in reserved]
    E,tar,rounds,tail,discrepancy=rounding(base,R)
    C=correction(tar,R)
    directions={direction(v) for v in E+C}
    assert len(directions)==len(E)+len(C)
    O=sorted(E+C,key=cmp_to_key(compare))
    X=[(0,0)]
    for v in O:
        assert 0<sq(v)<=R*R
        X.append(plus(X[-1],v))
    assert X.pop()==(0,0)
    Y=convex_hull(X)
    i=Y.index(X[0])
    assert X==Y[i:]+Y[:i]
    A=shoelace(X)
    assert A==shoelace(Y) and A>0
    assert len(V)-len(O)<=10
    assert all(gcd(*u)==1 and sq(v)<=R*R <sq(plus(u,v)) for u,v in V)
    H=10**9
    slo=sum(isqrt(H*H*sq(v)) for _,v in V)
    shi=slo+len(V)
    plo=sum(isqrt(H*H*sq(v)) for v in O)
    assert shi-plo<=10*R*H+len(V)+len(O)
    # 3.14159265358 < pi < 3.14159265360. Truncated ratio endpoints, not a proof of the theorem.
    pil=Q(314159265358,10**11)
    ratio=2*pil*A*H*H/(shi*shi)
    assert ratio<1
    ras=(ratio*10**9).numerator//(ratio*10**9).denominator
    print(f"R={R:3d} directions={len(V):6d} kept={len(O):6d} corr={len(C):2d} drift={tar!s:>11s} prefix={discrepancy:3d} twice-area={A:15d} certified-ratio>={ras/10**9:.9f}")
    return len(V),len(O),rounds,tail

for i,v in enumerate(RES):
    for w in RES[i+1:]:
        assert cross(v,w)!=0
nchecks=0
for R in range(40,201):
    for t in range(-2*R-1,2*R+2):
        e,h=parity_split(t)
        a,b=split(h)
        assert abs(e)<=1 and 2*h+e==t and abs(h)<=R
        assert 2*a+3*b==h and 4*max(abs(a),abs(b))<=R
        assert all(sq(v)<=R*R for v in correction((t,-t),R))
        nchecks+=1
print("exact signed closure fixtures:",nchecks)
tot=[0]*4
for R in (40,41,48,60,80,100):
    tot=[x+y for x,y in zip(tot,fixture(R))]
print("total catalogued/retained/3-coordinate reductions/2-coordinate tail reductions:",*tot)
