"""Signed zonotope tests. Adapted rational three-row balancing and convex
hull helpers from prior personal PR #339; optimized correction, cap/loss
identities, symmetry/parity and replay below are the new checks.
"""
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

def optimized_axis(d, R):
    e = R-((R-d)%2)
    e *= -1 if d<0 else 1
    t=(d-e)//2
    assert (d-e)%2==0 and abs(d)<=2*R and abs(t)*2<=R+2
    T=abs(t)
    A=isqrt(R*R//5)
    B=isqrt(R*R//10)
    if 10*T<=R:
        a=next(a for a in (A,A-1,A-2) if (T-2*a)%3==0)
        b=(T-2*a)//3
        assert b<0<a
    else:
        b=B-((B-T)%2)
        a=(T-3*b)//2
        assert (T-3*b)%2==0 and a<0<b
    if t<0:
        a,b=-a,-b
    assert e+4*a+6*b==d
    assert abs(e)<=R and 5*a*a<=R*R and 10*b*b<=R*R
    return e,a,b

def optimized_correction(target, R):
    ex,a,b=optimized_axis(target[0],R)
    ey,c,d=optimized_axis(target[1],R)
    multi=[ex,ey,a,a,b,b,c,c,d,d]
    ed=[scale(m,v) for m,v in zip(multi,RES) if m]
    assert tuple(map(sum,zip(*ed)))==target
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

H=1<<24

def rounding(vecs, radius):
    columns=[(x,y,isqrt(H*H*(x*x+y*y))) for x,y in vecs]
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
    assert prior<=6*radius*H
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


def areaPair(lst):
    p=(0,0)
    ans=0
    for x in lst:
        ans+=cross(p,x)
        p=plus(p,x)
    return ans

def areaMix(u,v):
    a=b=(0,0)
    ans=0
    for x,y in zip(u,v):
        ans+=cross(a,y)+cross(b,x)
        a,b=plus(a,x),plus(b,y)
    return ans

def closed_vertices(edges):
    pts=[(0,0)]
    for e in edges:
        pts.append(plus(pts[-1],e))
    assert pts.pop()==(0,0)
    return pts

def cap2z(vectors):
    # Actual integer polygon 2Z with all +/- full generators.
    w=[v for v in vectors if v!=(0,0)]
    c=shoelace(closed_vertices(w+[scale(-1,v) for v in w]))
    assert c==2*areaPair(w)
    return c

def normLow(v, s=H):
    return isqrt(s*s*sq(v))

def parity_fixture(R2):
    # Fractional radii are tested via exact squared radius R2.
    out=[]
    for y in range(isqrt(R2)+1):
        h=isqrt(R2-y*y)
        for x in range(-h,h+1):
            if y==0 and x<=0:
                continue
            if gcd(x,y)==1:
                out.append(scale(isqrt(R2//(x*x+y*y)),(x,y)))
    p=tuple(sum(u[j] for u in out)%2 for j in (0,1))
    assert p==(isqrt(R2)%2,)*2
    return len(out)

def lattice_fixture(R):
    V=catalogue(R)
    reserved={direction(v) for v in RES}
    base=[v for u,v in V if u not in reserved]
    E,tar,calls,tail,pref=rounding(base,R)
    fix=optimized_correction(tar,R)
    W=sorted(E+fix,key=cmp_to_key(compare))
    U=closed_vertices(W)
    h=convex_hull(U)
    i=h.index(U[0]); assert U==h[i:]+h[:i]
    assert all(0<sq(v)<=R*R for v in W)
    membership={direction(v):v for v in W}
    assert len(membership)==len(W)
    full=[v for u,v in V]
    retain=[]
    for d,v in V:
        w=membership.get(d,(0,0))
        k=abs(w[0]//d[0]) if d[0] else abs(w[1]//d[1])
        assert not cross(v,w)
        retain.append(scale(k,d))
    delta=[plus(x,scale(-1,y)) for x,y in zip(full,retain)]
    z=cap2z(full); q=cap2z(retain); zlost=cap2z(delta)
    L4=areaMix(retain,delta)+2*areaPair(delta)
    assert z-q==2*L4-zlost
    A=shoelace(U)
    orient=q-4*A
    assert orient>=0
    # Weighted prefix errors certified in scaled integers. Absolute odd
    # primitive <= twice a half-circle estimate; use 22/7 > pi.
    Gnum=pref+len(base)+sum(normLow(v)+1 for v in fix)
    assert 7*orient*H*H <= 198*Gnum*Gnum
    reserveLow=sum(normLow(v) for v in fix)
    assert 1000*reserveLow>=H*(8006*R-62000)
    dvec=tuple(map(sum,zip(*delta)))
    assert dvec[0]%2==R%2 and dvec[1]%2==R%2
    pv=[sum(v[j] for v in full)%2 for j in range(2)]
    assert pv==[R%2]*2
    print(f"R={R} slopes={len(V)} kept={len(U)} drift={tar} exact_twice_area={A} four_times_cap={z} four_times_orientation_gap={orient} correction_edges={len(fix)}")
    return len(V),len(W),calls,tail

# Independent exact tests: projection sum vs pair formula, direct walk
# vs elementwise determinant sum, widths after controlled shortenings.
import random
rng=random.Random(20261223)
checks=0
for R in range(2,9):
    vv=catalogue(R)
    for _ in range(256):
        W=[(u,v) for u,v in vv if rng.randrange(3)==0]
        if len(W)<2: continue
        fs=[]; rs=[]
        for u,v in W:
            fs.append(v)
            k=isqrt(R*R//sq(u))
            rs.append(scale(rng.randrange(k+1),u))
        ds=[plus(x,scale(-1,y)) for x,y in zip(fs,rs)]
        f,r,z=(sum(abs(cross(x,y)) for i,x in enumerate(row) for y in row[i+1:]) for row in (fs,rs,ds))
        L4=sum(abs(cross(x,y)) for x in ds for y in fs)
        assert L4==areaMix(rs,ds)+2*z
        assert f-r==L4-z
        assert cap2z(fs)==2*f and cap2z(rs)==2*r and cap2z(ds)==2*z
        checks+=1
print("Independent projection/cap/loss fixtures:",checks)

# Integer arithmetic validation of the explicit lower reserve constants.
S=10**9
s5=2236067977; s10=3162277660
assert s5*s5<5*S*S and s10*s10<10*S*S
count=0; fb=[0,0]
for R in range(100,401):
    for d in range(-2*R,2*R+1):
        e,a,b=optimized_axis(d,R)
        assert 1000*(abs(e)*S+2*s5*abs(a)+2*s10*abs(b))>=S*(4003*R-31000)
        fb[(5*abs(d-e)>R)]+=1
        count+=1
print("Optimized reserve integer displacements:",count,"branches:",*fb)

# Enumerate more than only integer radii, avoid rounding in the cutoff.
pc=sum(parity_fixture(r2) for r2 in range(1,521))
print("Exact parity for squared bounds:",520,"total unoriented slope records:",pc)

total=[0]*4
for R in (100,101,123,144,151,179):
    total=[x+y for x,y in zip(total,lattice_fixture(R))]
print("Total catalogued/retained/reductions/tail reductions:",*total)
