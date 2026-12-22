#!/usr/bin/env python3
"""
Exact-rational interval certificate for the numerical comparisons in PROOF.md.
No floating-point output is used to accept any inequality. A floating-point
angle merely proposes a rational point for a rigorously checked concavity bound.
"""
from fractions import Fraction as Q
from math import isqrt, factorial, acos, sqrt
from functools import lru_cache
import sys
from pathlib import Path

# Outward interval arithmetic, rounded to a fixed 10^-15 grid.
SCALE = 10**15
def down(x): return Q(x*SCALE//1,SCALE)
def up(x): return -down(-x)
class I:
    __slots__ = 'a','b'
    def __init__(self,a,b=None):
        self.a,self.b=down(Q(a)),up(Q(a if b is None else b))
        assert self.a<=self.b
    def __add__(x,y):
        y=it(y); return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x): return I(-x.b,-x.a)
    def __sub__(x,y): return x+-it(y)
    def __rsub__(x,y): return it(y)+-x
    def __mul__(x,y):
        y=it(y); v=[x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=it(y)
        assert y.a>0 or y.b<0
        return x*I(1/y.b,1/y.a)
    def __rtruediv__(x,y):return it(y)/x
    def __repr__(x):return '['+dstr(x.a)+','+dstr(x.b)+']'
def it(x): return x if isinstance(x,I) else I(x)
def dstr(x):
    y=x*SCALE
    assert y.denominator==1
    y=y.numerator
    return ('-' if y<0 else '')+str(abs(y)//SCALE)+'.'+str(abs(y)%SCALE).zfill(15)

def floor_sqrt_grid(q):
    z=q*SCALE*SCALE
    return Q(isqrt(z.numerator//z.denominator),SCALE)
def sqrti(i):
    assert i.a>=0
    return I(floor_sqrt_grid(i.a),floor_sqrt_grid(i.b)+Q(1,SCALE))

@lru_cache(None)
def sin0(q):
    # Taylor polynomials of consecutive parity straddle sin on [0,2].
    assert 0<=q<=2
    terms=[(-1)**j*q**(2*j+1)/factorial(2*j+1) for j in range(12)]
    return I(sum(terms),sum(terms[:-1]))
@lru_cache(None)
def cos0(q):
    assert 0<=q<=2
    terms=[(-1)**j*q**(2*j)/factorial(2*j) for j in range(12)]
    return I(sum(terms),sum(terms[:-1]))
def sin(i):
    # All sin arguments used here are in [0,1.5].
    i=it(i); assert 0<=i.a<=i.b<=Q(3,2)
    return I(sin0(i.a).a,sin0(i.b).b)
def cos(i):
    i=it(i); assert 0<=i.a<=i.b<=2
    return I(cos0(i.b).a,cos0(i.a).b)
def atan_series(q):
    v=[(-1)**j*q**(2*j+1)/(2*j+1) for j in range(16)]
    return I(sum(v),sum(v[:-1]))
pi=16*atan_series(Q(1,5))-4*atan_series(Q(1,239))
turn=2*pi
sqrt3=sqrti(I(3))
al=1/sqrt3
B=Q(3); c=Q(8,3)

# Direct rational bracketing, no dependence on inverse trig libraries.
d=I(Q('0.33489615843937'),Q('0.33489615843939'))
g=I(Q('0.95176449932082'),Q('0.95176449932085'))
assert sin(Q(d.a,2)).b<Q(1,6)<sin(Q(d.b,2)).a
assert cos(Q(g.b,2)).b<Q(8,9)<cos(Q(g.a,2)).a
assert (I(19)*d).a>turn.b
assert cos(d*2).a>Q(3,4)  # q'' convexity proof on [d/2,d]
assert turn.b<Q("6.283186")
print('pi',pi,'delta',d,'gamma_doubled',g,'shell count <= 18')

def H(x):
    return 9*al*sin(x)+3*sin(it(x)/2)
def HD(x):
    return 9*al*cos(x)+Q(3,2)*cos(it(x)/2)
base_core=p0c=al*c*c+c/2
assert HD(Q('0.42')).a>p0c.b
for m in (14,15,16):
    reg=1+m*H(turn/m)
    if m==14: assert reg.b<42
    # This covers even arbitrary/padded outer directions; no min-gap used.
    # k≥7 long gaps already exceed one turn.
    assert (7*g).a>turn.b
    assert ((turn-g)/(m-1)).b<Q('0.42')
    long=[]
    for k in range(1,7):
        q=(turn-k*g)/(m-k)
        assert q.a>=0
        u=1+k*H(g)+(m-k)*H(q)
        assert u.b<42
        long.append(u)
    print('outer m',m,'regular',reg,'max long >=1',max(row.b for row in long))

def radius_upper(e):
    if e>=d.a:return c
    v=(d+e)/2
    z=1-9*sin(v)*sin(v)
    qi=3*cos(v)-sqrti(z)
    return min(c,qi.b)

def surplus_upper(e,lam):
    r=radius_upper(e)
    w=max(Q(0),e-d.a)
    A=al.b*r*r   # rounding upwards is valid for sin(2*t)≥0
    C=r/2
    if A+C<=lam: return Q(0)
    af,cf,lf=map(float,(A,C,lam))
    # A candidate only, not a trusted proof step.
    u=(-cf+sqrt(cf*cf+8*af*(lf+af)))/(4*af)
    t=Q(round(acos(max(-1.,min(1.,u)))*10**9),10**9)
    assert 0<=t<=Q(3,4)
    val=A*sin(2*t)+r*sin(t)-2*lam*t
    der=2*A*cos(2*t)+r*cos(t)-2*lam
    err=max(abs(der.a),abs(der.b))*(pi.b/2)
    return up(w*(A+C-lam)+val.b+err)

def deficit_at(m,z):
    mean=turn/m
    x=d+z
    return H(mean)+HD(mean)*(x-mean)-H(x)
def deficit_lower(m,a,b):
    ebar=turn/m-d
    if b<=ebar.a:return max(0,deficit_at(m,b).a)
    if a>=ebar.b:return max(0,deficit_at(m,a).a)
    return Q(0)

# F(e) <= A0 + B0*e + T*D(e). Interiors are rigorous:
# F nondecreasing and D unimodal, hence use right-end F and min D.
ledger=[]
params={15:(Q('3.5'),Q('0.005'),Q('1.25'),Q('10.3')),
        16:(Q('3.45'),Q('0.015'),Q('1.26'),Q('8.75'))}
for m,(lam,A0,B0,T) in params.items():
    S=turn-m*d; upper=1+m*H(turn/m)
    assert S.b<={15:Q("1.259744"),16:Q("0.924848")}[m]
    assert (upper-42).b<={15:Q("0.058011"),16:Q("0.180040")}[m]
    final=1+m+turn*lam+m*A0+B0*S+T*(upper-42)
    assert final.b<42
    step=Q(1,2000)
    bound=min(S.b,g.b-d.a)
    z=Q(0); margin=Q(100); n=0
    while z<bound:
        y=min(z+step,bound)
        f=surplus_upper(y,lam)
        lower=A0+B0*z+T*deficit_lower(m,z,y)
        assert f<=lower, (m,z,y,float(f),float(lower))
        ledger.append((m,z,y,int(f*SCALE),int(down(lower)*SCALE)))
        margin=min(margin,lower-f)
        z=y;n+=1
    print('inner with outer deficit m',m,'cells',n,'min margin',float(margin),'total upper',final)

lam=Q('3.435')
S=turn-17*d
assert d.b<S.a and S.b<2*d.a
f0=surplus_upper(Q(0),lam)
fcut=surplus_upper(d.b,lam)
frem=surplus_upper(S.b-d.a,lam)
fmax=surplus_upper(S.b,lam)
B17a=1+17+turn*lam+15*f0+fcut+frem
B17b=1+17+turn*lam+16*f0+fmax
assert B17a.b<42 and B17b.b<42
assert max(15*f0+fcut+frem,16*f0+fmax)<=Q('2.274')
print('m=17 two extremal upper bounds',B17a,B17b)
lam=Q('3.43')
S=turn-18*d
assert 0<S.a and S.b<d.a
B18=1+18+turn*lam+17*surplus_upper(Q(0),lam)+surplus_upper(S.b,lam)
assert B18.b<42
assert 17*surplus_upper(Q(0),lam)+surplus_upper(S.b,lam)<=Q('1.070')
print('m=18 upper bound',B18)
print('PASS: all shell cases contradicted.')


# Regenerate both the per-cell rational ledger and its independent exact Nat checks.
if len(sys.argv)>1:
    assert sys.argv[1:]==["--write-ledger"]
    rows=len(ledger)
    assert rows==2468
    lines=["m,e_left,e_right,mesh_fee_upper,mesh_envelope_lower"]
    lines.extend(f"{m},{u},{v},{x},{y}" for m,u,v,x,y in ledger)
    Path("interval-ledger.csv").write_text("\n".join(lines)+"\n")

    lines=["import Lean", "", "namespace RadiusSevenLedger",
           "set_option maxRecDepth 10000", "set_option maxHeartbeats 2000000",
           "-- Source: outward rational interval replay, mesh 10^-15.",
           "-- These are exact comparisons of the supplied enclosures, not a Lean",
           "-- implementation of the real geometry or the interval generator."]
    names=[]
    for i in range(0,rows,64):
        j=i//64
        vals=",\n  ".join(f"({x}, {y})" for _,_,_,x,y in ledger[i:i+64])
        tab=f"chunk{j}"
        proof=f"check{j}"
        lines += [f"def {tab} : List (Nat × Nat) := [\n  "+vals+"]",
                  f"theorem {proof} : ({tab}.all fun (x,y) => decide (x ≤ y)) = true := by",
                  "  decide +kernel",
                  f"#print axioms {proof}"]
        names.append(tab)
    lines += ["def chunks : List (List (Nat × Nat)) := ["+", ".join(names)+"]",
              "theorem countCells : (chunks.map List.length).sum = 2468 := by",
              "  decide +kernel", "#print axioms countCells",
              "end RadiusSevenLedger"]
    Path("IntervalLedger.lean").write_text("\n".join(lines)+"\n")
