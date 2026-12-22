#!/usr/bin/env python3
"""Independent exact polynomial audit; all calculations are rational."""
from fractions import Fraction as F

# Coefficients in Q[z]/(2z^2-9z-1), represented by u+vz.
zero, one, z = (F(0), F(0)), (F(1), F(0)), (F(0), F(1))
def q(x):
    return F(x), F(0)
def add(a, b):
    return a[0] + b[0], a[1] + b[1]
def neg(a):
    return -a[0], -a[1]
def mul(a, b):
    s = a[1] * b[1]
    return a[0]*b[0] + s/2, a[0]*b[1] + a[1]*b[0] + 9*s/2
def p_add(a,b):
    return [add(a[i] if i<len(a) else zero, b[i] if i<len(b) else zero)
            for i in range(max(len(a),len(b)))]
def p_neg(a):
    return [neg(c) for c in a]
def p_mul(a,b):
    ans = [zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            ans[i+j] = add(ans[i+j], mul(x,y))
    return ans
def comp(a,b):
    out = a[-1:]
    for c in a[-2::-1]:
        out = p_add(p_mul(out,b),[c])
    return out
def diff(a):
    return [mul(q(i),a[i]) for i in range(1,len(a))]
def eval_at(a,x):
    return comp(a,[q(x)])[0]
def jet(a,x):
    return [eval_at(a,x),eval_at(diff(a),x),eval_at(diff(diff(a)),x)]
def minus(a,b):
    return add(a,neg(b))

v = [zero,one]
# Reconstruct from the Newton-form interpolation, rather than copying coefficients.
p = p_add([one],p_mul(p_mul([q(-1),one],[q(-2),one]), [add(q(F(1,2)),mul(q(-3),z)),z]))
p_shift1,p_shift2=comp(p,[q(-1),one]),comp(p,[q(-2),one])
g1,g2=p_add(v,p_neg(p_shift1)),p_add(v,p_neg(p_shift2))
r = p_add(comp(p,g1),comp(p,g2))
assert [eval_at(p,i) for i in (1,2,3)] == [one,one,q(2)]
l3,r3=jet(p,3),jet(r,3)
assert l3[:2] == r3[:2]
jump3=minus(r3[2],l3[2])
assert jump3==mul(q(F(-21,2)),z)
a_lo,a_hi = -F(11,100),-F(1,10)
s_lo,s_hi=9-4*a_hi,9-4*a_lo
assert s_lo*s_lo < 89 < s_hi*s_hi and a_hi < 0
# The second root is in (4,5), so p(0)=2-6z<0 there.
assert 4 < (9+s_lo)/4 < (9+s_hi)/4 < 5
# Next right-only polynomial near 4 and its independently differentiated jets.
rh4=p_add(comp(p,p_add(v,p_neg(comp(r,[q(-1),one])))),comp(r,g2))
l4,r4=jet(r,4),jet(rh4,4)
assert l4[:2] == r4[:2]
assert eval_at(g1,4) == q(2) and eval_at(g2,4) == q(3)
rho = eval_at(diff(p),2)
coef = minus(one,rho)
coef = minus(mul(coef,coef),rho)
assert coef==(F(1,4),F(13,2))
jump4=minus(r4[2],l4[2])
assert jump4==mul(jump3,coef)
assert coef[0]+coef[1]*a_hi<0
print("cubic values p(1),p(2),p(3) = 1,1,2")
for name, xs in [("left3",l3),("right3",r3),("left4",l4),("right4",r4)]:
    print(name, [(str(u),str(w)) for u,w in xs])
print("jump3 = -21*z/2 > 0 at lower root")
print("jump4 = jump3*(1/4+(13/2)*z) < 0 at lower root")
print("first-jet matches, both factor sign certificates and no floating arithmetic")
