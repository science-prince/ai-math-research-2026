from fractions import Fraction as F
B=F(49,25); T=B*B; lo=F(66,25); hi=F(529,200)
poly=lambda u:(T+1)*u*u-8*(T+1)*u+T*T+T+16
def f(x,D):return (x+D*D-4)**2/(4*x*D*D)
compiled={
 "root_polynomial_low":poly(lo*lo),
 "root_polynomial_high":poly(hi*hi),
 "alternate_other_22_margin_high":1-2*f(F(2),hi),
 "alternate_other_TT_margin_high":1-2*f(T,hi),
 "alternate_other_13_margin_high":1-f(F(1),hi)-f(F(3),hi),
 "cross_0A_margin_high":F(19,25)**2-f(F(1),hi),
 "cross_TA_margin_high":F(19,25)**2-f(T,hi),
 "cross_2B_margin_high":F(7,10)**2-f(F(2),hi),
 "cross_TB_margin_high":F(7,10)**2-f(T,hi),
 "high_pair_2_margin_high":F(3,4)**2-f(F(2),hi),
 "high_pair_hi_margin_high":F(3,4)**2-f(hi*hi,hi),
 "low_pair_upper_margin":F(1,2)-(1-2/T),
 "witness_qB_lower_margin":f(T,lo)-F(1,4),
}
assert compiled["root_polynomial_low"]<0 and all(x>0 for k,x in compiled.items() if k!="root_polynomial_low")
print({k:str(v) for k,v in compiled.items()})
