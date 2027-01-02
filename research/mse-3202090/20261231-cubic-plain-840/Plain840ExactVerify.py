from fractions import Fraction as F

# Exact reproduction of the parameter and terminal comparisons.
T = 840
x0, m0, K0 = F(331, 50), 13300, 11100
L, E, rho, mu = 6, F(601, 200), F(129, 10), F(103, 200)
c0, r0, s0, g = F(3953, 500), F(53, 8), F(22911, 200000), F(1689, 10000)
rplus, splus = r0 + 1/x0, s0 + F(L, m0)
Q0 = rplus * splus * c0 / L
assert 750 < T and 0 < r0*x0-1
assert L/c0 < r0*s0 and 1 < Q0 < (L*g)**2
assert rplus < 7 and splus < 1 and K0 < m0*x0/c0
assert L/c0 + L/(m0*x0) < 1
assert F(2)*F(56,5)/K0 + F(2,L*K0**2) < F(21,10000)
assert F(1,3) < mu < 1
sigma = 1 - (1-mu)**2/2
amplitude = g*L*c0*rho*E * (rplus + splus/x0)
norm_cost = 4*g*L*c0*splus
cost = norm_cost + amplitude/T
assert cost == F(1527854748112533775959, 246528800000000000000)
assert cost < F(3099,500)
rhs = F(21,10000) + F(477,100) + F(3099,500)
lhs = (sigma*L-1) * F(2557,1000)
assert lhs-rhs == F(419561,40000000)
cutoff = T**3
count = ((cutoff-1)-25)//24 + 1
assert (cutoff,count,25+24*(count-1),25+24*count) == (592704000,24695999,592703977,592704001)
assert cutoff < 1000000001
print("geometry_CAPACITY_AND_N_R_S = PASS")
print("Q0 =", Q0, "; below cap", (L*g)**2, sep=" ")
print("cost =", cost, "<", F(3099,500))
print("rhs =", rhs, "<", lhs, "= lhs; margin =", lhs-rhs)
print("cube cutoff =", cutoff, "; grid slots =", count, "; last grid =", 25+24*(count-1))
print("No new finite residues checked.")
