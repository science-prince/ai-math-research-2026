from math import gcd
from sympy import symbols, expand, isprime
if not __debug__:raise RuntimeError("Assertions required")
P,Q=277,21
assert isprime(P) and gcd(P,Q)==1
assert P*Q==5817 and 2*P**2<Q**4 and P**4<4*Q**7 and P**5<48*Q**8
assert P**4>68*Q**6 and P**10>68*(P*Q)**6
print("X P Q:",P*Q,P,Q)
print("2P² vs Q⁴:",2*P**2,Q**4)
print("P⁴ vs 4Q⁷:",P**4,4*Q**7)
print("P⁵ vs 48Q⁸:",P**5,48*Q**8)
print("P⁴ vs 68Q⁶:",P**4,68*Q**6)
Q,L,U,T,W,A,H,J=symbols("Q L U T W A H J")
assert expand(4*(Q**4+L*U**2)-(2*Q**2-T)**2-(4*L*U**2+4*T*Q**2-T**2))==0
print("PASS: first residue identity")
for sign in [1,-1]:
 K=sign*(H**2*A-W**2)
 twoKQ2=H**2*J+T*K
 assert expand(sign*twoKQ2+T*W**2-H**2*(T*A+sign*J))==0
print("PASS: both signs of the second residue identity")
