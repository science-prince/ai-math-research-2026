#!/usr/bin/env python3
"""Generate positive-polynomial Lean certificates. Uses SymPy only at generation."""
import sympy as s

x,y = s.symbols("x y")
Q = lambda e: s.Poly(e,x,y,domain="ZZ")

def premises(second):
    return " (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)" if second else " (x : Int) (hx : 0 ≤ x)"

def mono(c,i,j):
    atom = str(c)
    proof = f"(by decide : 0 ≤ ({c} : Int))"
    for name,h,k in (("x","hx",i),("y","hy",j)):
        if k:
            atom += f" * {name}^{k}"
            proof = f"(Int.mul_nonneg {proof} (Int.pow_nonneg {h}))"
    return f"({atom})", proof

def support_expr(terms):
    expr = "0"
    proof = "(Int.le_refl 0)"
    for (i,j),c in terms:
        m,z = mono(int(c),i,j)
        expr = f"({expr} + {m})"
        proof = f"(Int.add_nonneg {proof} {z})"
    return expr,proof

def cert(name,expr,P, unfold,second=True):
    coeff=P.coeff_monomial(1)
    assert coeff>0
    terms=[(ij,c) for ij,c in reversed(P.terms()) if ij!=(0,0)]
    assert all(c>0 for _,c in terms)
    exp,code=support_expr(terms)
    print(f"""private theorem {name}{premises(second)} :
    0 < {expr} := by
  have E : {expr} = ({coeff} : Int) + {exp} := by
    simp only [{unfold}]
    grind only
  rw [E]
  exact Int.add_pos_of_pos_of_nonneg (by decide) {code}""")
    print()

def shifts(d,e):
    p=d*e;t=d+e
    return t+1,t+p-1,t+p,p,t

def beta(k,d,e):
    B,C,F,_,_=shifts(d,e)
    return d**k+e**k+F**k-B**k-C**k

def sign_poly(d,e,j,sgn):
    B,C,F,p,t=shifts(d,e)
    L=15*p**2+15*p*t-7*p-14*t
    z=L-j
    return sgn*(z**7+(z+6*B)**7+(z+6*C)**7-(z+6*d)**7-(z+6*e)**7-(z+6*F)**7)

def sign_cert(tag, ds, es, d, e, lower,second):
    ev=f"({ds}) ({es})"
    for j,sign,suffix in [(lower,-1,"lo"),(lower-1,1,"hi")]:
        expr=("(-" if sign<0 else "")+f"G (T {ev} - {j}) {ev}"+(")" if sign<0 else "")
        cert(tag+"_"+suffix,expr,sign_poly(d,e,j,sign),"G, T, offsetB, offsetC, offsetF",second)

for k in range(3,8):
    cert("beta"+str(k),f"beta {k} (x+1) (y+2)",beta(k,Q(x+1),Q(y+2)),"beta, offsetB, offsetC, offsetF")

sign_cert("bulk","x+5","y+5",Q(x+5),Q(y+5),2,True)
for d,min_e,L in [(1,5,3),(2,2,3),(3,3,3),(4,5,2)]:
    sign_cert(f"row{d}",str(d),f"x+{min_e}",Q(d),Q(x+min_e),L,False)
