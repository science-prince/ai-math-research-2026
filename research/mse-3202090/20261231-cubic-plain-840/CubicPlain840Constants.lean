import Init

namespace CubicPlain840Constants

def t0 : Rat := 840
def x0 : Rat := 331/50
def m0 : Rat := 13300
def L : Rat := 6
def delta : Rat := 601/200
def rho : Rat := 129/10
def mu : Rat := 103/200
def c0 : Rat := 3953/500
def r0 : Rat := 53/8
def s0 : Rat := 22911/200000
def g : Rat := 1689/10000
def rPlus : Rat := r0+1/x0
def sPlus : Rat := s0+L/m0
def Q0 : Rat := rPlus*sPlus*c0/L
def sigma : Rat := 1-(1-mu)^2/2
def debt840 : Rat := g*L*c0*(rPlus*rho*delta/t0+sPlus*(4+rho*delta/t0/x0))
def leftLower : Rat := (sigma*L-1)*(2557/1000)
def rightUpper : Rat := (21/10000)+(477/100)+(3099/500)

theorem same_ceiling_parameters :
    0<c0 ∧ 0<x0 ∧ 0<s0 ∧ 0<r0 ∧ 750<t0 ∧
    L/c0<r0*s0 ∧ 1<Q0 ∧ Q0<(L*g)^2 ∧
    rPlus<7 ∧ sPlus<1 ∧ 1<r0*x0 ∧
    11100<m0*x0/c0 ∧ L/c0+L/(m0*x0)<1 := by decide +kernel

theorem plain_840_cost :
    debt840=(1527854748112533775959:Rat)/246528800000000000000 ∧
    debt840<3099/500 ∧
    rightUpper<leftLower ∧ leftLower-rightUpper=419561/40000000 := by decide +kernel

theorem cube_and_grid_endpoint :
    t0^3=592704000 ∧
    (25:Nat)+24*24695998=592703977 ∧
    (25:Nat)+24*24695999=592704001 ∧
    (592704000:Nat)<1000000001 := by decide +kernel

theorem exact_grid_quotient (j : Nat) :
    25+24*j<592704000 ↔ j<24695999 := by omega

theorem index_in_width {r w R S m : Nat} (hr : r<R) (hw : w<S) :
    r*m+w≤(R-1)*m+(S-1) := by
  have hR : r≤R-1 := by omega
  have hS : w≤S-1 := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_right m hR) hS

theorem centered_twice_integer {r w R S m : Nat} (hr : r<R) (hw : w<S) :
    let W : Int := (((R-1)*m+(S-1):Nat):Int);
    let A : Int := ((r*m+w:Nat):Int);
    (-W≤2*A-W ∧ 2*A-W≤W) := by
  have h := index_in_width (m:=m) hr hw
  dsimp
  omega

#print axioms same_ceiling_parameters
#print axioms plain_840_cost
#print axioms cube_and_grid_endpoint
#print axioms exact_grid_quotient
#print axioms index_in_width
#print axioms centered_twice_integer

end CubicPlain840Constants
