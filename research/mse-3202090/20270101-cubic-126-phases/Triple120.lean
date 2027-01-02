import Init

namespace CubicTriple120

theorem split (m e : Nat) (h : m%120=e) :
    m%360=e ∨ m%360=e+120 ∨ m%360=e+240 := by
  let a := m/120%3
  have ha : a<3 := Nat.mod_lt _ (by decide)
  have b : m%360=e+120*a := by
    rw [←h]
    exact Nat.mod_mul (x:=m) (a:=120) (b:=3)
  omega

theorem lift (m e : Nat) (P : Prop) (h : m%120=e)
    (a : m%360=e → P) (b : m%360=e+120 → P) (c : m%360=e+240 → P) :
    P := by
  rcases split m e h with z|z|z
  · exact a z
  · exact b z
  · exact c z

theorem lifted_distinct (e : Nat) (he : e<120) :
    e<360 ∧ e+120<360 ∧ e+240<360 ∧ e≠e+120 ∧ e≠e+240 ∧ e+120≠e+240 := by
  omega

#print axioms split
#print axioms lift
#print axioms lifted_distinct
end CubicTriple120
