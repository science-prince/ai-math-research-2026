import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace A023393EmptyAcuteLeaves

structure AcuteCell where
  mode : Nat
  style : Nat
  piece : Nat
  path : String
  child : String
  upper0 : Nat
  upper1 : Nat

def good (c : AcuteCell) : Bool :=
  decide (c.upper0^2+c.upper1^2<4000000)

def table : List AcuteCell := [
  ⟨14,0,0,"RL","L",1126,1650⟩,
  ⟨14,4,0,"LRL","L",1106,1650⟩,
  ⟨14,4,1,"L","L",1126,1650⟩,
  ⟨17,0,0,"RLL","L",1126,1650⟩,
  ⟨17,0,0,"RLR","L",1126,1650⟩,
  ⟨17,4,0,"LRLL","L",1106,1650⟩,
  ⟨17,4,0,"LRLR","L",1106,1650⟩,
  ⟨17,4,1,"L","L",1126,1650⟩
]
theorem all_checked : table.all good=true := by decide +kernel
theorem count : table.length = 8 := by decide +kernel

theorem opposite_pair_lower_on_milliscale {r s z : ℝ}
    (crossPlus : 4≤(r/1000)^2+(s/1000)^2-2*(r/1000)*(s/1000)*z)
    (crossMinus : 4≤(r/1000)^2+(s/1000)^2-2*(r/1000)*(s/1000)*(-z)) :
    4000000≤r^2+s^2 := by
  nlinarith only [crossPlus,crossMinus]

theorem empty_acute (c : AcuteCell) (yes : good c=true) {r s : ℝ}
    (r0 : 0≤r) (s0 : 0≤s) (r1 : r≤c.upper0) (s1 : s≤c.upper1)
    (angle : 4000000≤r^2+s^2) : False := by
  have a := (sq_le_sq₀ r0 (r0.trans r1)).2 r1
  have b := (sq_le_sq₀ s0 (s0.trans s1)).2 s1
  have q : c.upper0^2+c.upper1^2<4000000 := of_decide_eq_true yes
  have q' : ((c.upper0:ℝ)^2+(c.upper1:ℝ)^2)<4000000 := by exact_mod_cast q
  linarith only [a,b,q',angle]

theorem every_empty_acute {c : AcuteCell} (inside : c∈table) {r s : ℝ}
    (r0 : 0≤r) (s0 : 0≤s) (r1 : r≤c.upper0) (s1 : s≤c.upper1)
    (angle : 4000000≤r^2+s^2) : False :=
  empty_acute c (List.all_eq_true.mp all_checked c inside) r0 s0 r1 s1 angle

end A023393EmptyAcuteLeaves

#print axioms A023393EmptyAcuteLeaves.all_checked
#print axioms A023393EmptyAcuteLeaves.count
#print axioms A023393EmptyAcuteLeaves.opposite_pair_lower_on_milliscale
#print axioms A023393EmptyAcuteLeaves.every_empty_acute
