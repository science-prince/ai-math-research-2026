import Init
import Init.Omega

/-!
Local scalar kernel for the graph argument.
No matching theory, Tutte cut sums, or Edmonds polytope are asserted here.
-/
namespace FanRaspaudCapacity

theorem oddCutMixedCapacity {a p d : Nat} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    2 * a + 1 ≤ p + a * (2 * d) := by
  have q := Nat.mul_le_mul_left a (show 2 ≤ 2*d by omega)
  rw [Nat.mul_comm a 2] at q
  omega

theorem onlyOneCyclePairNearMinimum {a p d : Nat}
    (ha : 2 ≤ a) (hp : 1 ≤ p) (hcap : p + a * (2*d) ≤ (2*a+1)+2) :
    d ≤ 1 := by
  by_cases hd : d ≤ 1
  · exact hd
  · have q := Nat.mul_le_mul_left a (show 4 ≤ 2*d by omega)
    rw [Nat.mul_comm a 4] at q
    omega

theorem oneCyclePairExcess (a p : Nat) (hp : 1 ≤ p) :
    p + a * (2 * 1) = (2 * a + 1) + (p - 1) := by
  rw [Nat.mul_comm a]
  omega

theorem slackIdentity {h s r f e u v : Nat}
    (heq : h*(s+2*r)+e+u+v = h*s+2*f) :
    h*(2*r)+e+u+v = 2*f := by
  rw [Nat.mul_add] at heq
  omega

theorem nearDeficit {h r f e u v : Nat} (hh : 5 ≤ h) (hr : 1 ≤ r)
    (hf : f ≤ h+1) (hb : h*(2*r)+e+u+v=2*f) :
    r = 1 ∧ e+u+v ≤ 2 := by
  have hr1 : r = 1 := by
    by_cases hr2 : r ≥ 2
    · have q := Nat.mul_le_mul_left h (show 4 ≤ 2*r by omega)
      rw [Nat.mul_comm h 4] at q
      omega
    · omega
  subst r
  rw [Nat.mul_comm h] at hb
  omega

theorem noMissingCycleIncidences {a m : Nat} (ha : 2 ≤ a)
    (hu : a*(2*m) ≤ 2) : m = 0 := by
  by_cases hm : 1 ≤ m
  · have q := Nat.mul_le_mul_left a (show 2 ≤ 2*m by omega)
    rw [Nat.mul_comm a 2] at q
    omega
  · omega

theorem noAllTightBlocker {h fo g : Nat} (hh : 5 ≤ h)
    (hl : 2*h ≤ fo) (hu : fo ≤ g+2) (hg : g≤2) : False := by omega

theorem noLooseMixedBlocker {h fo : Nat} (hh : 5 ≤ h)
    (hl : 2*h ≤ fo) (hu : fo≤6) : False := by omega

theorem noOneLoosePureBlocker {h f : Nat} (hh : 5 ≤ h)
    (hf : h ≤ f) (hu : f ≤ 1) : False := by omega

theorem sharpOrder {h n s b z : Nat} (hb : 4≤b) (hs : b≤s)
    (hz : b=2*z) (hn : 2*h+2*s+2*z≤n) : 2*h+12≤n := by omega

theorem uniform68 {h n : Nat} (hh : 5 ≤ h) (hn : n ≤ 68) :
    n < 2*h*(h+2) := by
  have left : 10 ≤ 2*h := by omega
  have right : 7 ≤ h+2 := by omega
  have major := Nat.mul_le_mul left right
  omega

#print axioms oddCutMixedCapacity
#print axioms onlyOneCyclePairNearMinimum
#print axioms oneCyclePairExcess
#print axioms slackIdentity
#print axioms nearDeficit
#print axioms noMissingCycleIncidences
#print axioms noAllTightBlocker
#print axioms noLooseMixedBlocker
#print axioms noOneLoosePureBlocker
#print axioms sharpOrder
#print axioms uniform68

end FanRaspaudCapacity
