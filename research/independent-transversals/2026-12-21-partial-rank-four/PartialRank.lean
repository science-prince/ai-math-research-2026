import Std
set_option autoImplicit false

namespace PartialRank
theorem spendPoint (n d a x : Int) :
    a*(2*d-a)*((2*n-5)*d-x+a) =
      a*(2*n-5)*d*d + a*(d-a)*(a+(2*n-7)*d) + (d-x)*a*(2*d-a) := by
  grind

theorem rowRecombine (n d x w : Int) :
    (d-x)*((n-1)*(2*n-5)*d*d-2*(n-2)*d*x) + x*(2*n-5)*d*d
      + (2*n-7)*d*x*(d-x) + (d-x)*x*(2*d-x) + 2*(2*n-7)*d*w =
      (2*n-5)*d*d*d + (d-x)*((n-2)*(2*n-5)*d*d-d*x-x*x) + 2*(2*n-7)*d*w := by
  grind

theorem conflictThreeByThree (e w t : Int) (he : 0 ≤ e) (he' : e ≤ 3)
    (hw : w = e*(e-1)/2) (ht : t = if e = 3 then 1 else 0) :
    (if e = 0 then 1 else 0) = 1-e+w-t ∧ 3*t ≤ w := by
  have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
  rcases h with h|h|h|h <;> subst e <;> grind

theorem cycleRatio3 (n : Int) :
    (2*n-4)*(2*n-9)+6 = (2*n-6)*(2*n-7) := by grind

theorem cycleRatio2 (n : Int) :
    6*(n-2)*(2*n-3) - (2*n-4)*(2*n-5) = 8*(n-2)*(n-1) := by grind

theorem deficitGap (n d x : Int) (hn : 4 ≤ n) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hxd : x ≤ d) :
    4*d*d ≤ (n-2)*(2*n-5)*d*d-d*x-x*x := by
  have ha : 0 ≤ n-2 := by omega
  have hb : 2 ≤ n-2 := by omega
  have hc : 3 ≤ 2*n-5 := by omega
  have hh : 6 ≤ (n-2)*(2*n-5) := calc
    6 ≤ (n-2)*3 := by omega
    _ ≤ (n-2)*(2*n-5) := Int.mul_le_mul_of_nonneg_left hc ha
  have hl := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hh hd) hd
  have hdx := Int.mul_le_mul_of_nonneg_left hxd hd
  have hxx : x*x ≤ d*d :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hxd hx) hdx
  grind

theorem wedgeGap (n : Int) (hn : 4 ≤ n) :
    2 ≤ (2*n-4)*2*(2*n-7)-6 := by
  have h : 4 ≤ (2*n-4)*(2*n-7) := calc
    4 ≤ (2*n-4)*1 := by omega
    _ ≤ (2*n-4)*(2*n-7) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  grind

theorem increasingFactor (a b : Int) (ha : 0 ≤ a) (hb : 1 ≤ b) :
    a*(b-1) ≤ (a+1)*b := by grind

theorem aggregateAssembly (n d t3 a3 a4 s delta wedge tri : Int)
    (hn : 4 ≤ n) (hA : a3 = t3+d*(n-2)*delta+wedge-tri)
    (hS : 4*a4 = d*(2*n-9)*a3+s)
    (ht : 6*t3 = (2*n-4)*2*n*(2*n-5)*d*d*d)
    (h : 2*n*(2*n-5)*d*d*d*d+4*d*d*delta+2*(2*n-7)*d*wedge ≤ s) :
    (2*n-4)*d*d*delta + ((2*n-4)*2*(2*n-7)-6)*d*wedge + 6*d*tri
      ≤ 4*(2*n-4)*a4-(2*n-6)*(2*n-7)*d*a3
      := by
  have hpos : 0 ≤ 2*n-4 := by omega
  have hm := Int.sub_le_sub_right (Int.mul_le_mul_of_nonneg_left h hpos) (6*d*a3)
  have hbase :
    (2*n-4)*(2*n*(2*n-5)*d*d*d*d+4*d*d*delta+2*(2*n-7)*d*wedge)
      = d*((2*n-4)*2*n*(2*n-5)*d*d*d) +
          (2*n-4)*(4*d*d*delta+2*(2*n-7)*d*wedge) := by grind
  rw [← ht] at hbase
  have hleft :
    (2*n-4)*(2*n*(2*n-5)*d*d*d*d+4*d*d*delta+2*(2*n-7)*d*wedge)-6*d*a3
      = (2*n-4)*d*d*delta + ((2*n-4)*2*(2*n-7)-6)*d*wedge + 6*d*tri := by
    rw [hbase, hA]
    grind
  have hright :
    (2*n-4)*s-6*d*a3 = 4*(2*n-4)*a4-(2*n-6)*(2*n-7)*d*a3 := by
    have hr : (2*n-4)*(4*a4) = (2*n-4)*(d*(2*n-9)*a3+s) := by rw [hS]
    have heq : (2*n-4)*(2*n-9)*d*a3+6*d*a3 = (2*n-6)*(2*n-7)*d*a3 := by grind
    have hrr : 4*(2*n-4)*a4 = (2*n-4)*(2*n-9)*d*a3+(2*n-4)*s := by
      grind
    rw [hrr, ← heq]
    grind
  rwa [hleft, hright] at hm

end PartialRank
#print axioms PartialRank.spendPoint
#print axioms PartialRank.rowRecombine
#print axioms PartialRank.conflictThreeByThree
#print axioms PartialRank.cycleRatio3
#print axioms PartialRank.cycleRatio2
#print axioms PartialRank.deficitGap
#print axioms PartialRank.wedgeGap
#print axioms PartialRank.increasingFactor
#print axioms PartialRank.aggregateAssembly
