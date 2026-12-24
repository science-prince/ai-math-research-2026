import Lean

namespace HighX6

theorem outside_degree_cap (d : Nat)
    (h : 8 ≤ d → 8 + d ≤ 16) : d ≤ 8 := by
  by_cases hd : 8 ≤ d
  · have hh := h hd
    omega
  · omega

theorem high_degree_eq (d low : Nat)
    (hd : 9 ≤ d) (hb : d ≤ low) (hl : low ≤ 9) :
    d = 9 ∧ low = 9 := by omega

theorem high_parity (h totalPairs : Nat)
    (hh : 0 < h) (hb : h ≤ 6)
    (hs : 9*h + 7*9 + 8*(13-h) = 2*totalPairs) :
    h = 1 ∨ h = 3 ∨ h = 5 := by omega

theorem m_edge_counts (h e : Nat)
    (hh : h = 1 ∨ h = 3 ∨ h = 5)
    (hs : 2*e + 9*(7-h) = 8*(13-h)) :
    (h = 1 ∧ e = 21) ∨ (h = 3 ∧ e = 22) ∨
    (h = 5 ∧ e = 23) := by
  rcases hh with h1 | h3 | h5 <;> subst h <;> omega

theorem mantel_five_contra (e : Nat) (h1 : e = 23) (h2 : 4*e ≤ 8*8) :
    False := by omega

theorem cycle10_edge_bound (ell b e x y : Nat)
    (h1 : 5 ≤ ell) (h2 : ell % 2 = 1) (hb : ell + b = 10)
    (he : e ≤ ell+x+y) (hx : x ≤ (ell/2)*b) (hy : 4*y ≤ b*b) :
    e ≤ 21 := by
  have ht : ell = 5 ∨ ell = 7 ∨ ell = 9 := by omega
  rcases ht with h | h | h
  · subst ell
    have h : b = 5 := by omega
    subst b
    omega
  · subst ell
    have h : b = 3 := by omega
    subst b
    omega
  · subst ell
    have h : b = 1 := by omega
    subst b
    omega

theorem dense_bip_shores (a b : Nat) (hs : a+b = 10) (he : 22 ≤ a*b) :
    (a=4 ∧ b=6) ∨ (a=5 ∧ b=5) ∨ (a=6 ∧ b=4) := by
  have h : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨
      a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> omega

theorem split_four (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hs : a+b=4) :
    3 ≤ a*b ∧ (a*b ≤ 3 → a=1 ∨ b=1) := by
  have h : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases h with h|h|h <;> subst a <;> omega

theorem pure_cut_four (k : Nat) (hk : k≤9) :
    4*k≤16 ∨ 4*(9-k)≤16 := by omega

theorem mixed_cut_replace (a b : Nat) (hs : a+b=36) :
    b≤16 ∨ (a≤19 ∧ a+2-6 ≤ 15) := by omega

theorem r5_counts (p q : Nat) (hs : p+q+5=9) (hp : p≤2) (hq : q≤2) :
    p=2 ∧ q=2 := by omega

theorem r4_counts (p q : Nat) (hs : p+q+4=9) (hp : p≤3) (hq : q≤3) :
    (p=2 ∧ q=3) ∨ (p=3 ∧ q=2) := by omega

theorem r4_good_row (k rx yCount dm : Nat) (hx : 2+k+1+rx=8)
    (hy : yCount+rx≤4) (hk : k≤3) (hd : dm+(3-k)+yCount=8) :
    6≤dm := by omega

theorem r5_cut (loss : Int)
    (h : loss = 21-(2*6-8)-(2*6-8)+2) : loss = 15 := by omega

theorem r4_cut (dm : Int)
    (hd : 6≤dm) : 21-(2*5-8)-(2*dm-8) ≤ 15 := by omega

#print axioms outside_degree_cap
#print axioms high_degree_eq
#print axioms high_parity
#print axioms m_edge_counts
#print axioms mantel_five_contra
#print axioms cycle10_edge_bound
#print axioms dense_bip_shores
#print axioms split_four
#print axioms pure_cut_four
#print axioms mixed_cut_replace
#print axioms r5_counts
#print axioms r4_counts
#print axioms r4_good_row
#print axioms r5_cut
#print axioms r4_cut


theorem h3_pure_46_impossible (a : Nat) (h : 4*a = 8*4-22) : False := by omega
theorem h3_star_55_impossible (low : Nat) (h : low+2=8) (hl : low=9) :
    False := by omega

theorem h3_count_mixed_rows (m a : Nat) (h : m+4*a=18)
    (hm : m≤4) : m=2 ∧ a=4 := by omega

theorem r3_counts (p q : Nat) (hs : p+q+3=9) (hp : p≤4) (hq : q≤4) :
    (p=2 ∧ q=4) ∨ (p=3 ∧ q=3) ∨ (p=4 ∧ q=2) := by omega

theorem r3_good_row (k rx yCount dm : Nat) (hx : 2+k+1+rx=8)
    (hy : yCount+rx≤3) (hk : k≤4) (hd : 8≤dm+(4-k)+yCount) :
    6≤dm := by omega

theorem r3_special_row (k rx a dm : Nat)
    (hx : 2+k+2+rx=8) (ht : a+rx≤3) (hd : dm+a=4+k)
    (d : dm≤5) : a+1=k := by omega

theorem r3_absent_feature (k rx : Nat)
    (hx : 2+k+rx=8) (h : rx≤3) : 3≤k := by omega

theorem r3_cut (dm : Int)
    (h : 6≤dm) : 21-(2*6-8)-(2*dm-8)+2 ≤ 15 := by omega

def residualRows : List (List Nat) :=
    [[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],
     [6,7,8,9],[5,7,8,9],[5,6,8,9],[0,5,6,7],[0,5,6,7]]

def residualEdges : List (Nat × Nat) :=
    (List.range 5).flatMap (fun i =>
      (List.range 5).filterMap (fun k =>
        if i = 0 && k < 3 then none else some (i,k+5)))

def residualLoss (mask : Nat) : Nat :=
    ((residualEdges.filter fun e => mask.testBit e.1 == mask.testBit e.2).length) +
    ((residualRows.map fun row =>
      let q := (row.filter mask.testBit).length
      min q (7-q)).foldl (·+·) 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem h3_min_loss (m : Fin 1024) : 14 ≤ residualLoss m := by
  exact (of_decide_eq_true (by decide +kernel : decide (∀ k : Fin 1024, 14 ≤ residualLoss k) = true)) m

theorem h3_min_witness : residualLoss 30 = 14 := by decide +kernel

#print axioms h3_pure_46_impossible
#print axioms h3_star_55_impossible
#print axioms h3_count_mixed_rows
#print axioms r3_counts
#print axioms r3_good_row
#print axioms r3_special_row
#print axioms r3_absent_feature
#print axioms r3_cut
#print axioms h3_min_loss
#print axioms h3_min_witness

end HighX6
