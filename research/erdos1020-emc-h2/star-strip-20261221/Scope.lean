import RankInduction

namespace E1020

def ceil1000 (m : Nat) : Nat := (m+999)/1000

theorem ceil1000_iff (m t : Nat) : ceil1000 m ≤ t ↔ m ≤ 1000*t := by
  unfold ceil1000
  omega

theorem ceil1000_upper (m : Nat) : 1000*ceil1000 m ≤ m+999 := by
  rw [Nat.mul_comm 1000]
  exact Nat.div_mul_le_self _ _

def firstCovered (r s : Nat) : Nat := s + ceil1000 (slope s*s*(r-1))

def lastBefore5B (r s : Nat) : Nat := s + (3*s*(r-1)-1)/2

theorem firstCovered_iff (n r s : Nat) : firstCovered r s ≤ n ↔ threshold n r s := by
  let m := slope s*s*(r-1)
  change s + ceil1000 m ≤ n ↔ 1000*s + m ≤ 1000*n
  constructor
  · intro h
    have hm := (ceil1000_iff m (n-s)).1 (by omega)
    omega
  · intro h
    have hns : s ≤ n := by omega
    have hm := (ceil1000_iff m (n-s)).2 (by omega)
    omega

theorem slope_upper {s : Nat} (hs : 40 ≤ s) : slope s ≤ 1482 := by
  unfold slope
  have ht := (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).2
    (show 1559+s < 40*s by omega)
  omega

theorem strict_upper_iff {n r s : Nat} (hs : 0 < s) (hr : 2 ≤ r) :
    n ≤ lastBefore5B r s ↔ 2*n < 2*s+3*(r-1)*s := by
  let x := s*(r-1)
  have hx : 0 < x := Nat.mul_pos hs (by omega)
  have h1 : 3*s*(r-1) = 3*x := by unfold x; ac_rfl
  have h2 : 3*(r-1)*s = 3*x := by unfold x; ac_rfl
  unfold lastBefore5B
  rw [h1,h2]
  omega

/-- For every H2 rank and matching size, the first two newly covered vertex counts really lie in H2. -/
theorem window_nonempty {r s : Nat} (hr : 5 ≤ r) (hs : 40 ≤ s) :
    r*(s+1) < firstCovered r s ∧ firstCovered r s+1 ≤ lastBefore5B r s := by
  let l := r-1
  let x := s*l
  let m := slope s*x
  have hx160 : 160 ≤ x := Nat.mul_le_mul hs (show 4 ≤ l by unfold l; omega)
  have hxl : 40*l ≤ x := Nat.mul_le_mul_right l hs
  have hlower : 1443*x ≤ m := Nat.mul_le_mul_right x (slope_lower s)
  have hupper : m ≤ 1482*x := Nat.mul_le_mul_right x (slope_upper hs)
  have hlen : m ≤ 1000*ceil1000 m := (ceil1000_iff _ _).1 (Nat.le_refl _)
  have hbound := ceil1000_upper m
  have hfirst : firstCovered r s = s + ceil1000 m := by
    unfold firstCovered m x l
    congr 2
    ac_rfl
  have hr0 : r = l+1 := by unfold l; omega
  have hregular : r*(s+1) = x + l + s + 1 := calc
    r*(s+1) = (l+1)*(s+1) := congrArg (·*(s+1)) hr0
    _ = x+l+s+1 := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, x]
      ac_rfl
  constructor
  · rw [hfirst, hregular]
    omega
  · apply (strict_upper_iff (show 0 < s by omega) (show 2 ≤ r by omega)).2
    rw [hfirst, show 3*(r-1)*s = 3*x by unfold x l; ac_rfl]
    omega

/-- Literal H2 interval membership plus the certified upper-band numerical condition. -/
theorem covered_window {r s n : Nat} (hr : 5 ≤ r) (hs : 40 ≤ s)
    (hlo : firstCovered r s ≤ n) (hhi : n ≤ lastBefore5B r s) :
    r*(s+1) < n ∧ 2*n < 2*s+3*(r-1)*s ∧ threshold n r s := by
  exact ⟨Nat.lt_of_lt_of_le (window_nonempty hr hs).1 hlo,
    (strict_upper_iff (by omega) (by omega)).1 hhi, (firstCovered_iff ..).1 hlo⟩

theorem chosen_examples :
    firstCovered 5 40 = 278 ∧ lastBefore5B 5 40 = 279 ∧
    firstCovered 5 299 = 2033 ∧ lastBefore5B 5 299 = 2092 ∧
    firstCovered 10 299 = 4199 ∧ lastBefore5B 10 299 = 4335 := by decide

/-- At r=5, k=41, n=224 near the cover/clique crossing, the existing bucket gate fails. -/
theorem bucket_obstruction_5_41 :
    ¬ 4*(40+1)*falling (224-41) 40 ≤ cap 4 40*falling (224-41-4) 40 := by decide

#print axioms covered_window
#print axioms bucket_obstruction_5_41

end E1020
