import Std

/-! Strict checker for the algebraic core of the A259544 block-composition proof.
This file proves actual natural-number theorems, not the real asymptotic limit. -/

namespace MeanMerge

theorem radixSplit (b x y X Y : Nat) (hb : 0 < b)
    (hx : x < b) (hy : y < b)
    (h : x + b * X = y + b * Y) :
    x = y ∧ X = Y := by
  have hmod := congrArg (· % b) h
  have he : x = y := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hmod
  subst y
  have hh : b * X = b * Y := by omega
  exact ⟨rfl, Nat.mul_left_cancel hb hh⟩

theorem splitThreeMeans
    (L H p q X X' Y Y' C C' : Nat)
    (hL : 0 < L) (hH : 0 < H)
    (hx : p * X < L) (hx' : q * X' < L)
    (hy : p * Y < H) (hy' : q * Y' < H)
    (h : p * (X + L * (Y + H * C)) =
         q * (X' + L * (Y' + H * C'))) :
    p * X = q * X' ∧ p * Y = q * Y' ∧ p * C = q * C' := by
  have hv :
      p * X + L * (p * Y + H * (p * C)) =
      q * X' + L * (q * Y' + H * (q * C')) := by
    simpa only [Nat.mul_add, Nat.mul_left_comm] using h
  obtain ⟨h1, h2⟩ := radixSplit L _ _ _ _ hL hx hx' hv
  obtain ⟨h3, h4⟩ := radixSplit H _ _ _ _ hH hy hy' h2
  exact ⟨h1, h3, h4⟩

theorem splitCounts (a b a' b' : Nat)
    (hb : (a' + b') * b = (a + b) * b') :
    (a' + b') * a = (a + b) * a' := by
  have h := Nat.mul_comm (a' + b') (a + b)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

theorem localCross (p q u v x y : Nat)
    (hv : 0 < q)
    (h₁ : p * u = q * v) (h₂ : p * x = q * y) :
    x * v = y * u := by
  apply Nat.mul_left_cancel hv
  calc
    q * (x * v) = x * (q * v) := Nat.mul_left_comm _ _ _
    _ = x * (p * u) := by rw [h₁]
    _ = (p * x) * u := by rw [Nat.mul_comm p x, Nat.mul_assoc]
    _ = (q * y) * u := by rw [h₂]
    _ = q * (y * u) := Nat.mul_assoc _ _ _

theorem zeroCountsTogether (p q u v : Nat) (hp : 0 < p) (hq : 0 < q)
    (h : p * u = q * v) : u = 0 ↔ v = 0 := by
  constructor
  · intro hu
    subst u
    simp only [Nat.mul_zero] at h
    exact Nat.mul_left_cancel hq (by simpa using h.symm)
  · intro hv
    subst v
    simp only [Nat.mul_zero] at h
    exact Nat.mul_left_cancel hp (by simpa using h)

/-- Mean separation for nonempty subsets, represented by a cardinality and a sum. -/
def UniqueMeans {α : Type} (count sum : α → Nat) : Prop :=
  ∀ u v, 0 < count u → 0 < count v →
    sum u * count v = sum v * count u → u = v

/-- There is at most one empty subset. -/
def EmptyUnique {α : Type} (count : α → Nat) : Prop :=
  ∀ u v, count u = 0 → count v = 0 → u = v

theorem getSubset {α : Type} {count sum : α → Nat}
    (hu : UniqueMeans count sum) (he : EmptyUnique count)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q) (u v : α)
    (hc : p * count u = q * count v)
    (hs : p * sum u = q * sum v) : u = v := by
  by_cases h0 : count u = 0
  · exact he u v h0 ((zeroCountsTogether p q _ _ hp hq hc).mp h0)
  · apply hu u v
    · omega
    · exact Nat.pos_of_ne_zero (fun hz => h0 ((zeroCountsTogether p q _ _ hp hq hc).mpr hz))
    · exact localCross p q _ _ _ _ hq hc hs

/-- The block merge is globally injective on all nonempty subset means:
zero-count blocks and subsets in just one block are included. -/
theorem mergeUnique {α β : Type}
    {ca sa : α → Nat} {cb sb : β → Nat}
    (ha : UniqueMeans ca sa) (hb : UniqueMeans cb sb)
    (ea : EmptyUnique ca) (eb : EmptyUnique cb)
    (n m A B : Nat)
    (hca : ∀ u, ca u ≤ n) (hcb : ∀ u, cb u ≤ m)
    (hsa : ∀ u, sa u ≤ n * A) (hsb : ∀ u, sb u ≤ m * B) :
    UniqueMeans
      (fun u : α × β => ca u.1 + cb u.2)
      (fun u => sa u.1 + ((n+m) * (n*A) + 1) *
                    (sb u.2 + ((n+m) * (m*B) + 1) * cb u.2)) := by
  intro u v hu hv hh
  let p := ca v.1 + cb v.2
  let q := ca u.1 + cb u.2
  let L := (n+m) * (n*A) + 1
  let H := (n+m) * (m*B) + 1
  have hp : 0 < p := hv
  have hq : 0 < q := hu
  have hpN : p ≤ n + m := Nat.add_le_add (hca v.1) (hcb v.2)
  have hqN : q ≤ n + m := Nat.add_le_add (hca u.1) (hcb u.2)
  have hL : 0 < L := Nat.zero_lt_succ _
  have hH : 0 < H := Nat.zero_lt_succ _
  have hxp : p * sa u.1 < L := Nat.lt_succ_of_le (Nat.mul_le_mul hpN (hsa u.1))
  have hxq : q * sa v.1 < L := Nat.lt_succ_of_le (Nat.mul_le_mul hqN (hsa v.1))
  have hyp : p * sb u.2 < H := Nat.lt_succ_of_le (Nat.mul_le_mul hpN (hsb u.2))
  have hyq : q * sb v.2 < H := Nat.lt_succ_of_le (Nat.mul_le_mul hqN (hsb v.2))
  have hr : p * (sa u.1 + L * (sb u.2 + H * cb u.2)) =
            q * (sa v.1 + L * (sb v.2 + H * cb v.2)) := by
    exact (Nat.mul_comm _ _).trans (hh.trans (Nat.mul_comm _ _))
  obtain ⟨hx, hy, hc⟩ :=
    splitThreeMeans L H p q _ _ _ _ _ _ hL hH hxp hxq hyp hyq hr
  have hca' := splitCounts (ca u.1) (cb u.2) (ca v.1) (cb v.2) hc
  exact Prod.ext (getSubset ha ea p q hp hq _ _ hca' hx)
    (getSubset hb eb p q hp hq _ _ hc hy)

/-- Bound the exact normalized maximum by the product of the old maxima and
two polynomial factors. Here A and B are the old spans, so maxima A+1 and B+1. -/
theorem maximumBound (n m A B : Nat) (hn : 0 < n) (hm : 0 < m) :
    1 + ((n + m) * (n * A) + 1) * (((n + m) * (m * B) + 1) + B)
      ≤ ((n+m)*(n+m)) * ((n+m)*(n+m)) * ((A+1)*(B+1)) := by
  let N := n+m
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hnN : n ≤ N := by dsimp [N]; omega
  have hmN : m+1 ≤ N := by dsimp [N]; omega
  have hNn : 1 ≤ N*n := Nat.mul_pos (by omega) hn
  have hNm : 1 ≤ N*m := Nat.mul_pos (by omega) hm
  let L := N*(n*A)+1
  let E := N*(m*B)+1+B
  have hL : L ≤ (N*n)*(A+1) := by
    dsimp [L]
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    omega
  have hE : E+1 ≤ (N*m+1)*(B+1) := by
    change N*(m*B)+1+B+1 ≤ (N*m+1)*(B+1)
    rw [← Nat.mul_assoc N m B, Nat.mul_add (N*m+1) B 1, Nat.mul_one,
      Nat.add_mul (N*m) 1 B, Nat.one_mul]
    omega
  have hLpos : 0 < L := Nat.zero_lt_succ _
  have h1 : 1 + L * E ≤ L * (E+1) := by
    rw [Nat.mul_add L E 1, Nat.mul_one]
    omega
  have hNn2 : N*n ≤ N*N := Nat.mul_le_mul_left _ hnN
  have hNm2 : N*m+1 ≤ N*N := by
    have hh := Nat.mul_le_mul_left N hmN
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have h2 := Nat.mul_le_mul (Nat.le_trans hL (Nat.mul_le_mul_right (A+1) hNn2))
    (Nat.le_trans hE (Nat.mul_le_mul_right (B+1) hNm2))
  change 1 + L*E ≤ _
  apply Nat.le_trans h1
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h2


theorem upperMulProduct (a b : Nat) :
    a * b ≤ ((a+b)*(a+b)) / 4 := by
  suffices h : 4*(a*b) ≤ (a+b)*(a+b) by omega
  have shift (m d : Nat) :
      4 * (m * (m+d)) ≤ (m+(m+d)) * (m+(m+d)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    have h₁ : m*d = d*m := Nat.mul_comm _ _
    omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
    exact shift a d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa only [Nat.mul_comm (b+d) b, Nat.add_comm (b+d) b] using shift b d

/-- If the old blocks have r and s old items and overlap, the difference
of their cross-multiplied sums yields a sharp floor(N²/4) coefficient. -/
theorem appendCoefficient (N k d b : Nat)
    (hd : 0 < d) (hb₂ : k+b ≤ N) :
    k*b ≤ d*(N*N/4) := by
  let p := N-k
  have hkN : k ≤ N := by omega
  have hkp : k+p=N := by dsimp [p]; omega
  have hbP : b ≤ p := by dsimp [p]; omega
  have hd' : 1 ≤ d := hd
  have hbdp : b ≤ d*p :=
    Nat.le_trans hbP (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right p hd')
  have hbprod := Nat.mul_le_mul_left k hbdp
  have hmul := upperMulProduct k p
  rw [hkp] at hmul
  exact Nat.le_trans (by simpa only [Nat.mul_left_comm] using hbprod) (Nat.mul_le_mul_left d hmul)


theorem appendCollisionExcluded
    (N k d b M x low high common : Nat)
    (hd : 0 < d) (hb : k+b ≤ N) (hh : high ≤ b*M)
    (hx : (N*N/4)*M < x)
    (he : d*x+(k+d)*low+d*common = k*high) : False := by
  have hx₁ : d*x ≤ k*high := by omega
  have hx₂ : k*high ≤ k*(b*M) := Nat.mul_le_mul_left k hh
  have hx₃ : k*(b*M) ≤ d*((N*N/4)*M) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right M (appendCoefficient N k d b hd hb)
  have hx₄ : d*((N*N/4)*M) < d*x := Nat.mul_lt_mul_of_pos_left hx hd
  exact Nat.not_lt_of_ge (Nat.le_trans hx₁ (Nat.le_trans hx₂ hx₃)) hx₄

theorem coverOldNewBound (N : Nat) (h : 0 < N) : N-1 ≤ N*N/4 := by
  have h₁ : 1+(N-1)=N := by omega
  simpa only [Nat.one_mul, h₁] using upperMulProduct 1 (N-1)

theorem sumBound (xs : List Nat) (A : Nat) (hx : ∀ x ∈ xs, x ≤ A) :
    xs.sum ≤ xs.length * A := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx' : x ≤ A := hx x (by simp)
    have hr := ih (fun y hy => hx y (by simp [hy]))
    omega

theorem sumMapShift (xs : List Nat) (L H : Nat) :
    (xs.map (fun x => L*(x+H))).sum = L*(xs.sum+H*xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, ih]
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem translatePreserves {α : Type} {ca sa : α → Nat} (h : UniqueMeans ca sa)
    (C : Nat) : UniqueMeans ca (fun u => sa u + C*ca u) := by
  intro u v hu hv he
  apply h u v hu hv
  simp only [Nat.add_mul, Nat.mul_right_comm C (ca u) (ca v)] at he
  omega

#print axioms appendCollisionExcluded
#print axioms coverOldNewBound
#print axioms sumBound
#print axioms sumMapShift
#print axioms translatePreserves
#print axioms appendCoefficient
#print axioms upperMulProduct
#print axioms radixSplit
#print axioms splitThreeMeans
#print axioms splitCounts
#print axioms localCross
#print axioms zeroCountsTogether
#print axioms getSubset
#print axioms mergeUnique
#print axioms maximumBound

end MeanMerge
