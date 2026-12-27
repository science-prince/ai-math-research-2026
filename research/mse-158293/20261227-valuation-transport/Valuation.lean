import Lean

namespace W18Valuation

def f (x : Nat) : Nat :=
  if x % 4 = 0 then 6*(x/4)+1
  else if x % 4 = 1 then 6*(x/4)+2
  else if x % 4 = 2 then 6*(x/4)+3
  else 6*(x/4)+5

def step (y : Nat) : Nat := (3*y + (if y % 4 = 1 then 1 else 0))/2

theorem step_succ (x : Nat) : step (x+1) = f x+1 := by
  unfold step f
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem step_double (x : Nat) : step (2*x) = 3*x := by
  unfold step
  have h : (2*x)%4 ≠ 1 := by omega
  rw [if_neg h]
  omega

theorem step_three_dvd (x : Nat) : 3 ∣ step x ↔ 2 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  unfold step
  split <;> omega

theorem step_eq_three_iff (x z : Nat) : step x = 3*z ↔ x = 2*z := by
  constructor
  · intro h
    have h3 : 3 ∣ step x := ⟨z,h⟩
    obtain ⟨m,hm⟩ := (step_three_dvd x).mp h3
    rw [hm, step_double] at h
    omega
  · rintro rfl
    exact step_double z

theorem no_consecutive_odd (x : Nat) (h : x%2 = 1) : step x %2 = 0 := by
  unfold step
  split <;> omega

def iter : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => step (iter n x)

theorem iter_add (a b x : Nat) : iter (a+b) x = iter b (iter a x) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    change step (iter (a+n) x) = step (iter n (iter a x))
    rw [ih]

theorem iter_eq_three_iff (n x z : Nat) : iter n x = 3^n*z ↔ x = 2^n*z := by
  induction n generalizing z with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, Nat.pow_succ, Nat.pow_succ]
    rw [show 3^n*3*z = 3*(3^n*z) from by ac_rfl, step_eq_three_iff]
    rw [show 2*(3^n*z) = 3^n*(2*z) from by ac_rfl, ih, Nat.mul_assoc]

theorem joint_dvd_iff (a b x : Nat) :
    2^a * 3^b ∣ iter b x ↔ 2^(a+b) ∣ x := by
  constructor
  · rintro ⟨m,hm⟩
    have e : iter b x = 3^b*(2^a*m) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
    refine ⟨m,?_⟩
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (iter_eq_three_iff b x (2^a*m)).mp e
  · rintro ⟨m,hm⟩
    have e : x = 2^b*(2^a*m) := by
      simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm
    refine ⟨m,?_⟩
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (iter_eq_three_iff b x (2^a*m)).mpr e

theorem diagonal_value (L i c : Nat) (h : i ≤ L) :
    iter i (2^L*c) = 2^(L-i)*3^i*c := by
  have hp : 2^L*c = 2^i*(2^(L-i)*c) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show i+(L-i) = L by omega]
  calc
    iter i (2^L*c) = 3^i*(2^(L-i)*c) := (iter_eq_three_iff _ _ _).mpr hp
    _ = 2^(L-i)*3^i*c := by ac_rfl

def u : Nat → Nat
  | 0 => 2
  | n+1 => f (u n)

def y (n : Nat) : Nat := iter n 3

theorem y_shift (a b : Nat) : y (a+b) = iter b (y a) := iter_add a b 3

theorem y_eq (n : Nat) : y n = u n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (y n) = f (u n)+1
    rw [ih,step_succ]

theorem orbit_joint (a b n : Nat) :
    2^a * 3^b ∣ y (n+b) ↔ 2^(a+b) ∣ y n := by
  rw [y_shift,joint_dvd_iff]

def count (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count P n + (if P n then 1 else 0)

theorem count_shift (P : Nat → Bool) (N b : Nat) :
    count (fun k => P (k+b)) N + count P b = count P (N+b) := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    have ha : N+1+b = N+b+1 := by omega
    rw [ha, count, count, ← ih]
    omega

theorem count_mono (P : Nat → Bool) {n m : Nat} (h : n ≤ m) :
    count P n ≤ count P m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change count P n ≤ count P (n+d) + (if P (n+d) then 1 else 0)
    omega

theorem count_le_index (P : Nat → Bool) (b : Nat) : count P b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count]
    split <;> omega

theorem count_move_bounds (P : Nat → Bool) (N b : Nat) :
    count (fun k => P (k+b)) N ≤ count P N+b ∧
    count P N ≤ count (fun k => P (k+b)) N+b := by
  have h := count_shift P N b
  have hn := count_mono P (show N ≤ N+b by omega)
  have hb := count_le_index P b
  have ht := count_shift P b N
  rw [Nat.add_comm b N] at ht
  have ht' := count_le_index (fun k => P (k+N)) b
  omega

def hits (a b N : Nat) : Nat := count (fun k => (y k) % (2^a*3^b) == 0) N

theorem prefix_valuation_transport (a b N : Nat) :
    hits a b (N+b) = hits (a+b) 0 N + hits a b b := by
  unfold hits
  rw [← count_shift]
  congr 2
  funext k
  simp only [Nat.pow_zero,Nat.mul_one]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  exact orbit_joint a b k

theorem prefix_valuation_balance (a b N : Nat) :
    hits a b N ≤ hits (a+b) 0 N + b ∧
    hits (a+b) 0 N ≤ hits a b N + b := by
  let P (k : Nat) := (y k) % (2^a*3^b) == 0
  have hs := prefix_valuation_transport a b N
  have hc := count_shift P N b
  change count (fun k => P (k+b)) N + hits a b b = hits a b (N+b) at hc
  have eqc : count (fun k => P (k+b)) N = hits (a+b) 0 N := by omega
  rw [← eqc]
  exact ⟨(count_move_bounds P N b).2, (count_move_bounds P N b).1⟩


theorem pow_dvd_cofactor (p c k a : Nat) (hp : 0 < p) (hc : ¬ p ∣ c) :
    p^k ∣ p^a*c ↔ k ≤ a := by
  constructor
  · intro h
    by_cases ha : k ≤ a
    · exact ha
    · exfalso
      have hd : p^(a+1) ∣ p^k := Nat.pow_dvd_pow p (by omega)
      have hh := Nat.dvd_trans hd h
      rw [Nat.pow_succ] at hh
      exact hc ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp)).mp hh)
  · intro h
    exact Nat.dvd_trans (Nat.pow_dvd_pow p h) (Nat.dvd_mul_right _ _)

theorem pow_two_mod_three (n : Nat) : 2^n %3 = 1 ∨ 2^n %3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h|h <;> simp [h]

theorem diagonal_exponents (L i c a b : Nat) (hi : i ≤ L) (hc2 : c%2 = 1)
    (hc3 : c%3 ≠ 0) :
    (2^a ∣ iter i (2^L*c) ↔ a ≤ L-i) ∧
    (3^b ∣ iter i (2^L*c) ↔ b ≤ i) := by
  have h2 : ¬ 2 ∣ 3^i*c := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, show 3^i%2=1 by
      rw [Nat.pow_mod]
      simp, hc2]
    decide
  have h3 : ¬ 3 ∣ 2^(L-i)*c := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
    have h : c%3 = 1 ∨ c%3=2 := by omega
    rcases (pow_two_mod_three (L-i)) with ha|ha <;>
      rcases h with hb|hb <;> simp [ha,hb]
  rw [diagonal_value _ _ _ hi]
  constructor
  · rw [Nat.mul_assoc]
    exact pow_dvd_cofactor 2 (3^i*c) a (L-i) (by decide) h2
  · rw [Nat.mul_comm (2^(L-i)) (3^i), Nat.mul_assoc]
    exact pow_dvd_cofactor 3 (2^(L-i)*c) b i (by decide) h3

def valEven (n : Nat) : Bool := (y n) % 2 == 0
def adjacent (n : Nat) : Bool := valEven n && valEven (n+1)
def ib (b : Bool) : Nat := if b then 1 else 0

theorem parity_pair_charge (n : Nat) :
    ib (valEven n) + ib (valEven (n+1)) = 1 + ib (adjacent n) := by
  unfold adjacent
  by_cases h : valEven n = true
  · by_cases h' : valEven (n+1) = true
    · simp [ib, h, h']
    · have he : valEven (n+1) = false := Bool.eq_false_iff.mpr h'
      simp [ib, h, he]
  · have he : valEven n = false := Bool.eq_false_iff.mpr h
    have hn : y n %2 = 1 := by
      unfold valEven at h
      simp only [beq_iff_eq] at h
      omega
    have hn' : valEven (n+1) = true := by
      unfold valEven
      change ((step (y n)) % 2 == 0) = true
      exact beq_iff_eq.mpr (no_consecutive_odd _ hn)
    simp [ib,he,hn']

theorem even_pair_count (N : Nat) :
    2*count valEven N + ib (valEven N) = N + count adjacent N := by
  induction N with
  | zero => decide
  | succ n ih =>
    have h := parity_pair_charge n
    rw [count, count]
    change 2*(count valEven n + ib (valEven n)) + ib (valEven (n+1)) =
      n+1 + (count adjacent n + ib (adjacent n))
    omega

theorem adjacent_iff_six (n : Nat) : adjacent n = true ↔ 6 ∣ y (n+1) := by
  simp only [adjacent,Bool.and_eq_true,valEven,beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  have h3 : (3 ∣ y (n+1)) ↔ (2 ∣ y n) := step_three_dvd _
  rw [← h3]
  simp only [Nat.dvd_iff_mod_eq_zero]
  omega

theorem even_pair_count_ternary (N : Nat) :
    2*count valEven N + ib (valEven N) =
    N + count (fun k => y (k+1) %6 == 0) N := by
  have e : adjacent = (fun k => y (k+1)%6 == 0) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
    exact adjacent_iff_six k
  rw [← e]
  exact even_pair_count N


theorem step_joint_transport (a b x : Nat) :
    2^a * 3^(b+1) ∣ step x ↔ 2^(a+1)*3^b ∣ x := by
  have e3 : 2^a * 3^(b+1) = 3*(2^a*3^b) := by rw [Nat.pow_succ]; ac_rfl
  have e2 : 2^(a+1)*3^b = 2*(2^a*3^b) := by rw [Nat.pow_succ]; ac_rfl
  rw [e3,e2]
  by_cases h : 2 ∣ x
  · obtain ⟨z,rfl⟩ := h
    rw [step_double, Nat.mul_dvd_mul_iff_left (by decide : 0<3),
      Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
  · constructor
    · intro he
      have ht : 3 ∣ step x := Nat.dvd_trans (Nat.dvd_mul_right _ _) he
      exact False.elim (h ((step_three_dvd x).mp ht))
    · intro he
      exact False.elim (h (Nat.dvd_trans (Nat.dvd_mul_right _ _) he))

def J (a b n : Nat) : Prop := 2^a*3^b ∣ y n
instance jd (a b n : Nat) : Decidable (J a b n) := by unfold J; infer_instance

def exactCell (a b n : Nat) : Prop := J a b n ∧ ¬ J (a+1) b n ∧ ¬ J a (b+1) n
instance ecd (a b n : Nat) : Decidable (exactCell a b n) := by unfold exactCell; infer_instance

theorem j_next (a b n : Nat) : J a (b+1) (n+1) ↔ J (a+1) b n := step_joint_transport _ _ _

theorem cell_next (a b n : Nat) : exactCell a (b+1) (n+1) ↔ exactCell (a+1) b n := by
  unfold exactCell
  rw [j_next a b n, j_next (a+1) b n, j_next a (b+1) n]

theorem cell_transport (a b n : Nat) : exactCell a b (n+b) ↔ exactCell (a+b) 0 n := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have he : n+(b+1) = n+b+1 := by omega
    rw [he, cell_next, ih]
    rw [show a+1+b = a+(b+1) by omega]

def exactHits (a b N : Nat) : Nat := count (fun k => decide (exactCell a b k)) N

theorem prefix_exact_cell (a b N : Nat) :
    exactHits a b (N+b) = exactHits (a+b) 0 N + exactHits a b b := by
  have h := count_shift (fun k => decide (exactCell a b k)) N b
  have e : (fun k => decide (exactCell a b (k+b))) = fun k => decide (exactCell (a+b) 0 k) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact cell_transport a b k
  rw [e] at h
  exact h.symm

theorem prefix_exact_cell_bounds (a b N : Nat) :
    exactHits a b N ≤ exactHits (a+b) 0 N+b ∧ exactHits (a+b) 0 N ≤ exactHits a b N+b := by
  let P (k : Nat) := decide (exactCell a b k)
  have hs := prefix_exact_cell a b N
  have hc := count_shift P N b
  change count (fun k => P (k+b)) N + exactHits a b b = exactHits a b (N+b) at hc
  have eqc : count (fun k => P (k+b)) N = exactHits (a+b) 0 N := by omega
  rw [← eqc]
  exact ⟨(count_move_bounds P N b).2, (count_move_bounds P N b).1⟩

theorem prefix_exact_diagonal (a b c d N : Nat) (h : a+b=c+d) :
    exactHits a b N ≤ exactHits c d N+b+d ∧ exactHits c d N ≤ exactHits a b N+b+d := by
  have x := prefix_exact_cell_bounds a b N
  have z := prefix_exact_cell_bounds c d N
  rw [h] at x
  omega

theorem diagonal_cofactor (a b n c : Nat) :
    y (n+b) = 2^a*3^b*c ↔ y n=2^(a+b)*c := by
  rw [y_shift, show 2^a*3^b*c = 3^b*(2^a*c) by ac_rfl, iter_eq_three_iff]
  rw [Nat.pow_add]
  rw [show 2^b*(2^a*c) = 2^a*2^b*c from by ac_rfl]

theorem diagonal_marked_cofactor (P : Nat → Prop) (a b n : Nat) :
    (∃ c, y (n+b) = 2^a*3^b*c ∧ P c) ↔
    (∃ c, y n=2^(a+b)*c ∧ P c) := by
  constructor
  · rintro ⟨c,h,hp⟩
    exact ⟨c,(diagonal_cofactor _ _ _ _).mp h,hp⟩
  · rintro ⟨c,h,hp⟩
    exact ⟨c,(diagonal_cofactor _ _ _ _).mpr h,hp⟩

#print axioms step_succ
#print axioms step_double
#print axioms step_three_dvd
#print axioms step_eq_three_iff
#print axioms no_consecutive_odd
#print axioms iter_add
#print axioms iter_eq_three_iff
#print axioms joint_dvd_iff
#print axioms diagonal_value
#print axioms y_eq
#print axioms orbit_joint
#print axioms count_shift
#print axioms count_mono
#print axioms count_move_bounds
#print axioms prefix_valuation_transport
#print axioms prefix_valuation_balance

#print axioms pow_dvd_cofactor
#print axioms pow_two_mod_three
#print axioms diagonal_exponents
#print axioms parity_pair_charge
#print axioms even_pair_count
#print axioms adjacent_iff_six
#print axioms even_pair_count_ternary

#print axioms step_joint_transport
#print axioms cell_next
#print axioms cell_transport
#print axioms prefix_exact_cell
#print axioms prefix_exact_cell_bounds
#print axioms prefix_exact_diagonal

#print axioms diagonal_cofactor
#print axioms diagonal_marked_cofactor

end W18Valuation
