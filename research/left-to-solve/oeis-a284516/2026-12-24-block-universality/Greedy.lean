import Init
set_option autoImplicit false

namespace RepeatGreedy

def dec : List Nat → Nat
  | [] => 0
  | d :: w => d * 10^w.length + dec w

theorem dec_lt (w : List Nat) (h : ∀ d ∈ w, d<10) : dec w < 10^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    have hd : d < 10 := h d (by simp)
    have hw := ih (by
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx))
    have he : d+1 ≤ 10 := by omega
    calc
      dec (d::w) = d * 10^w.length + dec w := rfl
      _ < d * 10^w.length + 10^w.length := by omega
      _ = (d+1)*10^w.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10*10^w.length := Nat.mul_le_mul_right _ he
      _ = 10^(d::w).length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem dec_bound (w : List Nat) {L : Nat} (hL : w.length ≤ L)
    (h : ∀ d ∈ w, d<10) : dec w < 10^L :=
  Nat.lt_of_lt_of_le (dec_lt w h) (Nat.pow_le_pow_right (by decide) hL)

theorem dec_pos {d : Nat} {w : List Nat} (hp : 0 < d) : 0 < dec (d::w) := by
  have m : 0 < d * 10^w.length := Nat.mul_pos hp (Nat.pow_pos (by decide))
  simp only [dec]
  omega

theorem dec_append (u w : List Nat) :
    dec (u++w) = dec u * 10^w.length + dec w := by
  induction u with
  | nil => simp [dec]
  | cons d u ih =>
    simp only [List.cons_append, dec, List.length_append, ih]
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul]
    omega

theorem quotient_block {p x base : Nat} (hb : 0 < base) (hx : x < base) :
    (p*base+x)/base = p := by
  rw [Nat.mul_comm p base, Nat.mul_add_div hb, Nat.div_eq_of_lt hx, Nat.add_zero]

/-- Equals of fixed-width decimal words reconstruct the same first symbol. -/
theorem fixed_width {u v : List Nat} (hl : u.length = v.length)
    (hu : ∀ d ∈ u, d<10) (hv : ∀ d ∈ v, d<10) (he : dec u=dec v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons d u ih =>
    cases v with
    | nil => simp at hl
    | cons e v =>
      have len : u.length = v.length := by simpa using hl
      have bu : dec u < 10^u.length := dec_lt u (by
        intro x hx; exact hu x (List.mem_cons_of_mem _ hx))
      have bv : dec v < 10^v.length := dec_lt v (by
        intro x hx; exact hv x (List.mem_cons_of_mem _ hx))
      have q1 := quotient_block (p:=d) (Nat.pow_pos (by decide : 0<(10:Nat))) bu
      have q2 := quotient_block (p:=e) (Nat.pow_pos (by decide : 0<(10:Nat))) bv
      have H : d = e := by
        change dec (d::u) / 10^u.length = d at q1
        change dec (e::v) / 10^v.length = e at q2
        rw [he, len, q2] at q1; exact q1.symm
      subst e
      have hs : dec u = dec v := by simp only [dec,len] at he; omega
      simpa only [List.cons.injEq, true_and] using ih len
        (fun x hx => hu x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hs

/-- Positive distinct integers strictly below B occupy only B-1 slots. -/
theorem pigeon (u : List Nat) (B : Nat)
    (hn : u.Nodup) (h : ∀ a ∈ u, 0 < a ∧ a < B) :
    u.length ≤ B-1 := by
  have a : u.length ≤ (List.range' 1 (B-1)).length := by
    apply hn.length_le_of_subset
    intro x hx
    have b := h x hx
    exact List.mem_range'.2 ⟨x-1, by omega, by simp; omega⟩
  simpa using a

/-- N distinct candidates tagged as hits cannot all lie among fewer hits. -/
theorem unused {test : Nat → Bool} {seen cand : List Nat}
    (hn : cand.Nodup) (hc : ∀ x ∈ cand, test x)
    (h : (seen.filter test).length < cand.length) :
    ∃ x, x ∈ cand ∧ x ∉ seen := by
  classical
  apply Classical.byContradiction
  intro no
  have hh := hn.length_le_of_subset (l₂:=seen.filter test) (by
    intro a ha
    by_cases hs : a ∈ seen
    · exact List.mem_filter.2 ⟨hs, hc a ha⟩
    · exact False.elim (no ⟨a,ha,hs⟩))
  omega

/-- General finite-prefix argument; source-specific candidate construction is separate. -/
theorem greedy_hits {test : Nat → Bool} {seen : List Nat} {B k : Nat}
    (hb : 0<B) (hn : seen.Nodup) (len : B ≤ seen.length)
    (hp : ∀ a ∈ seen, 0 < a)
    (hstep : ∀ i (hi : i < seen.length),
      ((seen.take i).filter test).length < k → seen[i] < B) :
    k ≤ (seen.filter test).length := by
  apply Classical.byContradiction
  intro hh
  have h : (seen.filter test).length < k := by omega
  have limited : ∀ a ∈ seen, 0<a ∧ a<B := by
    intro a ha
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem ha
    have le := ((List.take_sublist i seen).filter test).length_le
    refine ⟨hp a ha, ?_⟩
    rw [← eq]
    exact hstep i hi (by omega)
  have := pigeon seen B hn limited
  omega
end RepeatGreedy
#print axioms RepeatGreedy.dec_lt
#print axioms RepeatGreedy.dec_bound
#print axioms RepeatGreedy.dec_pos
#print axioms RepeatGreedy.dec_append
#print axioms RepeatGreedy.quotient_block
#print axioms RepeatGreedy.fixed_width
#print axioms RepeatGreedy.pigeon
#print axioms RepeatGreedy.unused
#print axioms RepeatGreedy.greedy_hits
