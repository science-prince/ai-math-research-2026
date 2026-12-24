import Lean

namespace HofstadterPole

def A1 (f : Rat → Rat) (x : Rat) : Rat := x - f (x - 1)
def A2 (f : Rat → Rat) (x : Rat) : Rat := x - f (x - 2)
def holdsAt (f : Rat → Rat) (x : Rat) : Prop :=
  f x = f (A1 f x) + f (A2 f x)

theorem shift_inner (f : Rat → Rat) (x : Rat) :
    A2 f (x + 1) = A1 f x + 1 := by
  unfold A1 A2
  have h : x + 1 - 2 = x - 1 := by grind
  rw [h]
  grind

theorem shifted_first (f : Rat → Rat) (x : Rat) :
    A1 f (x + 1) = x + 1 - f x := by
  unfold A1
  rw [Rat.add_sub_cancel]

/-- Only values at the two chosen inputs and their successors are needed.
    This is the algebraic obstruction after the analytic inverse step. -/
theorem local_collision {f : Rat → Rat} {x y : Rat} {H : Rat → Rat}
    (hH : Function.Injective H) (hx : holdsAt f x) (hy : holdsAt f y)
    (h0x : A2 f x = H (A1 f x)) (h0y : A2 f y = H (A1 f y))
    (h1x : A2 f (x + 1) = H (A1 f (x + 1)))
    (h1y : A2 f (y + 1) = H (A1 f (y + 1)))
    (eq : A1 f x = A1 f y) : x = y := by
  have h2 : A2 f x = A2 f y := by rw [h0x, h0y, eq]
  have hf : f x = f y := by
    unfold holdsAt at hx hy
    rw [hx, hy, eq, h2]
  have hs : A2 f (x + 1) = A2 f (y + 1) := by
    rw [shift_inner, shift_inner, eq]
  have hk := hH (h1x.symm.trans (hs.trans h1y))
  rw [shifted_first, shifted_first, hf] at hk
  grind

theorem affine_collision {f : Rat → Rat} (a b : Rat) (ha : a ≠ 0)
    (h : ∀ x, A2 f x = a * A1 f x + b)
    (hf : ∀ x, holdsAt f x) : Function.Injective (A1 f) := by
  intro x y e
  have inj : Function.Injective (fun t : Rat => a * t + b) := by
    intro u v huv
    grind
  exact local_collision inj (hf x) (hf y) (h x) (h y) (h _) (h _) e

theorem affine_update (a b x : Rat) :
    let f := fun z : Rat => a * z + b
    f (A1 f x) + f (A2 f x) = 2 * a * (1 - a) * x + (3 * a * a + 2 * (1 - a) * b) := by
  simp only [A1, A2]
  grind

theorem affine_tail_impossible (a b : Rat)
    (ha : a = 2 * a * (1 - a))
    (hb : b = 3 * a * a + 2 * (1 - a) * b) : a = 0 ∧ b = 0 := by
  grind

theorem affine_solution_zero (a b : Rat)
    (h : ∀ x, holdsAt (fun t => a * t + b) x) : a = 0 ∧ b = 0 := by
  have at0 := h 0
  have at1 := h 1
  unfold holdsAt at at0 at1
  rw [affine_update] at at0 at1
  apply affine_tail_impossible <;> grind

theorem positive_degree_increase (d : Nat) (h : 1 < d) : d < d * d := by
  have p : 0 < d := by omega
  have q := Nat.mul_lt_mul_of_pos_right h p
  simpa using q

theorem sole_composed_pole (m k : Nat) (h : m * k = 1) : m = 1 ∧ k = 1 := by
  have hm : 1 ≤ m := by
    by_cases e : m = 0
    · simp [e] at h
    · omega
  have hk : 1 ≤ k := by
    by_cases e : k = 0
    · simp [e] at h
    · omega
  have em : m ≤ m*k := by simpa using Nat.mul_le_mul_left m hk
  have ek : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm
  omega

theorem paired_composed_poles (m k : Nat) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (h : m*k - 1 = 1) : m = 2 ∧ k = 1 := by
  have e : m*k = 2 := by omega
  have le : m ≤ m*k := by
    simpa using Nat.mul_le_mul_left m hk
  have eq : m = 2 := by omega
  rw [eq] at e
  omega

theorem two_simple_poles_both (r s : Rat)
    (h : r + s ≠ 0) (hyp : -(r+s) = r+s) : False := by grind

theorem two_simple_poles_both_zero (r c : Rat)
    (h : r ≠ 0) (hc : c = -r) (hyp : c = -2*r) : False := by grind

theorem two_simple_poles_left (q r : Rat)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2) (_hr : r ≠ 0)
    (primary : -r*q = (1-q)*(2-q))
    (secondary : r*(1-2*q) = 0 ∨ r*(1-2*q) = (1-q)*q)
    (cross : r*(2-q) = q ∨ r*(2-q) = (2-q)*q) : False := by
  rcases secondary with hz | hs
  · have eq : q = 1/2 := by grind
    rw [eq] at primary cross
    grind
  · have e : (3*q-2)*(q-1) = 0 := by grind
    have eq : q = 2/3 := by grind
    rw [eq] at primary cross
    grind

theorem two_simple_poles_right (q r : Rat)
    (hq1 : q ≠ 1) (hq2 : q ≠ 2) (_hq3 : q ≠ 3) (hr : r ≠ 0)
    (primary : r*(3-q) = (2-q)*(q-1))
    (secondary : r*(5-2*q) = 0 ∨ r*(5-2*q) = (2-q)*(3-q))
    (cross : r*(1-q) = -(3-q) ∨ r*(1-q) = (1-q)*(3-q)) : False := by
  rcases secondary with hz | hs
  · have eq : q = 5/2 := by grind
    rw [eq] at primary cross
    grind
  · have e : (3*q-7)*(q-2) = 0 := by grind
    have eq : q = 7/3 := by grind
    rw [eq] at primary cross
    grind

theorem pole_neighbor {P : Int → Prop}
    (h : ∀ x, P (x - 1) ↔ P (x - 2)) (x : Int) : P (x + 1) ↔ P x := by
  have s := h (x + 2)
  have e : x + 2 - 1 = x + 1 := by omega
  have e' : x + 2 - 2 = x := by omega
  simpa only [e, e'] using s

theorem pole_forward {P : Int → Prop}
    (hp : ∀ x, P (x - 1) ↔ P (x - 2)) (p : Int) (n : Nat) :
    P (p + (n : Int)) ↔ P p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : p + (↑(n + 1) : Int) = (p + (n : Int)) + 1 := by omega
    rw [e, pole_neighbor hp, ih]

theorem pole_backward {P : Int → Prop}
    (hp : ∀ x, P (x - 1) ↔ P (x - 2)) (p : Int) (n : Nat) :
    P (p - (n : Int)) ↔ P p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (p - (↑(n + 1) : Int)) + 1 = p - (n : Int) := by omega
    have h := pole_neighbor hp (p - (↑(n + 1) : Int))
    rw [e] at h
    exact h.symm.trans ih

theorem unbounded_poles_right {P : Int → Prop}
    (h : ∀ x, P (x - 1) ↔ P (x - 2)) {p : Int} (hp : P p) (B : Int) :
    ∃ x, B < x ∧ P x := by
  let n := (B - p).natAbs + 1
  refine ⟨p + (n : Int), ?_, (pole_forward h p n).mpr hp⟩
  dsimp [n]
  omega

theorem unbounded_poles_left {P : Int → Prop}
    (h : ∀ x, P (x - 1) ↔ P (x - 2)) {p : Int} (hp : P p) (B : Int) :
    ∃ x, x < B ∧ P x := by
  let n := (p - B).natAbs + 1
  refine ⟨p - (n : Int), ?_, (pole_backward h p n).mpr hp⟩
  dsimp [n]
  omega

def polePairRule (s : Nat → Rat) : Prop :=
  ∀ n, s n ≠ 0 → s (n + 1) ≠ 0 → s (n + 2) + s (n + 1) + s n = 0

theorem pole_triple_forces_next {s : Nat → Rat} (rule : polePairRule s) (n : Nat)
    (h0 : s n ≠ 0) (h1 : s (n+1) ≠ 0) (h2 : s (n+2) ≠ 0) :
    s (n+3) = s n := by
  have h := rule n h0 h1
  have k := rule (n+1) h1 h2
  change s (n+3) + s (n+2) + s (n+1) = 0 at k
  grind

theorem triple_nonzero_forever {s : Nat → Rat} (rule : polePairRule s) (i : Nat)
    (h0 : s i ≠ 0) (h1 : s (i+1) ≠ 0) (h2 : s (i+2) ≠ 0) (k : Nat) :
    s (i+k) ≠ 0 ∧ s (i+k+1) ≠ 0 ∧ s (i+k+2) ≠ 0 := by
  induction k with
  | zero => exact ⟨h0,h1,h2⟩
  | succ k ih =>
    obtain ⟨e0,e1,e2⟩ := ih
    have en := pole_triple_forces_next rule (i+k) e0 e1 e2
    change s (i+k+1) ≠ 0 ∧ s (i+k+2) ≠ 0 ∧ s (i+k+3) ≠ 0
    exact ⟨e1,e2,by rw [en]; exact e0⟩

theorem finite_no_three_consecutive {s : Nat → Rat} (rule : polePairRule s)
    {N : Nat} (end' : ∀ n, N ≤ n → s n = 0) (i : Nat) :
    s i = 0 ∨ s (i+1) = 0 ∨ s (i+2) = 0 := by
  by_cases h0 : s i = 0
  · exact Or.inl h0
  by_cases h1 : s (i+1) = 0
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ?_)
  by_cases h2 : s (i+2) = 0
  · exact h2
  exfalso
  apply (triple_nonzero_forever rule i h0 h1 h2 N).1
  exact end' (i+N) (by omega)

theorem finite_pair_opposite {s : Nat → Rat} (rule : polePairRule s)
    {N : Nat} (end' : ∀ n, N ≤ n → s n = 0) (i : Nat)
    (h0 : s i ≠ 0) (h1 : s (i+1) ≠ 0) : s (i+1) = -s i := by
  have e := finite_no_three_consecutive rule end' i
  have e2 : s (i+2) = 0 := e.resolve_left h0 |>.resolve_left h1
  have k := rule i h0 h1
  grind

def tendsAlong {α : Type} (near : α → α → Nat → Prop)
    (s : Nat → α) (a : α) : Prop :=
  ∀ k, ∃ N, ∀ n, N ≤ n → near a (s n) k

def separatedAt {α : Type} (near : α → α → Nat → Prop)
    (P : α → Prop) (a : α) : Prop :=
  ∃ k, ∀ b, P b → near a b k → b = a

theorem discrete_limit_locks {α : Type} {near : α → α → Nat → Prop}
    {P : α → Prop} {s : Nat → α} {a : α} (hs : ∀ n, P (s n))
    (hl : tendsAlong near s a) (hd : separatedAt near P a) :
    ∃ N, ∀ n, N ≤ n → s n = a := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨N, hN⟩ := hl k
  exact ⟨N, fun n hn => hk _ (hs n) (hN n hn)⟩

theorem increments_tail {s : Nat → Rat} {a : Rat} {N : Nat}
    (h : ∀ n, N ≤ n → s (n + 1) - s n = a) (k : Nat) :
    s (N + k) = s N + (k : Rat) * a := by
  induction k with
  | zero => simp [Rat.add_zero]
  | succ k ih =>
    have step := h (N + k) (by omega)
    have e : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    change s (N + k + 1) = s N + ((k + 1 : Nat) : Rat) * a
    rw [e]
    grind

theorem close_steps_affine {near : Rat → Rat → Nat → Prop}
    {P : Rat → Prop} {s : Nat → Rat} {a : Rat}
    (hs : ∀ n, P (s (n + 1) - s n))
    (hl : tendsAlong near (fun n => s (n + 1) - s n) a)
    (hd : separatedAt near P a) :
    ∃ N, ∀ k, s (N + k) = s N + (k : Rat) * a := by
  obtain ⟨N, hN⟩ := discrete_limit_locks hs hl hd
  exact ⟨N, increments_tail hN⟩

theorem zero_step_cannot_escape {near : Rat → Rat → Nat → Prop}
    {P : Rat → Prop} {s : Nat → Rat}
    (hs : ∀ n, P (s (n + 1) - s n))
    (hl : tendsAlong near (fun n => s (n + 1) - s n) 0)
    (hd : separatedAt near P 0)
    (escape : ∀ a N, ∃ n, N ≤ n ∧ s n ≠ a) : False := by
  obtain ⟨N, hN⟩ := close_steps_affine hs hl hd
  obtain ⟨n, hn, he⟩ := escape (s N) N
  have q := hN (n - N)
  have eq : N + (n - N) = n := by omega
  rw [eq] at q
  exact he (by simpa [Rat.add_zero] using q)

def shift {α : Type} (t : α → α) (f : α → Rat) := fun x => f (t x)

def iterate {α : Type} (T : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => T (iterate T n x)

theorem iterate_add {α : Type} (T : α → α) (i j : Nat) (x : α) :
    iterate T (i+j) x = iterate T i (iterate T j x) := by
  induction i with
  | zero => simp [iterate]
  | succ i ih =>
    have e : i + 1 + j = (i+j)+1 := by omega
    rw [e]
    simp only [iterate, ih]

theorem iterate_injective {α : Type} {T : α → α} (h : Function.Injective T) (i : Nat) :
    Function.Injective (iterate T i) := by
  induction i with
  | zero => intro a b eq; exact eq
  | succ i ih =>
    intro a b eq
    exact ih (h eq)

theorem repeat_gives_period {α : Type} {t : α → α} (ht : Function.Surjective t)
    {f : α → Rat} {i j : Nat} (hij : i < j)
    (heq : iterate (shift t) i f = iterate (shift t) j f) :
    0 < j - i ∧ iterate (shift t) (j - i) f = f := by
  have inj : Function.Injective (shift t) := by
    intro u v h
    funext x
    obtain ⟨y, hy⟩ := ht x
    simpa [shift, hy] using congrFun h y
  refine ⟨by omega, ?_⟩
  apply iterate_injective inj i
  rw [← iterate_add]
  have e : i + (j - i) = j := by omega
  rw [e]
  exact heq.symm

def monomial (e : Int) (c : Rat) (x : Int) : Rat := if x = e then c else 0

theorem distinct_monomials {m n : Int} {a b : Rat} (hd : m ≠ n) (ha : a ≠ 0) :
    ∃ k, monomial m a k + monomial n b k ≠ 0 := by
  refine ⟨m, ?_⟩
  simpa [monomial, hd, Rat.add_zero] using ha

theorem identical_monomials {m : Int} {a : Rat} (ha : a ≠ 0) :
    ∃ k, monomial m a k + monomial m a k ≠ 0 := by
  refine ⟨m, ?_⟩
  simp only [monomial]
  grind

theorem separate_exponential_group {m n : Int} {a b : Rat}
    (ha : a ≠ 0) (hc : m = n → b = a) :
    ∃ k, monomial m a k + monomial n b k ≠ 0 := by
  by_cases h : m = n
  · rw [hc h, ← h]
    exact identical_monomials ha
  · exact distinct_monomials h ha

end HofstadterPole
#print axioms HofstadterPole.shift_inner
#print axioms HofstadterPole.shifted_first
#print axioms HofstadterPole.local_collision
#print axioms HofstadterPole.affine_collision
#print axioms HofstadterPole.affine_update
#print axioms HofstadterPole.affine_tail_impossible
#print axioms HofstadterPole.affine_solution_zero
#print axioms HofstadterPole.positive_degree_increase
#print axioms HofstadterPole.sole_composed_pole
#print axioms HofstadterPole.paired_composed_poles
#print axioms HofstadterPole.two_simple_poles_both
#print axioms HofstadterPole.two_simple_poles_both_zero
#print axioms HofstadterPole.two_simple_poles_left
#print axioms HofstadterPole.two_simple_poles_right
#print axioms HofstadterPole.pole_neighbor
#print axioms HofstadterPole.pole_forward
#print axioms HofstadterPole.pole_backward
#print axioms HofstadterPole.unbounded_poles_right
#print axioms HofstadterPole.unbounded_poles_left
#print axioms HofstadterPole.pole_triple_forces_next
#print axioms HofstadterPole.triple_nonzero_forever
#print axioms HofstadterPole.finite_no_three_consecutive
#print axioms HofstadterPole.finite_pair_opposite
#print axioms HofstadterPole.discrete_limit_locks
#print axioms HofstadterPole.increments_tail
#print axioms HofstadterPole.close_steps_affine
#print axioms HofstadterPole.zero_step_cannot_escape
#print axioms HofstadterPole.iterate_add
#print axioms HofstadterPole.iterate_injective
#print axioms HofstadterPole.repeat_gives_period
#print axioms HofstadterPole.distinct_monomials
#print axioms HofstadterPole.identical_monomials
#print axioms HofstadterPole.separate_exponential_group
