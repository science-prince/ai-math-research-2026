import Std

namespace NimBoundaryAudit

abbrev Grid := Nat → Nat → Nat

def used (A : Grid) (i j v : Nat) : Prop :=
  (∃ a, a < i ∧ A a j = v) ∨ (∃ b, b < j ∧ A i b = v)

def isMex (A : Grid) (i j : Nat) : Prop :=
  ¬used A i j (A i j) ∧ ∀ v < A i j, used A i j v

def outside (s i j : Nat) : Prop := s ≤ i ∨ s ≤ j

theorem eq_of_same_history {A B : Grid} {i j : Nat}
    (hA : isMex A i j) (hB : isMex B i j)
    (h : ∀ v, used A i j v ↔ used B i j v) : A i j = B i j := by
  have hab : ¬A i j < B i j := fun hlt =>
    hA.1 ((h _).mpr (hB.2 _ hlt))
  have hba : ¬B i j < A i j := fun hlt =>
    hB.1 ((h _).mp (hA.2 _ hlt))
  omega

theorem block_interchange (s : Nat) (A B : Grid)
    (ha : ∀ i j, outside s i j → isMex A i j)
    (hb : ∀ i j, outside s i j → isMex B i j)
    (hr : ∀ i < s, ∀ v, (∃ b, b < s ∧ A i b = v) ↔ (∃ b, b < s ∧ B i b = v))
    (hc : ∀ j < s, ∀ v, (∃ a, a < s ∧ A a j = v) ↔ (∃ a, a < s ∧ B a j = v)) :
    ∀ i j, outside s i j → A i j = B i j := by
  suffices H : ∀ n i j, i+j = n → outside s i j → A i j = B i j by
    exact fun i j ho => H (i+j) i j rfl ho
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hn ho
    apply eq_of_same_history (ha i j ho) (hb i j ho)
    intro v
    have col : (∃ a, a < i ∧ A a j = v) ↔ (∃ a, a < i ∧ B a j = v) := by
      constructor
      · rintro ⟨a,hai,hval⟩
        by_cases hs : outside s a j
        · exact ⟨a, hai, (ih (a+j) (by omega) a j rfl hs).symm.trans hval⟩
        · unfold outside at hs ho
          have hj : j < s := by omega
          have hi : s ≤ i := by omega
          have ha' : a < s := by omega
          obtain ⟨a', has, hv⟩ := (hc j hj v).mp ⟨a, ha', hval⟩
          exact ⟨a', by omega, hv⟩
      · rintro ⟨a,hai,hval⟩
        by_cases hs : outside s a j
        · exact ⟨a, hai, (ih (a+j) (by omega) a j rfl hs).trans hval⟩
        · unfold outside at hs ho
          have hj : j < s := by omega
          have hi : s ≤ i := by omega
          have ha' : a < s := by omega
          obtain ⟨a', has, hv⟩ := (hc j hj v).mpr ⟨a, ha', hval⟩
          exact ⟨a', by omega, hv⟩
    have row : (∃ b, b < j ∧ A i b = v) ↔ (∃ b, b < j ∧ B i b = v) := by
      constructor
      · rintro ⟨b,hbj,hval⟩
        by_cases hs : outside s i b
        · exact ⟨b, hbj, (ih (i+b) (by omega) i b rfl hs).symm.trans hval⟩
        · unfold outside at hs ho
          have hi : i < s := by omega
          have hj : s ≤ j := by omega
          have hb' : b < s := by omega
          obtain ⟨b', hbs, hv⟩ := (hr i hi v).mp ⟨b, hb', hval⟩
          exact ⟨b', by omega, hv⟩
      · rintro ⟨b,hbj,hval⟩
        by_cases hs : outside s i b
        · exact ⟨b, hbj, (ih (i+b) (by omega) i b rfl hs).trans hval⟩
        · unfold outside at hs ho
          have hi : i < s := by omega
          have hj : s ≤ j := by omega
          have hb' : b < s := by omega
          obtain ⟨b', hbs, hv⟩ := (hr i hi v).mpr ⟨b, hb', hval⟩
          exact ⟨b', by omega, hv⟩
    unfold used
    exact or_congr col row

def seed (tripod : Bool) (i j : Nat) : Nat :=
  (if tripod then 5-(i+j) else i+j+2) % 3

theorem seed_symmetric (t : Bool) (i j : Nat) : seed t i j = seed t j i := by
  simp only [seed, Nat.add_comm i j]

private theorem seed_finite :
    ∀ (t : Bool) (i v : Fin 3), ∃ j : Fin 3, seed t i.val j.val = v.val := by
  decide

theorem seed_range (t : Bool) {i : Nat} (hi : i < 3) (v : Nat) :
    (∃ j, j < 3 ∧ seed t i j = v) ↔ v < 3 := by
  constructor
  · rintro ⟨j, _, h⟩
    rw [← h]
    apply Nat.mod_lt
    decide
  · intro hv
    have h := seed_finite t ⟨i,hi⟩ ⟨v,hv⟩
    obtain ⟨j,hj⟩ := h
    exact ⟨j.val, j.isLt, hj⟩

theorem center_two_bridge (A T : Grid)
    (ha : ∀ i j, outside 3 i j → isMex A i j)
    (ht : ∀ i j, outside 3 i j → isMex T i j)
    (sa : ∀ i < 3, ∀ j < 3, A i j = seed false i j)
    (st : ∀ i < 3, ∀ j < 3, T i j = seed true i j) :
    ∀ i j, outside 3 i j → A i j = T i j := by
  apply block_interchange 3 A T ha ht
  · intro i hi v
    constructor
    · rintro ⟨j,hj,h⟩
      have h' := (seed_range false hi v).mp ⟨j,hj,(sa i hi j hj).symm.trans h⟩
      obtain ⟨k,hk,hv⟩ := (seed_range true hi v).mpr h'
      exact ⟨k,hk,(st i hi k hk).trans hv⟩
    · rintro ⟨j,hj,h⟩
      have h' := (seed_range true hi v).mp ⟨j,hj,(st i hi j hj).symm.trans h⟩
      obtain ⟨k,hk,hv⟩ := (seed_range false hi v).mpr h'
      exact ⟨k,hk,(sa i hi k hk).trans hv⟩
  · intro j hj v
    constructor
    · rintro ⟨i,hi,h⟩
      have hs := (seed_symmetric false j i).trans ((sa i hi j hj).symm.trans h)
      have h' := (seed_range false hj v).mp ⟨i,hi,hs⟩
      obtain ⟨k,hk,hv⟩ := (seed_range true hj v).mpr h'
      exact ⟨k,hk,(st k hk j hj).trans ((seed_symmetric true k j).trans hv)⟩
    · rintro ⟨i,hi,h⟩
      have hs := (seed_symmetric true j i).trans ((st i hi j hj).symm.trans h)
      have h' := (seed_range true hj v).mp ⟨i,hi,hs⟩
      obtain ⟨k,hk,hv⟩ := (seed_range false hj v).mpr h'
      exact ⟨k,hk,(sa k hk j hj).trans ((seed_symmetric false k j).trans hv)⟩

def eventualAddPeriod (A : Grid) (i p : Nat) : Prop :=
  0 < p ∧ ∃ N : Nat, ∀ j ≥ N, A i (j+p) = A i j + p

theorem bridge_periods {A T : Grid} {s : Nat}
    (h : ∀ i j, outside s i j → A i j = T i j) (i p : Nat) :
    eventualAddPeriod A i p ↔ eventualAddPeriod T i p := by
  constructor
  · rintro ⟨hp,N,hN⟩
    refine ⟨hp, N+s, ?_⟩
    intro j hj
    rw [← h i (j+p) (Or.inr (by omega)), ← h i j (Or.inr (by omega))]
    exact hN j (by omega)
  · rintro ⟨hp,N,hN⟩
    refine ⟨hp, N+s, ?_⟩
    intro j hj
    rw [h i (j+p) (Or.inr (by omega)), h i j (Or.inr (by omega))]
    exact hN j (by omega)

def boundary (i : Nat) : Nat := if i = 0 then 2 else if i = 2 then 0 else i

def needsMex (t : Bool) (i j : Nat) : Prop :=
  (t = true ∧ 0 < i ∧ 0 < j) ∨ (t = false ∧ (0 < i ∨ 0 < j))

def pureCompletion (C : Grid) : Prop :=
  C 0 0 = 2 ∧ ∀ i j, needsMex false i j → isMex C i j

def tripodCompletion (C : Grid) : Prop :=
  (∀ i, C 0 i = boundary i ∧ C i 0 = boundary i) ∧
  ∀ i j, needsMex true i j → isMex C i j

private def finUsed (t : Bool) (i j : Fin 3) (v : Nat) : Prop :=
  (∃ a : Fin 3, a.val < i.val ∧ seed t a.val j.val = v) ∨
    (∃ b : Fin 3, b.val < j.val ∧ seed t i.val b.val = v)

private theorem seed_mex_test : ∀ (t : Bool) (i j : Fin 3),
    needsMex t i.val j.val →
    ¬finUsed t i j (seed t i.val j.val) ∧
      ∀ v : Fin 3, v.val < seed t i.val j.val → finUsed t i j v.val := by
  unfold needsMex finUsed
  decide

private theorem fin_used_iff (t : Bool) (i j : Fin 3) (v : Nat) :
    finUsed t i j v ↔ used (seed t) i.val j.val v := by
  constructor
  · rintro (⟨a,ha,h⟩ | ⟨b,hb,h⟩)
    · exact Or.inl ⟨a.val,ha,h⟩
    · exact Or.inr ⟨b.val,hb,h⟩
  · rintro (⟨a,ha,h⟩ | ⟨b,hb,h⟩)
    · exact Or.inl ⟨⟨a, Nat.lt_trans ha i.isLt⟩,ha,h⟩
    · exact Or.inr ⟨⟨b, Nat.lt_trans hb j.isLt⟩,hb,h⟩

private theorem seed_mex {t : Bool} {i j : Nat} (hi : i < 3) (hj : j < 3)
    (h : needsMex t i j) : isMex (seed t) i j := by
  have htest := seed_mex_test t ⟨i,hi⟩ ⟨j,hj⟩ h
  refine ⟨fun hu => htest.1 ((fin_used_iff t ⟨i,hi⟩ ⟨j,hj⟩ _).mpr hu), ?_⟩
  intro v hv
  have hsmall : seed t i j < 3 := Nat.mod_lt _ (by decide)
  have hv' : v < 3 := by omega
  exact (fin_used_iff t ⟨i,hi⟩ ⟨j,hj⟩ v).mp (htest.2 ⟨v,hv'⟩ hv)

private theorem seed_boundary_test : ∀ k : Fin 3,
    seed true 0 k.val = boundary k.val ∧ seed true k.val 0 = boundary k.val := by
  decide

theorem match_seed (A : Grid) (t : Bool)
    (hm : ∀ i j, needsMex t i j → isMex A i j)
    (hb : ∀ i < 3, ∀ j < 3, ¬needsMex t i j → A i j = seed t i j) :
    ∀ i < 3, ∀ j < 3, A i j = seed t i j := by
  suffices H : ∀ n i j, i+j = n → i < 3 → j < 3 → A i j = seed t i j by
    exact fun i hi j hj => H (i+j) i j rfl hi hj
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hn hi hj
    by_cases h : needsMex t i j
    · apply eq_of_same_history (hm i j h) (seed_mex hi hj h)
      intro v
      constructor
      · rintro (⟨a,ha,hv⟩ | ⟨b,hb,hv⟩)
        · exact Or.inl ⟨a,ha,(ih (a+j) (by omega) a j rfl (by omega) hj).symm.trans hv⟩
        · exact Or.inr ⟨b,hb,(ih (i+b) (by omega) i b rfl hi (by omega)).symm.trans hv⟩
      · rintro (⟨a,ha,hv⟩ | ⟨b,hb,hv⟩)
        · exact Or.inl ⟨a,ha,(ih (a+j) (by omega) a j rfl (by omega) hj).trans hv⟩
        · exact Or.inr ⟨b,hb,(ih (i+b) (by omega) i b rfl hi (by omega)).trans hv⟩
    · exact hb i hi j hj h

theorem pure_seed {A : Grid} (h : pureCompletion A) : ∀ i < 3, ∀ j < 3,
    A i j = seed false i j := by
  apply match_seed A false h.2
  intro i hi j hj hn
  simp [needsMex] at hn
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst i
  subst j
  exact h.1

theorem tripod_seed {T : Grid} (h : tripodCompletion T) : ∀ i < 3, ∀ j < 3,
    T i j = seed true i j := by
  apply match_seed T true h.2
  intro i hi j hj hn
  simp [needsMex] at hn
  by_cases h0 : i = 0
  · subst i
    exact (h.1 j).1.trans (seed_boundary_test ⟨j,hj⟩).1.symm
  · have hj0 : j = 0 := by omega
    subst j
    exact (h.1 i).2.trans (seed_boundary_test ⟨i,hi⟩).2.symm

theorem boundary_self_inv (i : Nat) : boundary (boundary i) = i := by
  by_cases h0 : i = 0
  · simp [boundary,h0]
  · by_cases h2 : i = 2
    · simp [boundary,h2]
    · simp [boundary,h0,h2]

theorem boundary_below {i s : Nat} (hs : 3 ≤ s) : boundary i < s ↔ i < s := by
  by_cases h0 : i = 0
  · simp [boundary,h0]; omega
  · by_cases h2 : i = 2
    · simp [boundary,h2]; omega
    · simp [boundary,h0,h2]

theorem tripod_mex_outside {T : Grid} (h : tripodCompletion T) (i j : Nat)
    (ho : outside 3 i j) : isMex T i j := by
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · exact h.2 i j (by simp [needsMex,hi,hj])
    · have hj0 : j = 0 := by omega
      subst j
      have hi3 : 3 ≤ i := by rcases ho with h | h <;> omega
      have bi : boundary i = i := by
        simp [boundary, show i ≠ 0 by omega, show i ≠ 2 by omega]
      have ti : T i 0 = i := (h.1 i).2.trans bi
      unfold isMex
      rw [ti]
      refine ⟨?_, ?_⟩
      · rintro (⟨a,ha,ht⟩ | ⟨b,hb,ht⟩)
        · have hz : boundary a = i := (h.1 a).2.symm.trans ht
          have hb := (boundary_below (i:=a) hi3).mpr ha
          omega
        · omega
      · intro v hv
        exact Or.inl ⟨boundary v, (boundary_below hi3).mpr hv,
          (h.1 (boundary v)).2.trans (boundary_self_inv v)⟩
  · have hi0 : i = 0 := by omega
    subst i
    have hj3 : 3 ≤ j := by rcases ho with h | h <;> omega
    have bj : boundary j = j := by
      simp [boundary, show j ≠ 0 by omega, show j ≠ 2 by omega]
    have tj : T 0 j = j := (h.1 j).1.trans bj
    unfold isMex
    rw [tj]
    refine ⟨?_, ?_⟩
    · rintro (⟨a,ha,ht⟩ | ⟨b,hb,ht⟩)
      · omega
      · have hz : boundary b = j := (h.1 b).1.symm.trans ht
        have hb' := (boundary_below (i:=b) hj3).mpr hb
        omega
    · intro v hv
      exact Or.inr ⟨boundary v, (boundary_below hj3).mpr hv,
        (h.1 (boundary v)).1.trans (boundary_self_inv v)⟩

theorem canonical_adaptor {A T : Grid} (ha : pureCompletion A) (ht : tripodCompletion T) :
    ∀ i j, outside 3 i j → A i j = T i j := by
  apply center_two_bridge A T ?_ (tripod_mex_outside ht) (pure_seed ha) (tripod_seed ht)
  intro i j ho
  apply ha.2
  simp only [needsMex, Bool.false_eq_true, false_and, true_and, false_or]
  rcases ho with h | h <;> omega

theorem canonical_periods {A T : Grid} (ha : pureCompletion A) (ht : tripodCompletion T)
    (i p : Nat) : eventualAddPeriod A i p ↔ eventualAddPeriod T i p :=
  bridge_periods (canonical_adaptor ha ht) i p

def available (A : Grid) (i j v : Nat) : Prop :=
  (∀ a < i, A a j ≠ v) ∧ (∀ b < j, A i b ≠ v)

theorem available_iff_not_used {A : Grid} {i j v : Nat} :
    available A i j v ↔ ¬used A i j v := by
  constructor
  · rintro ⟨hcol,hrow⟩ (⟨a,ha,h⟩ | ⟨b,hb,h⟩)
    · exact hcol a ha h
    · exact hrow b hb h
  · intro h
    exact ⟨fun a ha ha' => h (Or.inl ⟨a,ha,ha'⟩), fun b hb hb' => h (Or.inr ⟨b,hb,hb'⟩)⟩

theorem mex_iff_least_available {A : Grid} {i j : Nat} :
    isMex A i j ↔ available A i j (A i j) ∧
      ∀ v, available A i j v → A i j ≤ v := by
  constructor
  · intro h
    refine ⟨available_iff_not_used.mpr h.1, ?_⟩
    intro v hv
    by_cases hlt : A i j ≤ v
    · exact hlt
    · exact False.elim ((available_iff_not_used.mp hv) (h.2 v (by omega)))
  · rintro ⟨h0,h1⟩
    refine ⟨available_iff_not_used.mp h0, ?_⟩
    intro v hv
    by_cases hu : used A i j v
    · exact hu
    · have hle := h1 v (available_iff_not_used.mpr hu)
      omega

def period {α : Type} (u : Nat → α) (p : Nat) : Prop :=
  0 < p ∧ ∃ N : Nat, ∀ j ≥ N, u (j+p) = u j

theorem mul_period {α : Type} {u : Nat → α} {p N : Nat}
    (hp : ∀ n ≥ N, u (n+p) = u n) {n : Nat} (hn : N ≤ n) :
    ∀ k, u (n+k*p) = u n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hp _ (by omega)]
    exact ih

theorem period_remainder {α : Type} {u : Nat → α} {p q : Nat}
    (hp : period u p) (hq : period u q) (hn : 0 < q % p) : period u (q % p) := by
  obtain ⟨_,np,hp⟩ := hp
  obtain ⟨_,nq,hq⟩ := hq
  refine ⟨hn,np+nq,?_⟩
  intro n h
  have hmul := mul_period hp (n:=n+q%p) (by omega) (q/p)
  have ht : n + q % p + (q / p) * p = n + q := by
    rw [Nat.add_assoc, Nat.mul_comm (q / p) p, Nat.mod_add_div]
  rw [ht, hq n (by omega)] at hmul
  exact hmul.symm

theorem least_period_dvd {α : Type} {u : Nat → α} {p q : Nat}
    (hp : period u p) (hmin : ∀ m, period u m → p ≤ m) (hq : period u q) : p ∣ q := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hn : q % p = 0
  · exact hn
  · have hl := hmin (q % p) (period_remainder hp hq (by omega))
    have hh := Nat.mod_lt q hp.1
    omega

theorem addperiod_as_displacement {A : Grid} {i p : Nat} :
    eventualAddPeriod A i p ↔ period (fun j => (A i j : Int) - (j : Int)) p := by
  constructor
  · rintro ⟨hp,N,hN⟩
    refine ⟨hp,N,?_⟩
    intro j hj
    have hx := hN j hj
    change (A i (j+p) : Int) - ((j+p : Nat) : Int) = (A i j : Int) - (j : Int)
    omega
  · rintro ⟨hp,N,hN⟩
    refine ⟨hp,N,?_⟩
    intro j hj
    have hx := hN j hj
    change (A i (j+p) : Int) - ((j+p : Nat) : Int) = (A i j : Int) - (j : Int) at hx
    omega

def advance {ι : Type} (f : ι → ι) (initial : ι → Bool) : Nat → ι → Bool
  | 0 => initial
  | n+1 => fun j => advance f initial n (f j)

theorem pure_copy_guards {ι : Type} (f : ι → ι) (initial : ι → Bool) (G : ι → ι → Prop)
    (closed : ∀ x y, G x y → G (f x) (f y))
    (seedValid : ∀ x y, G x y → initial x ≠ initial y) :
    ∀ n x y, G x y → advance f initial n x ≠ advance f initial n y := by
  intro n
  induction n with
  | zero => exact seedValid
  | succ n ih => exact fun x y h => ih _ _ (closed x y h)

#print axioms available_iff_not_used
#print axioms mex_iff_least_available
#print axioms mul_period
#print axioms period_remainder
#print axioms least_period_dvd
#print axioms addperiod_as_displacement
#print axioms pure_copy_guards

#print axioms seed_mex_test
#print axioms seed_boundary_test
#print axioms match_seed
#print axioms pure_seed
#print axioms tripod_seed
#print axioms boundary_self_inv
#print axioms boundary_below
#print axioms tripod_mex_outside
#print axioms canonical_adaptor
#print axioms canonical_periods
#print axioms eq_of_same_history
#print axioms block_interchange
#print axioms seed_symmetric
#print axioms seed_finite
#print axioms seed_range
#print axioms center_two_bridge
#print axioms bridge_periods

end NimBoundaryAudit

namespace CopyPairAudit

inductive Slot where
  | fresh
  | full
  | owned (first : Bool)
  deriving DecidableEq

def Slot.firstUsed : Slot → Bool
  | .fresh => false
  | .full => true
  | .owned b => b

def Slot.secondUsed : Slot → Bool
  | .fresh => false
  | .full => true
  | .owned b => !b

def Slot.addFirst : Slot → Slot
  | .fresh => .owned true
  | _ => .full

def Slot.addSecond : Slot → Slot
  | .fresh => .owned false
  | _ => .full

-- The ordered holes are left and right.  Given that all other smaller
-- candidates are blocked, this is the literal two-row greedy transition
-- restricted to outcomes that occupy both holes.
def literal (left right : Slot) : Option (Slot × Slot) :=
  if left.firstUsed then
    if left.secondUsed || right.firstUsed then none
    else some (left.addSecond,right.addFirst)
  else
    if right.secondUsed then none
    else some (left.addFirst,right.addSecond)

inductive Sym where
  | fresh
  | full
  | ref (n : Nat)

def materialize (bits : Nat → Bool) : Sym → Slot
  | .fresh => .fresh
  | .full => .full
  | .ref n => .owned (bits n)

def evalGuard (bits : Nat → Bool) : Option (Nat × Nat) → Prop
  | none => True
  | some (i,j) => bits i ≠ bits j

abbrev Update := (Sym × Sym) × Option (Nat × Nat)

def symbolic : Sym → Sym → Option Update
  | .fresh,.fresh => some ((.ref 1,.ref 0),none)
  | .fresh,.ref b => some ((.ref 1,.full),some (0,b))
  | .ref a,.fresh => some ((.full,.ref a),none)
  | .ref a,.ref b => some ((.full,.full),some (a,b))
  | _,_ => none

theorem phase_update_sound (bits : Nat → Bool) (z : bits 0 = false) (o : bits 1 = true)
    (left right : Sym) (u : Update) (h : symbolic left right = some u)
    (a : evalGuard bits u.2) :
    literal (materialize bits left) (materialize bits right) =
      some (materialize bits u.1.1,materialize bits u.1.2) := by
  cases left <;> cases right <;>
    simp only [symbolic, Option.some.injEq, reduceCtorEq] at h
  · subst u
    simp [literal, materialize, Slot.firstUsed, Slot.secondUsed, Slot.addFirst, Slot.addSecond,z,o]
  · rename_i b
    subst u
    have hb : bits b = true := by
      cases h : bits b <;> simp_all [evalGuard]
    simp [literal, materialize, Slot.firstUsed, Slot.secondUsed, Slot.addFirst, Slot.addSecond,hb,o]
  · rename_i x
    subst u
    cases h : bits x <;>
      simp [literal, materialize, Slot.firstUsed, Slot.secondUsed, Slot.addFirst, Slot.addSecond,h]
  · rename_i x y
    subst u
    cases h₁ : bits x <;> cases h₂ : bits y <;>
      simp_all [evalGuard, literal, materialize, Slot.firstUsed, Slot.secondUsed,
        Slot.addFirst, Slot.addSecond]

#print axioms phase_update_sound
end CopyPairAudit
