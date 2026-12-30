import Lean

namespace WiderTransportGap

theorem nonincrease (j : Nat → Int)
    (step : ∀ n, j (n+1)=j n ∨ j (n+1)=j n-1) :
    ∀ n t, j (n+t) ≤ j n := by
  intro n t
  induction t with
  | zero => simp
  | succ t ih =>
    have h := step (n+t)
    rw [show n+(t+1)=n+t+1 by omega]
    omega

theorem off_must_drop (r : Nat → Nat) (j : Nat → Int) (a : Int → Prop) (neg : Nat → Prop)
    (same : ∀ n, ¬ neg (r n+1) → j (n+1)=j n)
    (drop : ∀ n, neg (r n+1) → j (n+1)=j n-1)
    (off : ∀ n, ¬ a (j (n+1)) → r (n+1)=r n+1 ∧ neg (r n) ∧ neg (r n+1))
    (n : Nat) (h : ¬ a (j n)) : j (n+1)=j n-1 := by
  by_cases hn : neg (r n+1)
  · exact drop n hn
  have eq := same n hn
  exact False.elim (hn ((off n (by rw [eq]; exact h)).2.2))

/-- An entire constant label tail would sample one fixed absolute parity
of the sign word. Cofinal negative signs of both parities forbid it. -/
theorem some_drop (r : Nat → Nat) (j : Nat → Int) (a : Int → Prop) (neg : Nat → Prop)
    (same : ∀ n, ¬ neg (r n+1) → j (n+1)=j n)
    (drop : ∀ n, neg (r n+1) → j (n+1)=j n-1)
    (off : ∀ n, ¬ a (j (n+1)) → r (n+1)=r n+1 ∧ neg (r n) ∧ neg (r n+1))
    (on : ∀ n, a (j (n+1)) → r (n+1)=r n+2)
    (bothNeg : ∀ x, ∃ t, neg (x+2*t)) (n : Nat) :
    ∃ t, j (n+t) < j n := by
  classical
  have step (k : Nat) : j (k+1)=j k ∨ j (k+1)=j k-1 := by
    by_cases h : neg (r k+1)
    · exact Or.inr (drop k h)
    exact Or.inl (same k h)
  by_cases h0 : ∃ t, j (n+t)<j n
  · exact h0
  exfalso
  have h := h0
  have flat (t : Nat) : j (n+t)=j n := by
    have up := nonincrease j step n t
    by_cases ne : j (n+t)=j n
    · exact ne
    exact False.elim (h ⟨t,by omega⟩)
  have chosen : a (j n) := by
    by_cases un : a (j n)
    · exact un
    have e := off_must_drop r j a neg same drop off n un
    exact False.elim (h ⟨1,by omega⟩)
  have walk (t : Nat) : r (n+t)=r n+2*t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show n+(t+1)=n+t+1 by omega,
          on (n+t) (by rw [show n+t+1=n+(t+1) by omega,flat]; exact chosen),ih]
      omega
  obtain ⟨t,hn⟩ := bothNeg (r n+1)
  have dd := drop (n+t) (by rwa [walk,show r n+2*t+1=r n+1+2*t by omega])
  have e := flat (t+1)
  rw [show n+(t+1)=n+t+1 by omega,dd,flat] at e
  omega

theorem escape (j : Nat → Int) (lower : ∀ n, ∃ t, j (n+t)<j n) :
    ∀ k : Nat, ∃ n, j n≤j 0-(k:Int) := by
  intro k
  induction k with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨t,ht⟩ := lower n
    exact ⟨n+t,by omega⟩

theorem enter (j : Nat → Int) (top : Int)
    (step : ∀ n, j (n+1)=j n ∨ j (n+1)=j n-1)
    (hi : top<j 0) (low : ∃ n, j n≤top) :
    ∃ n, j n=top+1 ∧ j (n+1)=top := by
  obtain ⟨N,lo⟩ := low
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases a : j N≤top
    · exact ih a
    have st := step N
    exact ⟨N,by omega,by omega⟩

/-- Traverse every label of a forbidden consecutive block. Each of its
g entries must be reached by a physical +1 negative-negative step. -/
theorem block_forces_run (r : Nat → Nat) (j : Nat → Int) (a : Int → Prop) (neg : Nat → Prop)
    (same : ∀ n, ¬ neg (r n+1) → j (n+1)=j n)
    (drop : ∀ n, neg (r n+1) → j (n+1)=j n-1)
    (off : ∀ n, ¬ a (j (n+1)) → r (n+1)=r n+1 ∧ neg (r n) ∧ neg (r n+1))
    (top : Int) (g n : Nat) (hg : 0<g) (entry : j (n+1)=top)
    (block : ∀ i<g, ¬ a (top-(i:Int))) :
    ∀ i≤g, neg (r n+i) := by
  have first := off n (by rw [entry]; simpa using block 0 hg)
  have trace : ∀ i<g,
      j (n+i+1)=top-(i:Int) ∧ r (n+i+1)=r n+i+1 ∧ neg (r (n+i+1)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have p : neg (r (n+1)) := by rw [first.1]; exact first.2.2
      simpa using And.intro entry (And.intro first.1 p)
    | succ i ih =>
      intro hi
      obtain ⟨jj,rr,nn⟩ := ih (by omega)
      have inactive : ¬ a (j (n+i+1)) := by rw [jj]; exact block i (by omega)
      have next := off_must_drop r j a neg same drop off (n+i+1) inactive
      have eql : j (n+i+1+1)=top-(i.succ:Int) := by rw [next,jj]; omega
      have ss := off (n+i+1) (by rw [eql]; exact block (i+1) hi)
      rw [show n+i.succ+1=n+i+1+1 by omega]
      exact ⟨eql,by omega,by rw [ss.1]; exact ss.2.2⟩
  intro i hi
  cases i with
  | zero => simpa using first.2.1
  | succ i =>
    obtain ⟨_,e,h⟩ := trace i (by omega)
    rw [e] at h
    exact h

theorem forbidden_gap_contradiction
    (r : Nat → Nat) (j : Nat → Int) (a : Int → Prop) (neg : Nat → Prop)
    (same : ∀ n, ¬ neg (r n+1) → j (n+1)=j n)
    (drop : ∀ n, neg (r n+1) → j (n+1)=j n-1)
    (off : ∀ n, ¬ a (j (n+1)) → r (n+1)=r n+1 ∧ neg (r n) ∧ neg (r n+1))
    (on : ∀ n, a (j (n+1)) → r (n+1)=r n+2)
    (bothNeg : ∀ x, ∃ t, neg (x+2*t))
    (g : Nat) (hg : 0<g) (top : Int) (hi : top<j 0)
    (block : ∀ i<g, ¬ a (top-(i:Int)))
    (runBound : ∀ x, ¬ (∀ i≤g, neg (x+i))) : False := by
  classical
  have st (n : Nat) : j (n+1)=j n ∨ j (n+1)=j n-1 := by
    by_cases h : neg (r n+1)
    · exact Or.inr (drop n h)
    exact Or.inl (same n h)
  have ex := escape j (some_drop r j a neg same drop off on bothNeg) (Int.toNat (j 0-top))
  obtain ⟨n,hn⟩ := ex
  obtain ⟨v,_,e⟩ := enter j top st hi ⟨n,by omega⟩
  exact runBound (r v) (block_forces_run r j a neg same drop off top g v hg e block)

end WiderTransportGap

#print axioms WiderTransportGap.off_must_drop
#print axioms WiderTransportGap.some_drop
#print axioms WiderTransportGap.escape
#print axioms WiderTransportGap.enter
#print axioms WiderTransportGap.block_forces_run
#print axioms WiderTransportGap.forbidden_gap_contradiction
