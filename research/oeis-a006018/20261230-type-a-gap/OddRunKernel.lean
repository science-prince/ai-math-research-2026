import Lean

namespace WiderOddRun

def parityBefore (f : Nat → Prop) (cut : Nat) : Nat → Prop
  | 0 => False
  | n+1 => cut≤n ∧ f n ∧ ¬parityBefore f cut n

theorem parity_succ (f : Nat → Prop) (B z : Nat) (h : B≤z) :
    parityBefore f B (z+1) ↔ f z ∧ ¬parityBefore f B z := by
  simp [parityBefore,h]

theorem at_cut (f : Nat → Prop) (B : Nat) : ¬parityBefore f B B := by
  cases B with
  | zero => exact id
  | succ k =>
    intro h
    exact (by omega : ¬k+1≤k) h.1

theorem sign_walk (f : Nat → Prop) (B P : Nat)
    (period : ∀ x≥B, f (x+P)↔f x) (y : Nat) (hy : B≤y)
    (n : Nat) : f (y+P*n) ↔ f y := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period _ (by omega),ih]

/-- A word with two consecutive positive signs and period 2m cannot
vanish along any full tail of one absolute parity. -/
theorem visit_each_parity (f : Nat → Prop) (B m y : Nat) (hm : 0<m) (hy : B≤y)
    (period : ∀ x≥B, f (x+2*m)↔f x)
    (fy : f y) (fy1 : f (y+1)) (x : Nat) :
    ∃ t : Nat, f (x+2*t) := by
  let r := if x%2=y%2 then y else y+1
  have fr : f r := by unfold r; split <;> assumption
  have hr : B≤r := by unfold r; split <;> omega
  have same : x%2=r%2 := by unfold r; split <;> omega
  let z := r+(2*m)*x
  have fz : f z := (sign_walk f B (2*m) period r hr x).mpr fr
  have ge : x≤z := by
    have t := Nat.mul_le_mul_right x (by omega : 1≤2*m)
    simp only [Nat.one_mul] at t
    unfold z
    omega
  have oddEq : z%2=x%2 := by
    unfold z
    rw [Nat.mul_assoc]
    omega
  have e : z=x+2*((z-x)/2) := by omega
  exact ⟨(z-x)/2,by rwa [← e]⟩

/-- Generic sign tiling extracted by the oriented-skip rank method.
Neither an odd nor an even half-period is needed for this conclusion. -/
theorem end_of_positive_run (f A : Nat → Prop) (B z : Nat) (start : A B)
    (tiles : ∀ x≥B, A x →
      (A (x+1) ∧ ¬ f x ∧ ¬ f (x+1)) ∨
      (A (x+2) ∧ ((f x ∨ f (x+2)) → (f (x+1) ↔ f x ∧ f (x+2)))))
    (hz : B≤z) (sz : f z) (nz : ¬ f (z+1)) : ¬ parityBefore f B z := by
  suffices ∀ n x : Nat, B≤x → A x → x≤z → z≤x+n →
      (f x → ¬parityBefore f B x) → ¬parityBefore f B z from
    this z B (by omega) start hz (by omega) (fun _ => at_cut f B)
  intro n
  induction n with
  | zero =>
    intro x _ _ a c h
    have e : x=z := by omega
    exact e ▸ h (e.symm ▸ sz)
  | succ n ih =>
    intro x hx ax xz bd anchor
    by_cases ez : x=z
    · subst z; exact anchor sz
    rcases tiles x hx ax with ⟨ax1,_,n1⟩ | ⟨ax2,tile⟩
    · apply ih (x+1) (by omega) ax1 (by omega) (by omega)
      intro h
      exact False.elim (n1 h)
    by_cases e : z=x+1
    · subst z
      intro hp
      have h := ((parity_succ f B x hx).mp hp).1
      exact nz ((tile (Or.inl h)).mp sz).2
    apply ih (x+2) (by omega) ax2 (by omega) (by omega)
    intro h2 bad
    obtain ⟨mid,np⟩ := (parity_succ f B (x+1) (by omega)).mp bad
    have h0 := ((tile (Or.inr h2)).mp mid).1
    exact np ((parity_succ f B x hx).mpr ⟨h0,anchor h0⟩)

theorem pairs_clear (f : Nat → Prop) (B s n : Nat) (hs : B≤s)
    (zero : ¬parityBefore f B s)
    (positive : ∀ i<2*n, f (s+i)) :
    ¬parityBefore f B (s+2*n) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    have p0 := ih (fun i hi => positive i (by omega))
    have sa : f (s+2*n) := positive _ (by omega)
    have pa := (parity_succ f B (s+2*n) (by omega)).mpr ⟨sa,p0⟩
    rw [show s+2*(n+1)=(s+2*n+1)+1 by omega,parity_succ f B _ (by omega)]
    intro t
    exact t.2 pa

/-- A positive run of even length at a late cut contradicts the
indefinite skip tiles.  This does not assume an even m. -/
theorem even_run_forbids_tiles
    (f A : Nat → Prop) (B s r : Nat) (start : A B)
    (tiles : ∀ x≥B, A x →
      (A (x+1) ∧ ¬f x ∧ ¬f (x+1)) ∨
      (A (x+2) ∧ ((f x ∨ f (x+2)) → (f (x+1) ↔ f x ∧ f (x+2)))))
    (hs : B<s) (before : ¬f (s-1))
    (positive : ∀ i<2*r+2, f (s+i))
    (after : ¬f (s+2*r+2)) : False := by
  have empty : ¬parityBefore f B s := by
    rw [show s=s-1+1 by omega,parity_succ f B _ (by omega)]
    intro p
    exact before p.1
  have np := pairs_clear f B s r (by omega) empty (fun i hi => positive _ (by omega))
  have e : f (s+2*r) := positive _ (by omega)
  have ep : parityBefore f B (s+2*r+1) :=
    (parity_succ f B _ (by omega)).mpr ⟨e,np⟩
  have ez : f (s+2*r+1) := by
    simpa only [Nat.add_assoc] using positive (2*r+1) (by omega)
  exact end_of_positive_run f A B _ start tiles (by omega) ez after ep

end WiderOddRun

#print axioms WiderOddRun.visit_each_parity
#print axioms WiderOddRun.end_of_positive_run
#print axioms WiderOddRun.pairs_clear
#print axioms WiderOddRun.even_run_forbids_tiles
