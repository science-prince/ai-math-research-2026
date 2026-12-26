import Lean
namespace NarrowLagTwo

def xorB (a b : Bool) : Bool := a != b

def uniqueEast (l r oldE oldN : Bool) : Bool :=
  l && !r && !(xorB oldE oldN)

def uniqueNorth (l r oldE oldN : Bool) : Bool :=
  r && !l && !(xorB oldE oldN)

def uniqueNE (l r oldE oldN : Bool) : Bool :=
  !l && !r && (xorB oldE oldN)

theorem companion : ∀ a b c d e oldE oldN : Bool,
    xorB b c = false → xorB c d = false →
    (oldE = true → a = true ∧ b = false ∧ c = false) →
    (oldN = true → e = true ∧ c = false ∧ d = false) →
    let l := xorB a b
    let r := xorB d e
    (oldE = true → l = true) ∧
    (oldN = true → r = true) ∧
    uniqueNE l r oldE oldN = false ∧
    uniqueEast l r oldE oldN = (l && !r && !oldE) ∧
    uniqueNorth l r oldE oldN = (r && !l && !oldN) := by decide +kernel

def pulse (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | q+1 => f (q+1) && !pulse f q

theorem pulseBoundary (f : Nat → Bool)
    (flat : ∀ q, f (4*q+1) = f (4*q+2) ∧ f (4*q+1) = f (4*q+3))
    (inclusion : ∀ q, f (4*q+1) = true → f (4*q) = true) :
    ∀ q : Nat, pulse f (4*q) = f (4*q) := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih =>
    have a := (flat q).1
    have b := (flat q).2
    rw [show 4*(q+1) = (4*q+3)+1 by omega]
    have endZero : pulse f (4*q+3) = false := by
      simp only [pulse, ih, ← a, ← b]
      generalize h0 : f (4*q) = x
      generalize h1 : f (4*q+1) = y
      cases y <;> simp
      have xtrue : x = true := h0.symm.trans (inclusion q h1)
      simp [xtrue]
    rw [pulse, endZero]
    simp

def disj (i m : Nat) : Bool := (i &&& m) == 0

theorem disjBlock (u m x y : Nat) (hx : x < 4) (hy : y < 4) :
    disj (4*u+x) (4*m+y) = (disj u m && disj x y) := by
  have dvd := Nat.and_div_two_pow (a := 4*u+x) (b := 4*m+y) (n := 2)
  have mod := Nat.and_mod_two_pow (a := 4*u+x) (b := 4*m+y) (n := 2)
  change ((4*u+x) &&& (4*m+y))/4 = ((4*u+x)/4 &&& (4*m+y)/4) at dvd
  change ((4*u+x) &&& (4*m+y))%4 = ((4*u+x)%4 &&& (4*m+y)%4) at mod
  rw [show (4*u+x)/4=u by omega, show (4*m+y)/4=m by omega] at dvd
  rw [show (4*u+x)%4=x by omega, show (4*m+y)%4=y by omega] at mod
  rw [Bool.eq_iff_iff]
  simp only [disj, Bool.and_eq_true, beq_iff_eq]
  omega

def rawEast (m i : Nat) : Bool :=
    disj i m && !disj (i+1) (m-1) && !disj (i+2) (m-2) && !disj (i+3) (m-3)


theorem rawBlock0 (m u : Nat) :
    rawEast (4*(m+1)) (4*u+0) = disj u (m+1) := by
  unfold rawEast
  have low : disj (4*u+0) (4*(m+1)) = (disj u (m+1) && disj 0 0) := disjBlock u (m+1) 0 0 (by decide) (by decide)
  rw [low,
    show 4*(m+1)-1 = 4*m+3 by omega,
    show 4*u+0+1 = 4*u+1 by omega,
    disjBlock u m 1 3 (by decide) (by decide),
    show 4*(m+1)-2 = 4*m+2 by omega,
    show 4*u+0+2 = 4*u+2 by omega,
    disjBlock u m 2 2 (by decide) (by decide),
    show 4*(m+1)-3 = 4*m+1 by omega,
    show 4*u+0+3 = 4*u+3 by omega,
    disjBlock u m 3 1 (by decide) (by decide)]
  simp [disj]

theorem rawBlock1 (m u : Nat) :
    rawEast (4*(m+1)) (4*u+1) = (disj u (m+1) && !disj (u+1) m) := by
  unfold rawEast
  have low : disj (4*u+1) (4*(m+1)) = (disj u (m+1) && disj 1 0) := disjBlock u (m+1) 1 0 (by decide) (by decide)
  rw [low,
    show 4*(m+1)-1 = 4*m+3 by omega,
    show 4*u+1+1 = 4*u+2 by omega,
    disjBlock u m 2 3 (by decide) (by decide),
    show 4*(m+1)-2 = 4*m+2 by omega,
    show 4*u+1+2 = 4*u+3 by omega,
    disjBlock u m 3 2 (by decide) (by decide),
    show 4*(m+1)-3 = 4*m+1 by omega,
    show 4*u+1+3 = 4*(u+1)+0 by omega,
    disjBlock (u+1) m 0 1 (by decide) (by decide)]
  simp [disj]

theorem rawBlock2 (m u : Nat) :
    rawEast (4*(m+1)) (4*u+2) = (disj u (m+1) && !disj (u+1) m) := by
  unfold rawEast
  have low : disj (4*u+2) (4*(m+1)) = (disj u (m+1) && disj 2 0) := disjBlock u (m+1) 2 0 (by decide) (by decide)
  rw [low,
    show 4*(m+1)-1 = 4*m+3 by omega,
    show 4*u+2+1 = 4*u+3 by omega,
    disjBlock u m 3 3 (by decide) (by decide),
    show 4*(m+1)-2 = 4*m+2 by omega,
    show 4*u+2+2 = 4*(u+1)+0 by omega,
    disjBlock (u+1) m 0 2 (by decide) (by decide),
    show 4*(m+1)-3 = 4*m+1 by omega,
    show 4*u+2+3 = 4*(u+1)+1 by omega,
    disjBlock (u+1) m 1 1 (by decide) (by decide)]
  simp [disj]

theorem rawBlock3 (m u : Nat) :
    rawEast (4*(m+1)) (4*u+3) = (disj u (m+1) && !disj (u+1) m) := by
  unfold rawEast
  have low : disj (4*u+3) (4*(m+1)) = (disj u (m+1) && disj 3 0) := disjBlock u (m+1) 3 0 (by decide) (by decide)
  rw [low,
    show 4*(m+1)-1 = 4*m+3 by omega,
    show 4*u+3+1 = 4*(u+1)+0 by omega,
    disjBlock (u+1) m 0 3 (by decide) (by decide),
    show 4*(m+1)-2 = 4*m+2 by omega,
    show 4*u+3+2 = 4*(u+1)+1 by omega,
    disjBlock (u+1) m 1 2 (by decide) (by decide),
    show 4*(m+1)-3 = 4*m+1 by omega,
    show 4*u+3+3 = 4*(u+1)+2 by omega,
    disjBlock (u+1) m 2 1 (by decide) (by decide)]
  simp [disj]
theorem eastBlockStart (m u : Nat) :
    pulse (rawEast (4*(m+1))) (4*u) = disj u (m+1) := by
  rw [pulseBoundary]
  · simpa using rawBlock0 m u
  · intro q
    rw [rawBlock1, rawBlock2, rawBlock3]
    exact ⟨rfl,rfl⟩
  · intro q h
    rw [rawBlock1, Bool.and_eq_true] at h
    rw [show rawEast (4 * (m + 1)) (4*q) = disj q (m+1) from rawBlock0 m q]
    exact h.1

#print axioms companion
#print axioms pulseBoundary
#print axioms disjBlock
#print axioms eastBlockStart

theorem eastBlockRest (m u : Nat) :
    pulse (rawEast (4*(m+1))) (4*u+1) = false ∧
    pulse (rawEast (4*(m+1))) (4*u+2) =
      (disj u (m+1) && !disj (u+1) m) ∧
    pulse (rawEast (4*(m+1))) (4*u+3) = false := by
  simp only [pulse, eastBlockStart, rawBlock1, rawBlock2, rawBlock3]
  generalize disj u (m+1) = A
  generalize disj (u+1) m = B
  cases A <;> cases B <;> decide

theorem disjBlockTwo (u m x y : Nat) (hx : x < 2) (hy : y < 2) :
    disj (2*u+x) (2*m+y) = (disj u m && disj x y) := by
  have dvd := Nat.and_div_two_pow (a := 2*u+x) (b := 2*m+y) (n := 1)
  have mod := Nat.and_mod_two_pow (a := 2*u+x) (b := 2*m+y) (n := 1)
  change ((2*u+x) &&& (2*m+y))/2 = ((2*u+x)/2 &&& (2*m+y)/2) at dvd
  change ((2*u+x) &&& (2*m+y))%2 = ((2*u+x)%2 &&& (2*m+y)%2) at mod
  rw [show (2*u+x)/2=u by omega, show (2*m+y)/2=m by omega] at dvd
  rw [show (2*u+x)%2=x by omega, show (2*m+y)%2=y by omega] at mod
  rw [Bool.eq_iff_iff]
  simp only [disj, Bool.and_eq_true, beq_iff_eq]
  omega

theorem rawOdd (m i : Nat) : rawEast (2*m+1) i = false := by
  have w : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases w with h | h <;> unfold rawEast
  · let u := i / 2
    have eq : i=2*u+0 := by unfold u; omega
    have a := disjBlockTwo u m 0 1 (by decide) (by decide)
    have b := disjBlockTwo u m 1 0 (by decide) (by decide)
    rw [eq,a,show 2*m+1-1=2*m by omega]
    change (disj u m && disj 0 1 && !disj (2*u+1) (2*m+0) && _ && _) = false
    rw [b]
    cases disj u m <;> simp [disj]
  · let u := i / 2
    have eq : i=2*u+1 := by unfold u; omega
    rw [eq, disjBlockTwo u m 1 1 (by decide) (by decide)]
    simp [disj]

theorem rawTwoModFour (m i : Nat) : rawEast (4*m+2) i = false := by
  have w : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  let u := i / 4
  rcases w with h|h|h|h
  all_goals
    unfold rawEast
  · rw [show i=4*u+0 by unfold u; omega, disjBlock u m 0 2 (by decide) (by decide),
        show 4*m+2-2=4*m+0 by omega]
    change (disj u m && disj 0 2 && _ && !disj (4*u+2) (4*m+0) && _) = false
    rw [disjBlock u m 2 0 (by decide) (by decide)]
    cases disj u m <;> simp [disj]
  · rw [show i=4*u+1 by unfold u; omega, disjBlock u m 1 2 (by decide) (by decide),
        show 4*m+2-2=4*m+0 by omega]
    change (disj u m && disj 1 2 && _ && !disj (4*u+3) (4*m+0) && _) = false
    rw [disjBlock u m 3 0 (by decide) (by decide)]
    cases disj u m <;> simp [disj]
  · rw [show i=4*u+2 by unfold u; omega, disjBlock u m 2 2 (by decide) (by decide)]
    simp [disj]
  · rw [show i=4*u+3 by unfold u; omega, disjBlock u m 3 2 (by decide) (by decide)]
    simp [disj]

theorem rawOffMultiple (m i : Nat) (h : m%4 ≠ 0) : rawEast m i = false := by
  rcases (show m % 2 = 1 ∨ m % 4 = 2 by omega) with a|a
  · rw [show m=2*(m/2)+1 by omega, rawOdd]
  · rw [show m=4*(m/4)+2 by omega, rawTwoModFour]

theorem eastOffMultiple (m i : Nat) (h : m%4 ≠ 0) :
    pulse (rawEast m) i = false := by
  cases i with
  | zero => exact rawOffMultiple m 0 h
  | succ i => rw [pulse, rawOffMultiple m (i+1) h]; rfl

#print axioms eastBlockRest
#print axioms rawOffMultiple
#print axioms eastOffMultiple

/-- A zero at the last entry of a period prevents any state carry. -/
theorem pulsePeriodic (f : Nat → Bool) (P : Nat) (hP : 0 < P)
    (fper : ∀ i, f (i+P) = f i) (fend : f (P-1) = false) :
    ∀ i, pulse f (i+P) = pulse f i := by
  intro i
  induction i with
  | zero =>
    simp only [Nat.zero_add]
    have eh : P = (P-1)+1 := by omega
    conv => lhs; rw [eh, pulse]
    change (f ((P-1)+1) && !pulse f (P-1)) = f 0
    rw [show P-1+1=P by omega]
    have fP : f P = f 0 := by simpa using fper 0
    have pend : pulse f (P-1)=false := by
      cases h : P-1 with
      | zero =>
        change f 0=false
        rw [h] at fend
        exact fend
      | succ n =>
        rw [pulse, ← h, fend]
        rfl
    simp [fP,pend]
  | succ i ih =>
    rw [show i+1+P = (i+P)+1 by omega, pulse, pulse, ih]
    have eq := fper (i+1)
    rw [show i+1+P=(i+P)+1 by omega] at eq
    rw [eq]

#print axioms pulsePeriodic
end NarrowLagTwo
