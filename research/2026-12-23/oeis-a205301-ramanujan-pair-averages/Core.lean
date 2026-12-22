import Lean

/- Exact abstract tail-minimum/threshold bridge and rational coefficient
   identities. No PNT, Stieltjes estimate, log integral, or Goldbach
   density claim is formalized in this core. -/
namespace RamanujanPairAverage

def IsTailMin (d f : Nat → Nat) : Prop :=
  ∀ n, (∀ m, n ≤ m → f n ≤ d m) ∧ ∃ m, n ≤ m ∧ f n = d m

theorem floorLeProfile {d f : Nat → Nat} (h : IsTailMin d f) (n : Nat) :
    f n ≤ d n :=
  (h n).1 n (Nat.le_refl _)

theorem floorMono {d f : Nat → Nat} (h : IsTailMin d f) {n k : Nat} (hn : n ≤ k) :
    f n ≤ f k := by
  obtain ⟨m, hm, he⟩ := (h k).2
  rw [he]
  exact (h n).1 m (Nat.le_trans hn hm)

theorem floorRecurrence {d f : Nat → Nat} (h : IsTailMin d f) (n : Nat) :
    f n = min (d n) (f (n+1)) := by
  have h₁ := floorLeProfile h n
  have h₂ := floorMono h (show n ≤ n+1 by omega)
  obtain ⟨m, hm, he⟩ := (h n).2
  by_cases hmn : m = n
  · subst m
    omega
  · have h₃ := (h (n+1)).1 m (by omega)
    omega

theorem riseTransfers {d f : Nat → Nat} (h : IsTailMin d f) (n : Nat)
    (hr : f n < f (n+1)) :
    d n < d (n+1) := by
  have h₁ := floorRecurrence h n
  have h₂ := floorLeProfile h (n+1)
  omega

theorem riseAtMostOne {d f : Nat → Nat} (h : IsTailMin d f) (n : Nat)
    (hb : d (n+1) ≤ d n+1) :
    f (n+1) ≤ f n+1 := by
  have h₁ := floorRecurrence h n
  have h₂ := floorLeProfile h (n+1)
  omega

def IsThreshold (d : Nat → Nat) (k n : Nat) : Prop :=
  (∀ m, n ≤ m → k ≤ d m) ∧ ∀ j, j < n → ∃ m, j ≤ m ∧ d m < k

theorem aboveThresholdIff {d f : Nat → Nat} (h : IsTailMin d f) (k n : Nat) :
    k ≤ f n ↔ ∀ m, n ≤ m → k ≤ d m := by
  constructor
  · intro hk m hm
    exact Nat.le_trans hk ((h n).1 m hm)
  · intro hk
    obtain ⟨m, hm, he⟩ := (h n).2
    rw [he]
    exact hk m hm

theorem thresholdJumpIff {d f : Nat → Nat} (h : IsTailMin d f) (k n : Nat) :
    IsThreshold d k (n+1) ↔ f n < k ∧ k ≤ f (n+1) := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨m, hm, ht⟩ := hb n (by omega)
    have h₁ := (h n).1 m hm
    exact ⟨by omega, (aboveThresholdIff h k (n+1)).2 ha⟩
  · rintro ⟨ha, hb⟩
    refine ⟨(aboveThresholdIff h k (n+1)).1 hb, ?_⟩
    intro j hj
    obtain ⟨m, hm, he⟩ := (h j).2
    have h₁ := floorMono h (show j ≤ n by omega)
    exact ⟨m, hm, by omega⟩

def halfProfile (c : Nat → Nat) (n : Nat) : Nat := c n - c (n/2)

theorem halfProfileRise {c : Nat → Nat}
    (hc : ∀ i j, i ≤ j → c i ≤ c j) (n : Nat)
    (hr : halfProfile c n < halfProfile c (n+1)) :
    c n < c (n+1) := by
  have h₁ := hc (n/2) ((n+1)/2) (by omega)
  unfold halfProfile at hr
  omega

theorem halfProfileBound {c : Nat → Nat}
    (hc : ∀ i j, i ≤ j → c i ≤ c j) (n : Nat)
    (hs : c (n+1) ≤ c n+1) :
    halfProfile c (n+1) ≤ halfProfile c n+1 := by
  have h₁ := hc (n/2) ((n+1)/2) (by omega)
  unfold halfProfile
  omega

theorem complementarySteps {c f : Nat → Nat}
    (hc : ∀ i j, i ≤ j → c i ≤ c j) (h : IsTailMin (halfProfile c) f)
    (n : Nat) (hs : c (n+1) ≤ c n+1) :
    (f (n+1)-f n) + ((c (n+1)-f (n+1)) -(c n-f n)) = c (n+1)-c n := by
  have h₁ := floorMono h (show n ≤ n+1 by omega)
  have hd := halfProfileBound hc n hs
  have h₂ := riseAtMostOne h n hd
  have h₃ := hc n (n+1) (by omega)
  have hn := floorLeProfile h n
  have hn₁ := floorLeProfile h (n+1)
  have hn₂ : f n ≤ c n := by
    unfold halfProfile at hn
    omega
  have hn₃ : f (n+1) ≤ c (n+1) := by
    unfold halfProfile at hn₁
    omega
  by_cases he : f (n+1) = f n
  · omega
  · have h₄ := halfProfileRise hc n (riseTransfers h n (by omega))
    omega

theorem cappedFutureMin {d : Nat → Nat} {n K j f : Nat}
    (hn : n ≤ K) (hj : n ≤ j ∧ j ≤ K ∧ d j = f)
    (hlocal : ∀ m, n ≤ m → m ≤ K → f ≤ d m)
    (hcap : ∀ m, K ≤ m → d K ≤ d m ∨ f ≤ d m) :
    (∀ m, n ≤ m → f ≤ d m) ∧ ∃ m, n ≤ m ∧ d m = f := by
  refine ⟨?_, ⟨j, hj.1, hj.2.2⟩⟩
  intro m hm
  by_cases hk : m ≤ K
  · exact hlocal m hm hk
  · rcases hcap m (by omega) with h | h
    · exact Nat.le_trans (hlocal K hn (Nat.le_refl _)) h
    · exact h

theorem finiteCapWithLevel {d : Nat → Nat} {n K j f L : Nat}
    (hj : n ≤ j ∧ j ≤ K ∧ d j = f)
    (hlocal : ∀ m, n ≤ m → m ≤ K → f ≤ d m)
    (hf : f ≤ L) (hremote : ∀ m, K ≤ m → L ≤ d m) :
    (∀ m, n ≤ m → f ≤ d m) ∧ ∃ m, n ≤ m ∧ d m = f := by
  exact cappedFutureMin (Nat.le_trans hj.1 hj.2.1) hj hlocal
    (fun m hm => Or.inr (Nat.le_trans hf (hremote m hm)))

theorem countedPairs (a b : Nat) (h : b ≤ a) :
    (2*a-b)+b = 2*a := by omega

inductive Tag where
  | ram
  | nonram

def score : List Tag → Rat
  | [] => 0
  | .ram :: w => score w-1
  | .nonram :: w => score w+1

def moments (ell : Rat) : List Tag → Rat × Rat
  | [] => (1,0)
  | .ram :: w =>
      let (a,b) := moments ell w
      (a/2, (b-ell*a)/2)
  | .nonram :: w =>
      let (a,b) := moments ell w
      (a/2, (b+ell*a)/2)

theorem momentMass (ell : Rat) (w : List Tag) :
    (moments ell w).1 = (1/2)^w.length := by
  induction w with
  | nil => simp [moments]
  | cons a w ih =>
    cases a <;> simp [moments, List.length_cons, Rat.pow_succ, ← ih] <;> grind

theorem momentSlope (ell : Rat) (w : List Tag) :
    (moments ell w).2 = (moments ell w).1 * ell * score w := by
  induction w with
  | nil => simp [moments, score]
  | cons a w ih =>
    cases a <;> simp [moments, score] <;> grind

theorem equalScore (ell : Rat) (w z : List Tag) (hl : w.length=z.length)
    (hs : score w = score z) :
    moments ell w = moments ell z := by
  apply Prod.ext
  · rw [momentMass, momentMass, hl]
  · rw [momentSlope, momentSlope, momentMass, momentMass, hl, hs]

theorem scoreTwo (ell : Rat) : moments ell [.ram,.nonram] = moments ell [.nonram,.ram] := by
  apply equalScore
  · rfl
  · simp [score] <;> grind

theorem pairOrientationNumerator (l r e : Rat) :
    l*(r-e)-r*(l-e) = e*(r-l) := by grind

theorem pairBiasWithReciprocals (l r e a b c d : Rat)
    (ha : l*a=1) (hb : r*b=1) (hc : (l-e)*c=1) (hd : (r-e)*d=1) :
    b*c-a*d = e*(r-l)*a*b*c*d := by
  calc
    b*c-a*d = (l*(r-e)-r*(l-e))*a*b*c*d := by grind
    _ = e*(r-l)*a*b*c*d := by rw [pairOrientationNumerator]

theorem pairBiasPositive {l r e a b c d : Rat}
    (ha : l*a=1) (hb : r*b=1) (hc : (l-e)*c=1) (hd : (r-e)*d=1)
    (he : 0<e) (hlr : l<r) (h₁ : 0<a) (h₂ : 0<b) (h₃ : 0<c) (h₄ : 0<d) :
    0 < b*c-a*d := by
  rw [pairBiasWithReciprocals l r e a b c d ha hb hc hd]
  have hsub : 0 < r-l := by grind
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos he hsub) h₁) h₂) h₃) h₄

theorem generalOrientationCoeff (a b A B u v : Rat) :
    (B-2*b*u+u*u)+(A-2*a*v+v*v)+(b-u)*(a-v) -
    ((A-2*a*u+u*u)+(B-2*b*v+v*v)+(a-u)*(b-v)) =
      (b-a)*(v-u) := by grind

theorem reciprocalOffsets (u v ell : Rat) :
    u+v+(u-ell)+(v-ell) = 2*(u+v-ell) := by grind

theorem firstTwoMixed (ell : Rat) :
    ell/2 * (2*ell+2*ell*ell)*2 = 2*ell*ell*(1+ell) := by grind

theorem shortRatioCoeff (ell : Rat) :
    (4*ell*ell*(1+ell)-2*ell*ell) = (2+4*ell)*ell*ell := by grind

#print axioms floorLeProfile
#print axioms floorMono
#print axioms floorRecurrence
#print axioms riseTransfers
#print axioms riseAtMostOne
#print axioms aboveThresholdIff
#print axioms thresholdJumpIff
#print axioms halfProfileRise
#print axioms halfProfileBound
#print axioms complementarySteps
#print axioms cappedFutureMin
#print axioms finiteCapWithLevel
#print axioms countedPairs
#print axioms momentMass
#print axioms momentSlope
#print axioms equalScore
#print axioms scoreTwo
#print axioms pairOrientationNumerator
#print axioms pairBiasWithReciprocals
#print axioms pairBiasPositive
#print axioms generalOrientationCoeff
#print axioms reciprocalOffsets
#print axioms firstTwoMixed
#print axioms shortRatioCoeff

end RamanujanPairAverage
