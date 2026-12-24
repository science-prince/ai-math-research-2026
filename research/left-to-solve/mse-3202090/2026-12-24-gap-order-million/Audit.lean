import Init

namespace MSE3202090
set_option maxHeartbeats 500000

def spow (A C : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | i + 1 =>
    let (u, v) := spow A C i
    (A*u-C*v, u+A*v)

theorem smallPowStepInvariant (A C t u v : Int)
    (hA : 0 < A) (hC : 0 < C) (hlarge : 3600*C < A*A)
    (ht : 0 ≤ t) (ht' : t ≤ 58) (hu : 0 < u) (hv : 0 ≤ v)
    (h : A*v ≤ t*u) :
    0 < A*u-C*v ∧ 0 ≤ u+A*v ∧ A*(u+A*v) ≤ (t+2)*(A*u-C*v) := by
  have hc : 0 ≤ C := Int.le_of_lt hC
  have ha : 0 ≤ A := Int.le_of_lt hA
  have ht2 : 0 ≤ t+2 := by omega
  have ht2' : t+2 ≤ 60 := by omega
  have hu' : 0 ≤ u := Int.le_of_lt hu
  have h1 : t*C < A*A :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (by omega) hc) hlarge
  have hh1 := Int.mul_lt_mul_of_pos_right h1 hu
  have hh2 := Int.mul_le_mul_of_nonneg_left h hc
  have hreal' : A*(C*v) < A*(A*u) := by grind only
  have hreal : 0 < A*u-C*v := by
    have := Int.lt_of_mul_lt_mul_left hreal' ha
    omega
  have himag : 0 ≤ u+A*v := by
    have := Int.mul_nonneg ha hv
    omega
  have htprod1 : t*(t+2) ≤ 58*60 := Int.mul_le_mul ht' ht2' ht2 (by decide)
  have hcprod : t*(t+2)*C ≤ 3600*C :=
    Int.mul_le_mul_of_nonneg_right (by omega) hc
  have hcoef := Int.le_of_lt (Int.lt_of_le_of_lt hcprod hlarge)
  have hK : 0 ≤ A*A+(t+2)*C := by
    have := Int.mul_nonneg ha ha
    have := Int.mul_nonneg ht2 hc
    omega
  have hV := Int.mul_le_mul_of_nonneg_left h hK
  have hU := Int.mul_le_mul_of_nonneg_right hcoef hu'
  have hh : A*(A*(u+A*v)) ≤ A*((t+2)*(A*u-C*v)) := by
    grind only
  exact ⟨hreal, himag, Int.le_of_mul_le_mul_left hh hA⟩

theorem smallPowInvariant (A C : Int) (hA : 0 < A) (hC : 0 < C)
    (hlarge : 3600*C < A*A) (i : Nat) (hi : i ≤ 30) :
    let (u,v) := spow A C i
    0 < u ∧ 0 ≤ v ∧ A*v ≤ 2*(i : Int)*u := by
  induction i with
  | zero => simp [spow]
  | succ i ih =>
    have hip : i ≤ 30 := by omega
    have h := ih hip
    change 0 < (spow A C i).1 ∧ 0 ≤ (spow A C i).2 ∧
      A*(spow A C i).2 ≤ 2*(i : Int)*(spow A C i).1 at h
    have t := smallPowStepInvariant A C (2*(i : Int))
      (spow A C i).1 (spow A C i).2 hA hC hlarge (by omega) (by omega) h.1 h.2.1 h.2.2
    simpa only [spow, Int.natCast_succ, Int.mul_add, Int.mul_one] using t

theorem smallPowGrowth (A C : Int) (hA : 0 < A) (hC : 0 < C)
    (hlarge : 3600*C < A*A) (i : Nat) (hi : i ≤ 30) :
    (i : Int) ≤ (spow A C i).2 := by
  induction i with
  | zero => simp [spow]
  | succ i ih =>
    have hip : i ≤ 30 := by omega
    have h := smallPowInvariant A C hA hC hlarge i hip
    change 0 < (spow A C i).1 ∧ 0 ≤ (spow A C i).2 ∧
      A*(spow A C i).2 ≤ 2*(i : Int)*(spow A C i).1 at h
    have hl : (spow A C i).2 ≤ A*(spow A C i).2 := by
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) h.2.1
      simpa only [Int.one_mul] using this
    have hprev := ih hip
    simp only [spow, Int.natCast_succ]
    omega

theorem smallPowNoUnit (A C : Int) (hA : 0 < A) (hC : 0 < C)
    (hlarge : 3600*C < A*A) (i : Nat) (hi : i ≤ 30) (hj : 2 ≤ i) :
    (spow A C i).2 ≠ 1 ∧ (spow A C i).2 ≠ -1 := by
  have h := smallPowGrowth A C hA hC hlarge i hi
  omega

theorem smallPowHyp (p C u : Int) (hp : 61 ≤ p) (hc : 0 < C) (hcp : C < p)
    (h : u*u+C ≥ p*p*p) : 3600*C < u*u := by
  have h1 : 3601 ≤ p*p :=
    Int.le_trans (show 3601 ≤ 61*61 by decide) (Int.mul_le_mul hp hp (by decide) (by omega))
  have h2 : 3601*C < p*p*p := by
    have h3 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
    have h4 := Int.mul_lt_mul_of_pos_left hcp (Int.mul_pos (show 0 < p by omega) (show 0 < p by omega))
    exact Int.lt_of_le_of_lt h3 h4
  omega

#print axioms smallPowStepInvariant
#print axioms smallPowInvariant
#print axioms smallPowGrowth
#print axioms smallPowNoUnit
#print axioms smallPowHyp


def qmul (q : Int) (x y : Int × Int) : Int × Int :=
  (x.1*y.1-q*x.2*y.2, x.1*y.2+x.2*y.1+x.2*y.2)

def qnorm (q : Int) (z : Int × Int) : Int :=
  z.1*z.1+z.1*z.2+q*z.2*z.2

theorem qnormMul (q a b c d : Int) :
    qnorm q (qmul q (a,b) (c,d)) = qnorm q (a,b) * qnorm q (c,d) := by
  simp only [qnorm, qmul]
  grind only

theorem stripAlpha (q t b : Int) :
    qmul q (0,1) (b+t,-t) = (q*t,b) := by
  simp only [qmul]
  grind only

theorem stripBar (q a b t : Int) (h : a+b=q*t) :
    qmul q (1,-1) (-b,t) = (a,b) := by
  simp only [qmul]
  grind only

theorem splitNormCongruence (q a b : Int) :
    qnorm q (a,b) - a*(a+b) = q*b*b := by
  simp only [qnorm]
  grind only

theorem intSqPos (b : Int) (h : b ≠ 0) : 1 ≤ b*b := by
  by_cases hh : 1 ≤ b
  · have B := Int.mul_le_mul hh hh (by decide) (by omega)
    omega
  · have hn : 1 ≤ -b := by omega
    have B := Int.mul_le_mul hn hn (by decide) (by omega)
    have e : (-b)*(-b) = b*b := by grind only
    omega

theorem intSqNonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : a=0
  · simp [h]
  · have hh := intSqPos a h
    omega

theorem normOne (q a b : Int) (hq : 3 ≤ q) (h : qnorm q (a,b)=1) :
    b=0 ∧ (a=1 ∨ a= -1) := by
  have s : 4*qnorm q (a,b) = (2*a+b)*(2*a+b)+(4*q-1)*(b*b) := by
    simp only [qnorm]
    grind only
  have hb : b=0 := by
    by_cases hb : b=0
    · exact hb
    · have V := intSqPos b hb
      have S := intSqNonneg (2*a+b)
      have W : 11 ≤ (4*q-1)*(b*b) := by
        have := Int.mul_le_mul (show 11 ≤ 4*q-1 by omega) V (by decide) (by omega)
        omega
      omega
  subst b
  simp only [qnorm, Int.mul_zero, Int.add_zero] at h
  constructor
  · rfl
  · have h1 : (a-1)*(a+1)=0 := by grind only
    have h2 := Int.mul_eq_zero.mp h1
    omega

def upair (q : Int) : Nat → Int × Int
  | 0 => (0,1)
  | j+1 =>
    let (u,v) := upair q j
    (v,v-q*u)

def luc (q : Int) (j : Nat) : Int := (upair q j).1

def ipow (q : Int) : Nat → Int × Int
  | 0 => (1,0)
  | j+1 => qmul q (0,1) (ipow q j)

theorem lucAlpha (q : Int) (j : Nat) :
    ipow q (j+1) = (-q*luc q j, luc q (j+1)) := by
  induction j with
  | zero => simp [ipow, luc, upair, qmul]
  | succ j ih =>
    simp only [ipow] at ih ⊢
    change qmul q (0,1) (ipow q (j+1)) = _
    rw [show ipow q (j+1) = (-q*luc q j, luc q (j+1)) from ih]
    simp only [qmul, luc, upair]
    grind only

theorem lucLinearJet (q : Int) (j : Nat) :
    ∃ u v : Int, luc q (j+2)=1-q*(j : Int)+q*q*u ∧
      luc q (j+3)=1-q*((j : Int)+1)+q*q*v := by
  induction j with
  | zero =>
    refine ⟨0,0,?_⟩
    simp only [luc, upair, Int.natCast_zero]
    grind only
  | succ j ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    refine ⟨v, v+(j : Int)-q*u, ?_⟩
    have w : luc q (j+4) = luc q (j+3)-q*luc q (j+2) := rfl
    change luc q (j+3)=_ ∧ luc q (j+4)=_
    simp only [Int.natCast_succ]
    constructor
    · exact hv
    · rw [w, hu, hv]
      grind only

theorem lucDvd (q : Int) (j : Nat) (hq : 0 < q) (h : luc q (j+2)=1) : q ∣ (j : Int) := by
  obtain ⟨u,v,hu,hv⟩ := lucLinearJet q j
  have hf : q*(j : Int) = q*(q*u) := by grind only
  have hz : (j : Int) = q*u := by
    have hle : q*(j : Int) ≤ q*(q*u) := by omega
    have hge : q*(q*u) ≤ q*(j : Int) := by omega
    have W := Int.le_of_mul_le_mul_left hle hq
    have Z := Int.le_of_mul_le_mul_left hge hq
    omega
  exact ⟨u,hz⟩

def primeTrial (q : Nat) : Bool :=
    (List.range q).all fun d => decide (d < 2 ∨ q%d ≠ 0)

theorem finiteLucas (q m : Fin 31) :
    3≤q.val → 3≤m.val → q.val%2=1 → m.val%2=1 →
    (m.val-2)%q.val=0 → primeTrial q.val=true →
    luc (q.val : Int) m.val=1 →
    (q.val=3 ∧ m.val=5) ∨ (q.val=5 ∧ m.val=7) := by
  revert q m
  decide

theorem lucWitness3 : luc 3 5=1 ∧ 3*luc 3 4 = -15 ∧ (16: Int)^2-16 = 3^5-3 := by decide
theorem lucWitness5 : luc 5 7=1 ∧ 5*luc 5 6 = 280 ∧ (280: Int)^2-280 = 5^7-5 := by decide
theorem knownSolution : (13: Int)^3-13 = 3^7-3 := by decide

#print axioms qnormMul
#print axioms stripAlpha
#print axioms stripBar
#print axioms splitNormCongruence
#print axioms intSqPos
#print axioms intSqNonneg
#print axioms normOne
#print axioms lucAlpha
#print axioms lucLinearJet
#print axioms lucDvd
#print axioms finiteLucas
#print axioms lucWitness3
#print axioms lucWitness5
#print axioms knownSolution

end MSE3202090

