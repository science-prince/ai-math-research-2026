import V807LowProjection
namespace A023393LowProjection
open Set A023393CoarseCycles A023393CoarseFlat A023393RealCirculation A023393LiteralRealGateBridge

noncomputable section

structure Row where
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat
  aMed : Nat
  bMed : Nat
  lows : Nat
  aCut : Nat
  bCut : Nat
  aNear : Nat
  bNear : Nat
  aHigh : Nat
  bHigh : Nat

def region (R : Row) (m : Nat→ℝ) : Prop :=
  m 0∈Icc (R.aLo:ℝ) (R.aHi:ℝ) ∧ m 1∈Icc (R.bLo:ℝ) (R.bHi:ℝ)

def aGate (R : Row) : Bound := ⟨R.aLo,R.aHi,3195,R.aMed⟩
def bGate (R : Row) : Bound := ⟨R.bLo,R.bHi,3195,R.bMed⟩
def pairGate (R : Row) : Bound := ⟨R.aLo,min R.aHi R.bHi,R.bHi,R.lows⟩
def nearAGate (R : Row) : Bound := ⟨R.aLo,R.aHi,R.aCut,R.aNear⟩
def nearBGate (R : Row) : Bound := ⟨R.bLo,R.bHi,R.bCut,R.bNear⟩
def highAGate (R : Row) : Bound := ⟨R.aCut,3195,3796,R.aHigh⟩
def highBGate (R : Row) : Bound := ⟨R.bCut,3195,3796,R.bHigh⟩

def Ready (R : Row) : Prop :=
  boundOK (aGate R)=true ∧ boundOK (bGate R)=true ∧ boundOK (pairGate R)=true ∧
  boundOK (nearAGate R)=true ∧ boundOK (nearBGate R)=true ∧
  boundOK (highAGate R)=true ∧ boundOK (highBGate R)=true

instance (R : Row) : Decidable (Ready R) := by unfold Ready; infer_instance

abbrev Middle (i : Nat) : Prop := 2 ≤ i ∧ i < 6

theorem a_before_med {m θ : Nat→ℝ} (P : Projection m θ) {i : Nat} (I : Middle i) : m 0≤m i := by
  exact P.lowOrder.trans (P.lowHi.trans ((by norm_num : (1960:ℝ)≤2000).trans (P.medial i I.1 I.2).1))

theorem b_before_med {m θ : Nat→ℝ} (P : Projection m θ) {i : Nat} (I : Middle i) : m 1≤m i := by
  exact P.lowHi.trans ((by norm_num : (1960:ℝ)≤2000).trans (P.medial i I.1 I.2).1)

theorem low_angle {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) (B : region R m) : (R.lows:ℝ)*oneTick≤angle (radius m 0) (radius m 1) := by
  have U : m 0≤(min R.aHi R.bHi:Nat) := by
    rw [Nat.cast_min]
    exact le_min B.1.2 (P.lowOrder.trans B.2.2)
  exact scaled_angle ⟨B.1.1,U⟩ P.lowOrder B.2.2 H.2.2.1

theorem small_medium {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) (B : region R m) {i : Nat} (I : Middle i) :
    (R.aMed:ℝ)*oneTick≤angle (radius m 0) (radius m i) := by
  exact scaled_angle B.1 (a_before_med P I) (P.medial i I.1 I.2).2 H.1

theorem large_medium {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) (B : region R m) {i : Nat} (I : Middle i) :
    (R.bMed:ℝ)*oneTick≤angle (radius m 1) (radius m i) := by
  exact scaled_angle B.2 (b_before_med P I) (P.medial i I.1 I.2).2 H.2.1

theorem if_near_smaller {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) (B : region R m) {i : Nat} (I : Middle i) (U : m i≤(R.aCut:ℝ)) :
    (R.aNear:ℝ)*oneTick≤angle (radius m 0) (radius m i) := by
  exact scaled_angle B.1 (a_before_med P I) U H.2.2.2.1

theorem if_near_larger {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) (B : region R m) {i : Nat} (I : Middle i) (U : m i≤(R.bCut:ℝ)) :
    (R.bNear:ℝ)*oneTick≤angle (radius m 1) (radius m i) := by
  exact scaled_angle B.2 (b_before_med P I) U H.2.2.2.2.1

theorem refined_a_high {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) {i : Nat} (I : Middle i) (V : (R.aCut:ℝ)≤m i) :
    (R.aHigh:ℝ)*oneTick≤angle (radius m i) (radius m 6) := by
  exact scaled_angle ⟨V,(P.medial i I.1 I.2).2⟩ (P.highOrder i I.1 I.2) P.highHi H.2.2.2.2.2.1

theorem refined_b_high {m θ : Nat→ℝ} (P : Projection m θ) {R : Row}
    (H : Ready R) {i : Nat} (I : Middle i) (V : (R.bCut:ℝ)≤m i) :
    (R.bHigh:ℝ)*oneTick≤angle (radius m i) (radius m 6) := by
  exact scaled_angle ⟨V,(P.medial i I.1 I.2).2⟩ (P.highOrder i I.1 I.2) P.highHi H.2.2.2.2.2.2

theorem low_radius_square {m θ : Nat→ℝ} (P : Projection m θ) :
    4000000≤(m 0)^2+(m 1)^2 := by
  have ⟨A,B⟩ := P.sep 0 1 (by decide) (by decide) (by decide)
  unfold chord radius at A B
  nlinarith only [A,B]

theorem larger_ge_1414 {m θ : Nat→ℝ} (P : Projection m θ) : (1414:ℝ)≤m 1 := by
  by_contra! T
  have E := (sq_le_sq₀ (P.positive 0).le (P.positive 1).le).2 P.lowOrder
  have F := (sq_lt_sq₀ (P.positive 1).le (by norm_num : (0:ℝ)≤1414)).2 T
  norm_num at F
  linarith only [E,F,low_radius_square P]

theorem smaller_ge_1263_when_larger_le_1550 {m θ : Nat→ℝ} (P : Projection m θ) (H : m 1≤1550) :
    (1263:ℝ)≤m 0 := by
  by_contra! h
  have E := (sq_lt_sq₀ (P.positive 0).le (by norm_num : (0:ℝ)≤1263)).2 h
  have F := (sq_le_sq₀ (P.positive 1).le (by norm_num : (0:ℝ)≤1550)).2 H
  norm_num at E F
  linarith only [E,F,low_radius_square P]

end
end A023393LowProjection
#print axioms A023393LowProjection.if_near_smaller
#print axioms A023393LowProjection.refined_b_high
#print axioms A023393LowProjection.larger_ge_1414
#print axioms A023393LowProjection.smaller_ge_1263_when_larger_le_1550
