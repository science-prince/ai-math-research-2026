import V801CoarseCycles
import V795KinkCover
import Mathlib.Data.Nat.Sqrt

namespace A023393CoarseRefinement
open Set A023393LiteralCover A023393LiteralChartOrders A023393CoarseCycles
open A023393KinkCover (norm ordered_box_normalization)
noncomputable section

def shortFloor (u : Nat) : Nat := Nat.sqrt (4000000-u^2)

private theorem short_floor_sound {x y : ℝ} {u : Nat} (X : 0≤x) (Y : 0≤y)
    (U : y≤(u:ℝ)) (S : 4000000≤x^2+y^2) :
    (shortFloor u:ℝ)≤x := by
  by_cases H : u^2≤4000000
  · have L : (shortFloor u:ℝ)^2≤((4000000-u^2:Nat):ℝ) := by
      exact_mod_cast Nat.sqrt_le' (4000000-u^2)
    rw [Nat.cast_sub H,Nat.cast_pow,Nat.cast_ofNat] at L
    have T : y^2≤(u:ℝ)^2 := (sq_le_sq₀ Y (Nat.cast_nonneg u)).2 U
    have q : (shortFloor u:ℝ)^2≤x^2 := by linarith only [L,T,S]
    exact (sq_le_sq₀ (Nat.cast_nonneg (shortFloor u)) X).1 q
  · simp [shortFloor,Nat.sub_eq_zero_of_le (le_of_not_ge H),X]

def sharpen (B : RadiusBox) : RadiusBox :=
  let U := (norm B).hi
  ⟨fun i => if i=0 then max (B.lo i) (shortFloor (U 1))
     else if i=1 then max (B.lo i) (shortFloor (U 0)) else B.lo i, U⟩

def normalize (B : RadiusBox) : RadiusBox := norm (sharpen B)

theorem pose_box {B D C m θ} (P : Pose B C m θ) (h : InBox D (fun i=>m i.val)) :
    Pose D C m θ :=
  ⟨h,P.outer,P.positive,P.range,P.increasing,P.separated,P.innerSorted,P.outerSorted⟩

theorem normalized_pose {B C m θ} (P : Pose B C m θ) : Pose (normalize B) C m θ := by
  apply pose_box P
  have M : Monotone (fun i:Fin 7=>m i.val) := fun _ _ H=>P.increasing H
  have A := ordered_box_normalization P.box M
  have S := low_pair_square P
  have X := short_floor_sound (P.positive 0).le (P.positive 1).le (A 1).2 S
  have V := short_floor_sound (P.positive 1).le (P.positive 0).le (A 0).2 (by linarith only [S])
  apply ordered_box_normalization _ M
  intro i
  constructor
  · by_cases h : i=0
    · subst i
      change ((max (B.lo 0) (shortFloor ((norm B).hi 1)):Nat):ℝ)≤m 0
      rw [Nat.cast_max]
      exact max_le (P.box 0).1 X
    · by_cases q : i=1
      · subst i
        change ((max (B.lo 1) (shortFloor ((norm B).hi 0)):Nat):ℝ)≤m 1
        rw [Nat.cast_max]
        exact max_le (P.box 1).1 V
      · simpa only [sharpen,if_neg h,if_neg q] using (P.box i).1
  · exact (A i).2

theorem closed_pose_split {B C m θ} (P : Pose B C m θ) (i : Fin 7) (k : Nat) :
    Pose (leftBox B i k) C m θ ∨ Pose (rightBox B i k) C m θ :=
  (split_complete B i k P.box).imp (pose_box P) (pose_box P)

theorem bad_coordinate {B C m θ} (P : Pose B C m θ) {i : Fin 7} (H : B.hi i<B.lo i) :
    False := by
  have t : (B.hi i:ℝ)<(B.lo i:ℝ) := by exact_mod_cast H
  exact (not_lt_of_ge ((P.box i).1.trans (P.box i).2)) t

structure Cell where
  box : RadiusBox
  chart : ChartPair

def chartEqual (C E : ChartPair) : Bool :=
  decide (C.innerOrder=E.innerOrder ∧ C.outerOrder=E.outerOrder)

def cellEqual (B : RadiusBox) (C : ChartPair) (E : Cell) : Bool :=
  boxSame B E.box && chartEqual C E.chart

theorem matched_pose {B C E m θ} (P : Pose B C m θ) (M : cellEqual B C E=true) :
    Pose E.box E.chart m θ := by
  have H := Bool.and_eq_true_iff.mp M
  obtain ⟨L,U⟩ : C.innerOrder=E.chart.innerOrder ∧ C.outerOrder=E.chart.outerOrder :=
    of_decide_eq_true H.2
  exact ⟨in_same_box H.1 P.box,P.outer,P.positive,P.range,P.increasing,P.separated,L ▸ P.innerSorted,U ▸ P.outerSorted⟩

inductive Route where
  | fixed (w : Witness)
  | impossibleRadius
  | impossibleOrder (i : Fin 7)
  | split (i : Fin 7) (k : Nat) (L U : RadiusBox) (l u : Route)
  | narrow (N : RadiusBox) (r : Route)
  | held (index : Nat)

def verified (residuals : Array Cell) (C : ChartPair) (B : RadiusBox) : Route→Bool
  | .fixed w => cellEqual B C ⟨w.box,w.chart⟩ && witnessOK w
  | .impossibleRadius => decide ((B.hi 0)^2+(B.hi 1)^2<4000000)
  | .impossibleOrder i => decide (B.hi i<B.lo i)
  | .split i k L U l u =>
    boxSame (leftBox B i k) L && (boxSame (rightBox B i k) U &&
    (verified residuals C L l && verified residuals C U u))
  | .narrow N r => boxSame (normalize B) N && verified residuals C N r
  | .held i => match residuals[i]? with
    | none => false
    | some o => cellEqual B C o

theorem verified_exhausts_or_routes {residuals : Array Cell} {m θ : Nat→ℝ} {t : Route}
    (handlers : ∀ (i : Nat) (e : Cell),residuals[i]?=some e → Pose e.box e.chart m θ → False)
    {B C} (p : Pose B C m θ) (h : verified residuals C B t=true) : False := by
  induction t generalizing B with
  | fixed w =>
    have F := Bool.and_eq_true_iff.mp h
    exact literal_witness_infeasible F.2 (matched_pose p F.1)
  | impossibleRadius =>
    exact radial_root_infeasible p (of_decide_eq_true h)
  | impossibleOrder i =>
    exact bad_coordinate p (of_decide_eq_true h)
  | split i k L U l u il iu =>
    have F := Bool.and_eq_true_iff.mp h
    have Q := Bool.and_eq_true_iff.mp F.2
    have W := Bool.and_eq_true_iff.mp Q.2
    rcases closed_pose_split p i k with R | T
    · exact il (pose_box R (in_same_box F.1 R.box)) W.1
    · exact iu (pose_box T (in_same_box Q.1 T.box)) W.2
  | narrow N r ih =>
    have F := Bool.and_eq_true_iff.mp h
    have P := normalized_pose p
    exact ih (pose_box P (in_same_box F.1 P.box)) F.2
  | held i =>
    unfold verified at h
    cases E : residuals[i]? with
    | none => simp [E] at h
    | some e => exact handlers i e E (matched_pose p (by simpa only [E] using h))

end
end A023393CoarseRefinement
#print axioms A023393CoarseRefinement.normalized_pose
#print axioms A023393CoarseRefinement.verified_exhausts_or_routes
