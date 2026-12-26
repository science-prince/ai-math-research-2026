import V822JointLog

namespace A023393CompactJoint
open Set A023393JointLog A023393CompactUniform
open A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement
open A023393RealCirculation A023393SignedClosureFixture A023393CoarseFlat
open A023393RawArcInstantiation (μ)
open A023393LiteralChartOrders A023393LiteralRealGateBridge
noncomputable section

def zipped (check : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => check a b && zipped check as bs
  | _,_ => false

theorem zipped_sound (check : α → β → Bool) {as : List α} {bs : List β}
    (H : zipped check as bs=true) {a : α} (M : a∈as) : ∃ b∈bs, check a b=true := by
  induction as generalizing bs with
  | nil => simp at M
  | cons a₀ as ih =>
    cases bs with
    | nil => simp [zipped] at H
    | cons b₀ bs =>
      have G := Bool.and_eq_true_iff.mp H
      rcases List.mem_cons.mp M with rfl | M
      · exact ⟨b₀,List.mem_cons_self,G.1⟩
      · obtain ⟨b,mb,hb⟩ := ih G.2 M
        exact ⟨b,List.mem_cons_of_mem _ mb,hb⟩

def pRange (B : RadiusBox) (c u : Nat) : List Nat :=
  if c ≤ u then [hi B u] else
  let l := lo B u
  let h := min (hi B u) (hi B c)
  if l=h then [l] else [l,h]

private theorem radiusBounds {B C m θ} (P : Pose B C m θ) (i : Nat) :
    radius m i∈Icc (μ (lo B i)) (μ (hi B i)) := by
  have v : m i∈Icc (lo B i:ℝ) (hi B i:ℝ) := by
    by_cases h : i<7
    · simpa only [lo,hi,dif_pos h,Set.mem_Icc] using P.box ⟨i,h⟩
    · simp [lo,hi,h,P.outer i (by omega)]
  exact ⟨div_le_div_of_nonneg_right v.1 (by norm_num),div_le_div_of_nonneg_right v.2 (by norm_num)⟩

private theorem radiusPos {B C m θ} (P : Pose B C m θ) (i : Nat) : 0<radius m i :=
  div_pos (P.positive i) (by norm_num)

private theorem radiusMono {B C m θ} (P : Pose B C m θ) : Monotone (radius m) := by
  intro i j H
  exact div_le_div_of_nonneg_right (P.increasing H) (by norm_num)

theorem partner_choice {B C m θ} (P : Pose B C m θ) (c u : Nat)
    (pos : ∀ p∈pRange B c u,0<p) :
    ∃ p∈pRange B c u,angle (radius m c) (μ p) ≤ angle (radius m c) (radius m u) := by
  by_cases E : c ≤ u
  · refine ⟨hi B u,by simp [pRange,E],?_⟩
    have H := A023393AffineEnvelope.cap_mono_right_sorted (radiusPos P c)
      (radiusMono P E) (radiusBounds P u).2
    exact Real.arccos_le_arccos (max_le_max le_rfl H)
  · let l := lo B u
    let h := min (hi B u) (hi B c)
    have pl : l∈pRange B c u := by
      by_cases J : l=h <;> simp [pRange,E,l,h,J]
    have ph : h∈pRange B c u := by
      by_cases J : l=h
      · have qt : lo B u = min (hi B u) (hi B c) := J
        simp [pRange,E,h,qt]
      · have qt : lo B u ≠ min (hi B u) (hi B c) := J
        simp [pRange,E,h,qt]
    have l0 : 0<μ l := div_pos (Nat.cast_pos.mpr (pos l pl)) (by norm_num)
    have Uc : radius m u ≤ μ (hi B c) :=
      (radiusMono P (by omega : u ≤ c)).trans (radiusBounds P c).2
    have I : radius m u∈Icc (μ l) (μ h) := by
      refine ⟨(radiusBounds P u).1,?_⟩
      rcases le_total (hi B u) (hi B c) with j|j
      · simpa only [h,min_eq_left j] using (radiusBounds P u).2
      · simpa only [h,min_eq_right j] using Uc
    have K := max_endpoint_any_upper l0 (radiusPos P c) I
    have Fs (x y : ℝ) : angle x y=angle y x := A023393ClippedCorner.angular_symm x y
    rcases le_total (A023393AffineEnvelope.cap (μ l) (radius m c))
        (A023393AffineEnvelope.cap (μ h) (radius m c)) with K0|K0
    · refine ⟨h,ph,?_⟩
      rw [Fs (radius m c) (μ h),Fs (radius m c) (radius m u)]
      rw [max_eq_right K0] at K
      exact Real.arccos_le_arccos (max_le_max le_rfl K)
    · refine ⟨l,pl,?_⟩
      rw [Fs (radius m c) (μ l),Fs (radius m c) (radius m u)]
      rw [max_eq_left K0] at K
      exact Real.arccos_le_arccos (max_le_max le_rfl K)

structure EndRow where
  leftP : Nat
  leftQ : Nat
  rightP : Nat
  rightQ : Nat

def gateGood (x p k : Nat) : Bool := decide (k=0) || pointOK x p k

def endOK (x p q k a b : Nat) : Bool :=
  decide (k ≤ a+b) && (gateGood x p a && gateGood x q b)

theorem end_sound {x p q k a b : Nat} (X : 0<x) (P : 0<p) (Q : 0<q)
    (H : endOK x p q k a b=true) :
    (k:ℝ)*oneTick ≤ angle (μ x) (μ p)+angle (μ x) (μ q) := by
  have V := Bool.and_eq_true_iff.mp H
  have U := Bool.and_eq_true_iff.mp V.2
  have T : (k:ℝ) ≤ (a:ℝ)+b := by exact_mod_cast (of_decide_eq_true V.1 : k ≤ a+b)
  have E (k p : Nat) (v : gateGood x p k=true) : k=0 ∨ pointOK x p k=true :=
    (Bool.or_eq_true_iff.mp v).imp of_decide_eq_true id
  exact ((mul_le_mul_of_nonneg_right T oneTick_pos.le).trans (by
    rw [add_mul]
    exact add_le_add (point_gate X P (E a p U.1)) (point_gate X Q (E b q U.2))))

def rowOK (p q k : Nat) (v : Nat×Nat) (g : EndRow) : Bool :=
  decide (0<v.1 ∧ v.1 ≤ v.2 ∧ 0<p ∧ 0<q ∧ piece v.1 v.2 p ∧ piece v.1 v.2 q) &&
    (endOK v.1 p q k g.leftP g.leftQ && endOK v.2 p q k g.rightP g.rightQ)

theorem row_sound {p q k : Nat} {v : Nat×Nat} {g : EndRow} {x : ℝ}
    (H : rowOK p q k v g=true) (Z : x∈Icc (μ v.1) (μ v.2)) :
    (k:ℝ)*oneTick ≤ angle x (μ p)+angle x (μ q) := by
  have G := Bool.and_eq_true_iff.mp H
  have R := Bool.and_eq_true_iff.mp G.2
  obtain ⟨L,U,P,Q,F,J⟩ : 0<v.1 ∧ v.1 ≤ v.2 ∧ 0<p ∧ 0<q ∧ piece v.1 v.2 p ∧ piece v.1 v.2 q :=
    of_decide_eq_true G.1
  exact joint_piece_lower L U P Q F J Z (end_sound L P Q R.1) (end_sound (L.trans_le U) P Q R.2)

def knots (p q : Nat) : List Nat := [p-2000,p+2000,q-2000,q+2000]

def certificate (B : RadiusBox) (c a b k : Nat) (rows : List (List EndRow)) : Bool :=
  let qs := (pRange B c a).flatMap (fun p => (pRange B c b).map (fun q=>(p,q)))
  ((pRange B c a).all (fun p => decide (0<p)) && (pRange B c b).all (fun p => decide (0<p))) &&
    zipped (fun z g=>zipped (rowOK z.1 z.2 k) (cutGrid (lo B c) (hi B c) (knots z.1 z.2)) g) qs rows

theorem certificate_sound {B C m θ} (P : Pose B C m θ) {c a b k : Nat} {rows}
    (H : certificate B c a b k rows=true) :
    (k:ℝ)*oneTick ≤ angle (radius m c) (radius m a)+angle (radius m c) (radius m b) := by
  have A := Bool.and_eq_true_iff.mp H
  have V := Bool.and_eq_true_iff.mp A.1
  obtain ⟨p,pin,pa⟩ := partner_choice P c a (fun u hu=>of_decide_eq_true (List.all_eq_true.mp V.1 u hu))
  obtain ⟨q,qin,qb⟩ := partner_choice P c b (fun u hu=>of_decide_eq_true (List.all_eq_true.mp V.2 u hu))
  have Q : (p,q)∈(pRange B c a).flatMap (fun p => (pRange B c b).map (fun q=>(p,q))) :=
    List.mem_flatMap.mpr ⟨p,pin,List.mem_map.mpr ⟨q,qin,rfl⟩⟩
  obtain ⟨gs,_,K⟩ := zipped_sound _ A.2 Q
  obtain ⟨g,Hg,U⟩ := grid_covers (knots p q) (radiusBounds P c)
  obtain ⟨r,_,R⟩ := zipped_sound _ K Hg
  exact (row_sound R U).trans (add_le_add pa qb)

end
end A023393CompactJoint
#print axioms A023393CompactJoint.partner_choice
#print axioms A023393CompactJoint.certificate_sound
