import V820CompactCore

namespace A023393JointLog
open Set A023393RealCirculation A023393RawArcInstantiation
open A023393FourRaySexticFixture A023393LiteralRealGateBridge A023393SignedClosureFixture
open A023393CoarseFlat

noncomputable section

def piece (l u p : Nat) : Prop :=
  u+2000 ≤ p ∨ p+2000 ≤ l ∨ (p ≤ l+2000 ∧ u ≤ p+2000)

instance (l u p : Nat) : Decidable (piece l u p) := by unfold piece; infer_instance

theorem noncontact_angle {x p : ℝ} (X : 0<x) (P : 0<p)
    (D : 2 ≤ |x-p|) : angle x p=0 := by
  have R : (2:ℝ)^2 ≤ (x-p)^2 := by
    have H := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (x-p))).2 D
    simpa only [sq_abs] using H
  have F : 1 ≤ cap x p := by
    unfold cap
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*x*p)).2
    nlinarith only [R]
  exact Real.arccos_of_one_le (F.trans (le_max_right _ _))

theorem log_piece_concave {l u p : Nat} (L : 0<l) (U : l≤u) (P : 0<p)
    (H : piece l u p) :
    ConcaveOn ℝ (Icc (Real.log (μ l)) (Real.log (μ u))) (fun t=>angle (Real.exp t) (μ p)) := by
  have l0 : 0<μ l := div_pos (Nat.cast_pos.mpr L) (by norm_num)
  have u0 : 0<μ u := div_pos (Nat.cast_pos.mpr (L.trans_le U)) (by norm_num)
  have p0 : 0<μ p := div_pos (Nat.cast_pos.mpr P) (by norm_num)
  let I := Icc (Real.log (μ l)) (Real.log (μ u))
  have ex (t : ℝ) (tI : t∈I) : μ l≤Real.exp t ∧ Real.exp t≤μ u := by
    have a := Real.exp_le_exp.mpr tI.1
    have b := Real.exp_le_exp.mpr tI.2
    rw [Real.exp_log l0] at a
    rw [Real.exp_log u0] at b
    exact ⟨a,b⟩
  rcases H with E|F|⟨Q,R⟩
  · have K' : ((u:ℝ)+2000)≤(p:ℝ) := by exact_mod_cast E
    have K : μ u+2≤μ p := by unfold μ;linarith only [K']
    apply (concaveOn_const (0:ℝ) (convex_Icc (Real.log (μ l)) (Real.log (μ u)))).congr
    intro t tI
    have Z := ex t tI
    have J : Real.exp t-μ p≤0 := by linarith only [Z.2,K]
    symm
    apply noncontact_angle (Real.exp_pos t) p0
    rw [abs_of_nonpos J]
    linarith only [Z.2,K]
  · have K' : ((p:ℝ)+2000)≤(l:ℝ) := by exact_mod_cast F
    have K : μ p+2≤μ l := by unfold μ;linarith only [K']
    apply (concaveOn_const (0:ℝ) (convex_Icc (Real.log (μ l)) (Real.log (μ u)))).congr
    intro t tI
    have Z := ex t tI
    have J : 0≤Real.exp t-μ p := by linarith only [Z.1,K]
    symm
    apply noncontact_angle (Real.exp_pos t) p0
    rw [abs_of_nonneg J]
    linarith only [Z.1,K]
  · have A : (p:ℝ)≤(l:ℝ)+2000 := by exact_mod_cast Q
    have B : (u:ℝ)≤(p:ℝ)+2000 := by exact_mod_cast R
    have V : μ p-μ l≤2 := by unfold μ;linarith only [A]
    have W : μ u-μ p≤2 := by unfold μ;linarith only [B]
    exact A023393ClippedCorner.angular_log_concave p0 (convex_Icc _ _) (fun t ht => by
      have Z := ex t ht
      exact abs_le.mpr ⟨by linarith only [Z.1,V],by linarith only [Z.2,W]⟩)

theorem point_gate {a p k : Nat} (A : 0<a) (P : 0<p)
    (G : k=0 ∨ pointOK a p k=true) :
    (k:ℝ)*oneTick≤angle (μ a) (μ p) := by
  rcases G with rfl | G
  · simpa only [Nat.cast_zero,zero_mul,angle] using (Real.arccos_nonneg _)
  have F := gate_scaled_cosine G
  have H := gate_reflects_exact _ _ _ G
  have d : (0:ℝ)<rawQDen a p := Int.cast_pos.mpr H.2.1
  have W : cap (μ a) (μ p)≤((max 0 (rawQNum a p):Int):ℝ)/(rawQDen a p:ℝ) := by
    change A023393AffineEnvelope.cap (μ a) (μ p)≤_
    rw [cap_at_milli A P]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0:Int) (rawQNum a p)) d.le
  have U : 0≤((max 0 (rawQNum a p):Int):ℝ)/(rawQDen a p:ℝ) :=
    div_nonneg (by exact_mod_cast H.1) d.le
  have R := tick_range H.2.2.1
  have J := Real.arccos_le_arccos ((max_le U W).trans F)
  rw [Real.arccos_cos R.1 R.2] at J
  have E : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
  simpa only [scale,E,angle] using J

theorem joint_piece_lower {l u p q : Nat} {x k : ℝ} (L : 0<l) (U : l≤u)
    (A : 0<p) (B : 0<q) (F : piece l u p) (G : piece l u q)
    (D : x∈Icc (μ l) (μ u))
    (S : k≤angle (μ l) (μ p)+angle (μ l) (μ q))
    (T : k≤angle (μ u) (μ p)+angle (μ u) (μ q)) :
    k≤angle x (μ p)+angle x (μ q) := by
  have l0 : 0<μ l := div_pos (Nat.cast_pos.mpr L) (by norm_num)
  have u0 : 0<μ u := div_pos (Nat.cast_pos.mpr (L.trans_le U)) (by norm_num)
  have x0 : 0<x := l0.trans_le D.1
  have C := (log_piece_concave L U A F).add (log_piece_concave L U B G)
  have K : Real.log x∈Icc (Real.log (μ l)) (Real.log (μ u)) :=
    ⟨Real.log_le_log l0 D.1,Real.log_le_log x0 D.2⟩
  have E₀ : 0*Real.log (μ l)+k≤angle (Real.exp (Real.log (μ l))) (μ p)
      +angle (Real.exp (Real.log (μ l))) (μ q) := by
    simpa only [zero_mul,zero_add,Real.exp_log l0] using S
  have E₁ : 0*Real.log (μ u)+k≤angle (Real.exp (Real.log (μ u))) (μ p)
      +angle (Real.exp (Real.log (μ u))) (μ q) := by
    simpa only [zero_mul,zero_add,Real.exp_log u0] using T
  have V := A023393AffineEnvelope.interval_endpoint_affine C K E₀ E₁
  simpa only [Pi.add_apply,zero_mul,zero_add,Real.exp_log x0] using V

def cutGrid (l u : Nat) : List Nat→List (Nat×Nat)
  | [] => [(l,u)]
  | k::ks => if l<k ∧ k<u then cutGrid l k ks ++ cutGrid k u ks else cutGrid l u ks

theorem grid_covers {l u : Nat} (ks : List Nat) {x : ℝ} (D : x∈Icc (μ l) (μ u)) :
    ∃ g∈cutGrid l u ks, x∈Icc (μ g.1) (μ g.2) := by
  induction ks generalizing l u with
  | nil => exact ⟨(l,u),by simp [cutGrid],D⟩
  | cons k ks ih =>
    unfold cutGrid
    split
    next R =>
      rcases le_total x (μ k) with H|H
      · obtain ⟨g,G,J⟩ := ih (l:=l) (u:=k) ⟨D.1,H⟩
        exact ⟨g,List.mem_append_left _ G,J⟩
      · obtain ⟨g,G,J⟩ := ih (l:=k) (u:=u) ⟨H,D.2⟩
        exact ⟨g,List.mem_append_right _ G,J⟩
    next R => exact ih D

end
end A023393JointLog
#print axioms A023393JointLog.log_piece_concave
#print axioms A023393JointLog.point_gate
#print axioms A023393JointLog.joint_piece_lower
#print axioms A023393JointLog.grid_covers
