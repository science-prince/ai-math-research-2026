import V823JointCertificate

namespace A023393CompactMixed
open Set A023393CompactJoint A023393CompactUniform A023393LiteralChartOrders
open A023393CoarseCycles A023393CoarseRefinement A023393RealCirculation A023393SignedClosureFixture
open A023393LiteralCover A023393LiteralRealGateBridge
noncomputable section

def bare (C : ChartPair) (u v : Nat) : Arc Nat := ⟨u,v,!(orderOK C ⟨u,v,false,#[],0⟩)⟩

def bareOK (C : ChartPair) (u v : Nat) : Bool :=
  decide (u<14 ∧ v<14 ∧ u≠v) &&
    orderOK C ⟨u,v,(bare C u v).wrap,#[],0⟩

theorem bare_sound {B C m θ} (P : Pose B C m θ) {u v}
    (H : bareOK C u v=true) :
    angle (radius m u) (radius m v) - (if (bare C u v).wrap then Real.pi else 0) ≤ θ v-θ u := by
  have V := Bool.and_eq_true_iff.mp H
  obtain ⟨I,J,N⟩ : u<14 ∧ v<14 ∧ u≠v := of_decide_eq_true V.1
  have F := order_ok_sound (f:=θ) V.2 P.innerSorted P.outerSorted
  have U (i : Nat) : 0<radius m i := div_pos (P.positive i) (by norm_num)
  exact gap_cost_le (e:=bare C u v) (U u) (U v) (P.range u) (P.range v)
    F (P.separated u v I J N) le_rfl

def oneWrap (b : Bool) : Int := if b then 1000000 else 0

private theorem wrap_scaled (b : Bool) : scale oneTick (oneWrap b)=if b then Real.pi else 0 := by
  cases b
  · simp [oneWrap,scale]
  · exact oneTurn

private theorem sub_scaled (x y : Int) : scale oneTick (x-y)=scale oneTick x-scale oneTick y := by
  simp [scale,sub_mul]

inductive Atom where
  | single (dst ticks : Nat)
  | joint (center dst ticks : Nat) (rows : List (List EndRow))

def dst : Atom → Nat
  | .single v _ => v
  | .joint _ v _ _ => v

def atomOK (B : RadiusBox) (C : ChartPair) (u : Nat) : Atom → Bool
  | .single v k => ready B C (step B C u v k)
  | .joint c v k gs => (bareOK C u c && bareOK C c v) && certificate B c u v k gs

def atomScore (B : RadiusBox) (C : ChartPair) (u : Nat) : Atom → Int
  | .single v k => signed (step B C u v k)
  | .joint c v k _ => Int.ofNat k-oneWrap (bare C u c).wrap-oneWrap (bare C c v).wrap

theorem atom_sound {B C m θ} (P : Pose B C m θ) {u a} (H : atomOK B C u a=true) :
    scale oneTick (atomScore B C u a) ≤ θ (dst a)-θ u := by
  rcases a with ⟨v,k⟩ | ⟨c,v,k,gs⟩
  · exact ready_step_sound P _ H
  have V := Bool.and_eq_true_iff.mp H
  have Z := Bool.and_eq_true_iff.mp V.1
  have E₀ := bare_sound P Z.1
  have E₁ := bare_sound P Z.2
  have J := certificate_sound P V.2
  have sym : angle (radius m c) (radius m u)=angle (radius m u) (radius m c) :=
    A023393ClippedCorner.angular_symm _ _
  rw [sym] at J
  change scale oneTick (Int.ofNat k-oneWrap (bare C u c).wrap-oneWrap (bare C c v).wrap) ≤ θ v-θ u
  rw [sub_scaled,sub_scaled,wrap_scaled,wrap_scaled]
  have K : scale oneTick (Int.ofNat k)=(k:ℝ)*oneTick := congrArg (· * oneTick) (Int.cast_natCast k)
  rw [K]
  linarith only [E₀,E₁,J]

def walkOK (B : RadiusBox) (C : ChartPair) (u : Nat) : List Atom → Bool
  | [] => true
  | a::es => atomOK B C u a && walkOK B C (dst a) es

def last (u : Nat) : List Atom → Nat
  | [] => u
  | a::es => last (dst a) es

def totalScore (B : RadiusBox) (C : ChartPair) (u : Nat) : List Atom → Int
  | [] => 0
  | a::es => atomScore B C u a + totalScore B C (dst a) es

theorem walk_sound {B C m θ} (P : Pose B C m θ) {u es}
    (H : walkOK B C u es=true) : scale oneTick (totalScore B C u es) ≤ θ (last u es)-θ u := by
  induction es generalizing u with
  | nil => simp [totalScore,last,scale]
  | cons a es ih =>
    have G := Bool.and_eq_true_iff.mp H
    have A := atom_sound P G.1
    have V := ih G.2
    change scale oneTick (atomScore B C u a + totalScore B C (dst a) es) ≤ θ (last (dst a) es)-θ u
    rw [scale_add]
    linarith only [A,V]

def cycleOK (B : RadiusBox) (C : ChartPair) (u : Nat) (as : List Atom) : Bool :=
  decide (u=last u as ∧ 0<totalScore B C u as) && walkOK B C u as

theorem cycle_sound {B C m θ} (P : Pose B C m θ) {u as}
    (H : cycleOK B C u as=true) : False := by
  have R := Bool.and_eq_true_iff.mp H
  obtain ⟨E,S⟩ : u=last u as ∧ 0<totalScore B C u as := of_decide_eq_true R.1
  have K := walk_sound P R.2
  rw [←E] at K
  have L : (0:ℝ)<(totalScore B C u as:ℝ) := by exact_mod_cast S
  have T : 0<scale oneTick (totalScore B C u as) := mul_pos L oneTick_pos
  linarith only [T,K]

inductive MixedPlan where
  | flat (p : Plan)
  | joint (start : Nat) (atoms : List Atom)
  | split (i : Fin 7) (cut : Nat) (left right : MixedPlan)

def checkedMixed (C : ChartPair) (B : RadiusBox) : MixedPlan → Bool
  | .flat p => checked C B p
  | .joint u es => cycleOK (normalize B) C u es
  | .split i k l r =>
    let D := normalize B
    checkedMixed C (leftBox D i k) l && checkedMixed C (rightBox D i k) r

theorem mixed_closed {B C m θ} (P : Pose B C m θ) {r : MixedPlan}
    (H : checkedMixed C B r=true) : False := by
  induction r generalizing B with
  | flat p => exact compact_closed P H
  | joint u es => exact cycle_sound (normalized_pose P) H
  | split i k l r il ir =>
    have F := Bool.and_eq_true_iff.mp H
    rcases closed_pose_split (normalized_pose P) i k with Y|Y
    · exact il Y F.1
    · exact ir Y F.2

end
end A023393CompactMixed
#print axioms A023393CompactMixed.bare_sound
#print axioms A023393CompactMixed.atom_sound
#print axioms A023393CompactMixed.mixed_closed
