import V800CoarseFlat

namespace A023393CoarseCycles
open Set A023393LiteralCover A023393CoarseFlat A023393RealCirculation
open A023393LiteralChartOrders A023393LiteralRealGateBridge A023393FourRaySexticFixture
open A023393SignedClosureFixture (scale scale_add)
open A023393RawArcInstantiation (μ)
noncomputable section

def radius (m : Nat→ℝ) (i : Nat) : ℝ := m i/1000

def lo (B : RadiusBox) (i : Nat) : Nat := if h:i<7 then B.lo ⟨i,h⟩ else 5013
def hi (B : RadiusBox) (i : Nat) : Nat := if h:i<7 then B.hi ⟨i,h⟩ else 5013

structure Pose (B : RadiusBox) (C : ChartPair) (m θ : Nat→ℝ) : Prop where
  box : InBox B (fun i=>m i.val)
  outer : ∀ (i : Nat), 7 ≤ i → m i = 5013
  positive : ∀ i,0<m i
  range : ∀ i,θ i∈Icc 0 Real.pi
  increasing : Monotone m
  separated : ∀ i j,i<14 →j<14 →i≠j →sep (radius m i) (radius m j) (θ j-θ i)
  innerSorted : C.innerOrder.Pairwise (fun i j=>θ i≤θ j)
  outerSorted : C.outerOrder.Pairwise (fun i j=>θ i≤θ j)

private theorem bounds {B C m θ} (P : Pose B C m θ) (i : Nat) : m i∈Icc (lo B i:ℝ) (hi B i:ℝ) := by
  by_cases h:i<7
  · simpa only [lo,hi,dif_pos h,Set.mem_Icc] using P.box ⟨i,h⟩
  · simp [lo,hi,h,P.outer i (by omega)]

private theorem radPos {B C m θ} (P : Pose B C m θ) (i : Nat) : 0<radius m i :=
  div_pos (P.positive i) (by norm_num)

private theorem radSorted {B C m θ} (P : Pose B C m θ) : Monotone (radius m) := by
  intro i j h
  exact div_le_div_of_nonneg_right (P.increasing h) (by norm_num)

private theorem angle_swap (x y : ℝ) : angle x y=angle y x := by
  have E : A023393RealCirculation.cap x y=A023393RealCirculation.cap y x := by
    unfold A023393RealCirculation.cap
    congr 1 <;> ring
  simp only [angle,E]

structure Step where
  arc : Arc Nat
  bound : Bound

def ready (B : RadiusBox) (C : ChartPair) (e : Step) : Bool :=
  let i:=min e.arc.src e.arc.dst
  let j:=max e.arc.src e.arc.dst
  decide (e.arc.src<14 ∧ e.arc.dst<14 ∧ e.arc.src≠e.arc.dst ∧ e.bound.lower=lo B i ∧
    e.bound.upper=min (hi B i) (hi B j) ∧ e.bound.partner=hi B j) &&
  (boundOK e.bound && orderOK C ⟨e.arc.src,e.arc.dst,e.arc.wrap,#[],0⟩)

def signed (e : Step) : Int := Int.ofNat e.bound.ticks - if e.arc.wrap then 1000000 else 0

private theorem cost_eq (e : Step) :
    scale oneTick (signed e)=gapCost e.arc ((e.bound.ticks:ℝ)*oneTick) := by
  cases h:e.arc.wrap
  · simp [scale,signed,gapCost,h]
  · have E : ((1000000:Int):ℝ)*oneTick=Real.pi := oneTurn
    simp only [scale,signed,gapCost,h,if_true,Int.cast_sub]
    rw [sub_mul,E,show ((Int.ofNat e.bound.ticks:Int):ℝ)=(e.bound.ticks:ℝ) from Int.cast_natCast _]

private theorem ready_angle {B C m θ} (P : Pose B C m θ) (e : Step) (H : ready B C e=true) :
    (e.bound.ticks:ℝ)*oneTick≤angle (radius m e.arc.src) (radius m e.arc.dst) := by
  let i := min e.arc.src e.arc.dst
  let j := max e.arc.src e.arc.dst
  have A := Bool.and_eq_true_iff.mp H
  obtain ⟨_,_,_,L,U,J⟩ : e.arc.src<14 ∧ e.arc.dst<14 ∧ e.arc.src≠e.arc.dst ∧ e.bound.lower=lo B i ∧
      e.bound.upper=min (hi B i) (hi B j) ∧ e.bound.partner=hi B j := of_decide_eq_true A.1
  have ij : i≤j := (min_le_left _ _).trans (le_max_left _ _)
  have Bi := bounds P i
  have Bj := bounds P j
  have B₁ : (e.bound.lower:ℝ)≤m i := by simpa only [L] using Bi.1
  have B₂ : m i≤(e.bound.upper:ℝ) := by
    rw [U, Nat.cast_min]
    exact le_min Bi.2 ((P.increasing ij).trans Bj.2)
  have B₃ : m j≤(e.bound.partner:ℝ) := by simpa only [J] using Bj.2
  have W := actual_flat_bound (Bool.and_eq_true_iff.mp A.2).1
    (show radius m i ∈ Icc (μ e.bound.lower) (μ e.bound.upper) from
      ⟨div_le_div_of_nonneg_right B₁ (by norm_num),div_le_div_of_nonneg_right B₂ (by norm_num)⟩)
    (radSorted P ij) (show radius m j≤μ e.bound.partner from div_le_div_of_nonneg_right B₃ (by norm_num))
  by_cases E : e.arc.src≤e.arc.dst
  · simpa only [i,j,min_eq_left E,max_eq_right E] using W
  · have F : e.arc.dst≤e.arc.src := le_of_not_ge E
    simpa only [i,j,min_eq_right F,max_eq_left F,angle_swap (radius m e.arc.dst) (radius m e.arc.src)] using W

 theorem ready_step_sound {B C m θ} (P : Pose B C m θ) (e : Step) (H : ready B C e=true) :
    scale oneTick (signed e)≤θ e.arc.dst-θ e.arc.src := by
  let i := min e.arc.src e.arc.dst
  let j := max e.arc.src e.arc.dst
  have A := Bool.and_eq_true_iff.mp H
  obtain ⟨L,U,N,_⟩ : e.arc.src<14 ∧ e.arc.dst<14 ∧ e.arc.src≠e.arc.dst ∧ e.bound.lower=lo B i ∧
      e.bound.upper=min (hi B i) (hi B j) ∧ e.bound.partner=hi B j := of_decide_eq_true A.1
  have F := order_ok_sound (f:=θ) (Bool.and_eq_true_iff.mp A.2).2 P.innerSorted P.outerSorted
  rw [cost_eq]
  exact gap_cost_le (radPos P _) (radPos P _) (P.range _) (P.range _) F (P.separated _ _ L U N) (ready_angle P e H)

def walk (s : Nat) : List Step→Option Nat
  | [] => some s
  | e::es => if e.arc.src=s then walk e.arc.dst es else none

def score : List Step→Int
  | [] => 0
  | e::es => signed e + score es

theorem walk_sound {B C m θ} (P : Pose B C m θ) {es : List Step} {i j : Nat}
    (W : walk i es=some j) (R : es.all (ready B C)=true) :
    scale oneTick (score es)≤θ j-θ i := by
  induction es generalizing i with
  | nil => have E : i=j:=Option.some.inj W; subst j; simp [score,scale]
  | cons e es ih =>
    change (if e.arc.src=i then walk e.arc.dst es else none)=some j at W
    split at W
    next v =>
      subst i
      rw [List.all_cons] at R
      have H := Bool.and_eq_true_iff.mp R
      have a := ready_step_sound P e H.1
      have b := ih W H.2
      rw [score,scale_add]
      linarith only [a,b]
    next => contradiction

structure Witness where
  box : RadiusBox
  chart : ChartPair
  root : Nat
  steps : List Step

def witnessOK (w : Witness) : Bool :=
  decide (walk w.root w.steps=some w.root ∧ 0<score w.steps) && w.steps.all (ready w.box w.chart)

theorem literal_witness_infeasible {w : Witness} {m θ : Nat→ℝ}
    (H : witnessOK w=true) (G : Pose w.box w.chart m θ) : False := by
  have A := Bool.and_eq_true_iff.mp H
  obtain ⟨W,h⟩ : walk w.root w.steps=some w.root ∧ 0<score w.steps := of_decide_eq_true A.1
  have B := walk_sound G W A.2
  have o₀ : (0:ℝ)<(score w.steps:ℝ) := by exact_mod_cast h
  have a₀ : 0<scale oneTick (score w.steps) := mul_pos o₀ oneTick_pos
  linarith only [B,a₀]

theorem low_pair_square {B C m θ} (G : Pose B C m θ) : 4000000≤(m 0)^2+(m 1)^2 := by
  have D := G.separated 0 1 (by decide) (by decide) (by decide)
  obtain ⟨A,V⟩ := D
  unfold chord radius at A V
  nlinarith only [A,V]

theorem radial_root_infeasible {B C m θ} (G : Pose B C m θ)
    (H : (B.hi 0)^2+(B.hi 1)^2<4000000) : False := by
  have A := G.box 0
  have V := G.box 1
  have a := (sq_le_sq₀ (G.positive 0).le (Nat.cast_nonneg (B.hi 0))).2 A.2
  have v := (sq_le_sq₀ (G.positive 1).le (Nat.cast_nonneg (B.hi 1))).2 V.2
  have E : ((B.hi 0:Nat):ℝ)^2+((B.hi 1:Nat):ℝ)^2<4000000 := by exact_mod_cast H
  linarith only [a,v,E,low_pair_square G]

end
end A023393CoarseCycles
#print axioms A023393CoarseCycles.literal_witness_infeasible
#print axioms A023393CoarseCycles.low_pair_square
#print axioms A023393CoarseCycles.radial_root_infeasible
