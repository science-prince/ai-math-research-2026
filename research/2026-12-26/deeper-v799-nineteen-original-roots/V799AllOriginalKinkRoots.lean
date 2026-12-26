import V795KinkCover
import V798Shape12
import V794CompleteEarlier
import V789CompleteLate

namespace A023393OriginalKinkRoots
open Set A023393KinkCover A023393LiteralCover A023393LiteralChartOrders
open A023393UnifiedArcDispatch A023393RealCirculation

inductive Destination where
  | early (n : Nat)
  | late (n : Nat)

structure Source where
  root : Root
  chart : ChartPair
  targets : List Destination

def chartMatches (C D : ChartPair) : Prop :=
  C.innerOrder=D.innerOrder ∧ C.outerOrder=D.outerOrder

instance (C D : ChartPair) : Decidable (chartMatches C D) := by
  unfold chartMatches
  infer_instance

def replaceUpper4 (b : RadiusBox) (u : Nat) : RadiusBox :=
  ⟨b.lo,fun i=>if i=4 then u else b.hi i⟩

theorem shrink4_sound {b : RadiusBox} {r : Fin 7→ℝ} {u : Nat}
    (B : InBox b r) (H : r 4≤(u:ℝ)) :
    InBox (replaceUpper4 b u) r := by
  intro i
  refine ⟨(B i).1,?_⟩
  by_cases eq : i=4
  · subst i
    simpa [replaceUpper4] using H
  · simpa only [replaceUpper4,if_neg eq] using (B i).2

def lateData (B : RadiusBox) (E : Entry) : Prop :=
  B.hi 4≤3195 ∧ B.hi 5≤3195 ∧ 3740≤B.lo 6 ∧ B.hi 6≤3785 ∧
    (E.mode=12 → 3013≤B.lo 2 ∧ B.hi 2≤3195)

instance (B : RadiusBox) (E : Entry) : Decidable (lateData B E) := by
  unfold lateData
  infer_instance

def routeOK (R : Source) (k : Nat) (B : RadiusBox) : Destination→Bool
  | .early n =>
    decide (n<62 ∧ A023393EarlierStructure.registeredRoots[n]?=some (R.root.boxIndex,R.root.shape,R.root.seam,k)
      ∧ chartMatches R.chart (A023393EarlierJoin.chartAtEarly n)) &&
      boxSame B (A023393EarlierJoin.baseBox n)
  | .late n => match entries[n]? with
    | none => false
    | some E => decide (R.root.boxIndex=0 ∧ E.mode=R.root.shape ∧ E.style=R.root.seam ∧ E.part=k ∧
        chartMatches R.chart (rootChart E) ∧ lateData B E)
      && boxSame (replaceUpper4 B (if E.mode=12 then 3108 else 3188)) E.box

def partReady (R : Source) (k : Nat) : Bool :=
  match R.root.parts[k]?,R.targets[k]? with
  | some B,some target => routeOK R k B target
  | _,_ => false
def sourceReady (R : Source) : Bool := (List.range 4).all (partReady R)

theorem late_route_sound {B : RadiusBox} {E : Entry} (E0 : E∈entries)
    {m θ : Nat→ℝ} (box : InBox B (fun i=>m i.val)) (C : lateData B E)
    (same : boxSame (replaceUpper4 B (if E.mode=12 then 3108 else 3188)) E.box=true)
    (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi) (F : ∀ i, 7 ≤ i → m i=5013)
    (O : Monotone m)
    (N : ∀ i j,i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (I : (rootChart E).innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (J : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  have O₁ : Monotone (fun i : Fin 7=>m i.val) := fun _ _ h=>O h
  have o : m 4≤m 5 := O (by decide)
  have U4 : m 4≤3195 := (box 4).2.trans (by exact_mod_cast C.1)
  have U5 : m 5≤3195 := (box 5).2.trans (by exact_mod_cast C.2.1)
  have H6 : m 6∈Icc 3740 3785 :=
    ⟨(by exact_mod_cast C.2.2.1 : (3740:ℝ)≤(B.lo 6:ℝ)).trans (box 6).1,
      (box 6).2.trans (by exact_mod_cast C.2.2.2.1)⟩
  have S := A023393OuterFence.exact_ordinary_outer_fences E0 P T F J N o U5 H6
  have h4 : m 4≤((if E.mode=12 then 3108 else 3188 : Nat):ℝ) := by
    by_cases g : E.mode=12
    · rw [if_pos g]
      have G := C.2.2.2.2 g
      have whole : m 2∈Icc 3013 3195 :=
        ⟨(by exact_mod_cast G.1 : (3013:ℝ)≤(B.lo 2:ℝ)).trans (box 2).1,
          (box 2).2.trans (by exact_mod_cast G.2)⟩
      exact (A023393OuterFence.exact_shape12_outer_fence E0 g P T F J N U4 whole H6).le
    · rw [if_neg g]
      exact S.2.le
  have properBox : InBox E.box (fun i : Fin 7=>m i.val) := in_same_box same (shrink4_sound box h4)
  exact fourteen_normalized_pieces_infeasible E0 properBox F P T O₁ (by linarith only [S.1]) N I J

theorem actual_route_sound {R : Source} {k : Nat} {B : RadiusBox} {D : Destination}
    (H : routeOK R k B D=true) {m θ : Nat→ℝ} (box : InBox B (fun i=>m i.val))
    (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi) (F : ∀ i, 7 ≤ i → m i=5013)
    (O : Monotone m)
    (N : ∀ i j,i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (I : R.chart.innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (J : R.chart.outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  cases D with
  | early n =>
    have A := Bool.and_eq_true_iff.mp H
    obtain ⟨hn,_,C⟩ : n<62 ∧ A023393EarlierStructure.registeredRoots[n]?=some (R.root.boxIndex,R.root.shape,R.root.seam,k)
        ∧ chartMatches R.chart (A023393EarlierJoin.chartAtEarly n) := of_decide_eq_true A.1
    have M : A023393EarlierJoin.EarlyInBox n m := ⟨in_same_box A.2 box,F⟩
    exact A023393EarlierJoin.sixty_two_original_normalized_pieces_infeasible hn M P T O N
      (C.1 ▸ I) (C.2 ▸ J)
  | late n =>
    unfold routeOK at H
    cases h : entries[n]? with
    | none => simp [h] at H
    | some E =>
      simp only [h] at H
      have A := Bool.and_eq_true_iff.mp H
      obtain ⟨_,_,_,_,C,L⟩ : R.root.boxIndex=0 ∧ E.mode=R.root.shape ∧ E.style=R.root.seam ∧ E.part=k ∧
          chartMatches R.chart (rootChart E) ∧ lateData B E := of_decide_eq_true A.1
      exact late_route_sound (List.mem_of_getElem? h) box L A.2 P T F O N (C.1 ▸ I) (C.2 ▸ J)
end A023393OriginalKinkRoots
namespace A023393OriginalKinkRoots
open Set A023393KinkCover A023393LiteralCover A023393LiteralChartOrders
open A023393UnifiedArcDispatch A023393RealCirculation

def source0 : Source := ⟨A023393KinkCover.root0,⟨[6,2,3,0,4,5,1],[6,7,2,8,9,3,10,4,11,12,5,13]⟩,[.early 0,.early 1,.early 2,.early 3]⟩

private theorem source0_checked : sourceReady source0=true := by decide +kernel

def source1 : Source := ⟨A023393KinkCover.root1,⟨[6,2,4,0,3,5,1],[6,7,2,8,9,4,10,3,11,12,5,13]⟩,[.early 4,.early 5,.early 6,.early 7]⟩

private theorem source1_checked : sourceReady source1=true := by decide +kernel

def source2 : Source := ⟨A023393KinkCover.root2,⟨[6,1,3,2,0,4,5],[6,7,3,8,9,2,10,4,11,12,5,13]⟩,[.early 8,.early 9,.early 10,.early 11]⟩

private theorem source2_checked : sourceReady source2=true := by decide +kernel

def source3 : Source := ⟨A023393KinkCover.root3,⟨[6,3,2,0,4,5,1],[6,7,3,8,9,2,10,4,11,12,5,13]⟩,[.early 12,.early 13,.early 14,.early 15]⟩

private theorem source3_checked : sourceReady source3=true := by decide +kernel

def source4 : Source := ⟨A023393KinkCover.root4,⟨[6,1,3,4,0,2,5],[6,7,3,8,9,4,10,2,11,12,5,13]⟩,[.late 0,.early 60,.early 16,.early 17]⟩

private theorem source4_checked : sourceReady source4=true := by decide +kernel

def source5 : Source := ⟨A023393KinkCover.root5,⟨[6,3,4,0,2,5,1],[6,7,3,8,9,4,10,2,11,12,5,13]⟩,[.late 1,.early 61,.early 18,.early 19]⟩

private theorem source5_checked : sourceReady source5=true := by decide +kernel

def source6 : Source := ⟨A023393KinkCover.root6,⟨[6,1,4,2,0,3,5],[6,7,4,8,9,2,10,3,11,12,5,13]⟩,[.late 2,.late 3,.late 4,.early 20]⟩

private theorem source6_checked : sourceReady source6=true := by decide +kernel

def source7 : Source := ⟨A023393KinkCover.root7,⟨[6,4,2,0,3,5,1],[6,7,4,8,9,2,10,3,11,12,5,13]⟩,[.late 5,.late 6,.late 7,.early 21]⟩

private theorem source7_checked : sourceReady source7=true := by decide +kernel

def source8 : Source := ⟨A023393KinkCover.root8,⟨[6,1,4,3,0,2,5],[6,7,4,8,9,3,10,2,11,12,5,13]⟩,[.late 8,.late 9,.late 10,.early 22]⟩

private theorem source8_checked : sourceReady source8=true := by decide +kernel

def source9 : Source := ⟨A023393KinkCover.root9,⟨[6,4,3,0,2,5,1],[6,7,4,8,9,3,10,2,11,12,5,13]⟩,[.late 11,.late 12,.late 13,.early 23]⟩

private theorem source9_checked : sourceReady source9=true := by decide +kernel

def source10 : Source := ⟨A023393KinkCover.root10,⟨[6,2,4,0,3,5,1],[6,7,2,8,4,9,10,3,11,12,5,13]⟩,[.early 24,.early 25,.early 26,.early 27]⟩

private theorem source10_checked : sourceReady source10=true := by decide +kernel

def source11 : Source := ⟨A023393KinkCover.root11,⟨[6,2,4,0,3,5,1],[6,7,2,8,9,4,10,3,11,12,5,13]⟩,[.early 28,.early 29,.early 30,.early 31]⟩

private theorem source11_checked : sourceReady source11=true := by decide +kernel

def source12 : Source := ⟨A023393KinkCover.root12,⟨[6,2,4,0,5,3,1],[6,7,2,8,4,9,10,5,11,12,3,13]⟩,[.early 32,.early 33,.early 34,.early 35]⟩

private theorem source12_checked : sourceReady source12=true := by decide +kernel

def source13 : Source := ⟨A023393KinkCover.root13,⟨[6,1,2,3,0,4,5],[6,7,2,8,9,3,10,4,11,12,5,13]⟩,[.early 36,.early 37,.early 38,.early 39]⟩

private theorem source13_checked : sourceReady source13=true := by decide +kernel

def source14 : Source := ⟨A023393KinkCover.root14,⟨[6,2,3,0,4,5,1],[6,7,2,8,9,3,10,4,11,12,5,13]⟩,[.early 40,.early 41,.early 42,.early 43]⟩

private theorem source14_checked : sourceReady source14=true := by decide +kernel

def source15 : Source := ⟨A023393KinkCover.root15,⟨[6,1,2,4,0,3,5],[6,7,2,8,9,4,10,3,11,12,5,13]⟩,[.early 44,.early 45,.early 46,.early 47]⟩

private theorem source15_checked : sourceReady source15=true := by decide +kernel

def source16 : Source := ⟨A023393KinkCover.root16,⟨[6,2,4,0,3,5,1],[6,7,2,8,9,4,10,3,11,12,5,13]⟩,[.early 57,.early 58,.early 55,.early 48]⟩

private theorem source16_checked : sourceReady source16=true := by decide +kernel

def source17 : Source := ⟨A023393KinkCover.root17,⟨[6,3,2,0,4,5,1],[6,7,3,8,9,2,10,4,11,12,5,13]⟩,[.early 49,.early 50,.early 51,.early 52]⟩

private theorem source17_checked : sourceReady source17=true := by decide +kernel

def source18 : Source := ⟨A023393KinkCover.root18,⟨[6,1,3,4,0,2,5],[6,7,3,8,9,4,10,2,11,12,5,13]⟩,[.early 59,.early 56,.early 53,.early 54]⟩

private theorem source18_checked : sourceReady source18=true := by decide +kernel

def readyRoots : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18]

theorem all_ready : readyRoots.all sourceReady=true := by
  simp only [readyRoots,List.all_cons,List.all_nil,Bool.and_self,source0_checked,source1_checked,source2_checked,source3_checked,source4_checked,source5_checked,source6_checked,source7_checked,source8_checked,source9_checked,source10_checked,source11_checked,source12_checked,source13_checked,source14_checked,source15_checked,source16_checked,source17_checked,source18_checked]


theorem exact_source_inventory : readyRoots.map Source.root=sourceRoots := rfl

/-- These 19 starting normalized boxes wait for no extra medium fences or
numeric assumptions: the real signed separations and chronological chart suffice. -/
theorem nineteen_normalized_original_boxes_infeasible {R : Source} (E : R∈readyRoots)
    {m θ : Nat→ℝ} (box : InBox R.root.b (fun i=>m i.val))
    (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi) (F : ∀ i, 7 ≤ i → m i=5013)
    (O : Monotone m)
    (N : ∀ i j,i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (I : R.chart.innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (J : R.chart.outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  have rr : R.root∈sourceRoots := by
    rw [←exact_source_inventory]
    exact List.mem_map_of_mem (f:=Source.root) E
  have Order : Monotone (fun i : Fin 7=>m i.val) := fun _ _ h=>O h
  obtain ⟨k,hk,B,hB,RB⟩ := exact_defined_prefix_coverage rr box Order
  have S := List.all_eq_true.mp (List.all_eq_true.mp all_ready R E) k (List.mem_range.mpr hk)
  unfold partReady at S
  rw [hB] at S
  cases h : R.targets[k]? with
  | none => simp [h] at S
  | some d =>
    simp only [h] at S
    exact actual_route_sound S RB P T F O N I J

end A023393OriginalKinkRoots
#print axioms A023393OriginalKinkRoots.all_ready
#print axioms A023393OriginalKinkRoots.exact_source_inventory
#print axioms A023393OriginalKinkRoots.nineteen_normalized_original_boxes_infeasible

