import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace A023393LiteralCover

structure RadiusBox where
  lo : Fin 7→Nat
  hi : Fin 7→Nat

def fromArrays (L U : Array Nat) : RadiusBox :=
  ⟨fun i => L[i.val]?.getD 0,fun i => U[i.val]?.getD 0⟩

def InBox (b : RadiusBox) (r : Fin 7→ℝ) : Prop :=
  ∀ i, (b.lo i:ℝ)≤r i ∧ r i≤(b.hi i:ℝ)

def leftBox (b : RadiusBox) (i : Fin 7) (cut : Nat) : RadiusBox :=
  ⟨b.lo, fun j => if i=j then cut else b.hi j⟩

def rightBox (b : RadiusBox) (i : Fin 7) (cut : Nat) : RadiusBox :=
  ⟨fun j => if i=j then cut else b.lo j, b.hi⟩

theorem split_complete (b : RadiusBox) (i : Fin 7) (k : Nat) {r : Fin 7→ℝ}
    (h : InBox b r) : InBox (leftBox b i k) r ∨ InBox (rightBox b i k) r := by
  rcases le_total (r i) (k:ℝ) with l | u
  · left
    intro j
    refine ⟨(h j).1,?_⟩
    by_cases E : i=j
    · subst j
      simpa [leftBox] using l
    · simpa only [leftBox,if_neg E] using (h j).2
  · right
    intro j
    refine ⟨?_,(h j).2⟩
    by_cases E : i=j
    · subst j
      simpa [rightBox] using u
    · simpa only [rightBox,if_neg E] using (h j).1

inductive UpperRef where
  | prior (j : Fin 7)
  | halfCap
  | capMinus (j : Fin 7)
  deriving Inhabited

structure Tighten where
  lower : Fin 7→Fin 7
  upper : Fin 7→UpperRef

def proofArrays (L : Array (Fin 7)) (U : Array UpperRef) : Tighten :=
  ⟨fun i=>L[i.val]?.getD 0,fun i=>U[i.val]?.getD .halfCap⟩

def lowerOK (oldB newB : RadiusBox) (w : Tighten) (i : Fin 7) : Bool :=
  decide (w.lower i≤i ∧ newB.lo i≤oldB.lo (w.lower i))

def upperOK (oldB newB : RadiusBox) (w : Tighten) (i : Fin 7) : Bool :=
  match w.upper i with
  | .prior j => decide (i≤j ∧ oldB.hi j≤newB.hi i)
  | .halfCap => decide (i≤4 ∧ 3188≤newB.hi i)
  | .capMinus j => decide (i≤5 ∧ j≤4 ∧ 6376≤oldB.lo j+newB.hi i)

def tighteningOK (oldB newB : RadiusBox) (w : Tighten) : Bool :=
  (List.finRange 7).all (fun i=>lowerOK oldB newB w i && upperOK oldB newB w i)

theorem sound_tightening {oldB newB : RadiusBox} {w : Tighten} {r : Fin 7→ℝ}
    (h : tighteningOK oldB newB w=true) (rad : InBox oldB r)
    (ord : Monotone r) (cap : r 4+r 5≤6376) : InBox newB r := by
  intro i
  have Q := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (by simp))
  have L : w.lower i≤i ∧ newB.lo i≤oldB.lo (w.lower i) := of_decide_eq_true Q.1
  have Lo : (newB.lo i:ℝ)≤(oldB.lo (w.lower i):ℝ) := Nat.cast_le.mpr L.2
  refine ⟨Lo.trans ((rad _).1.trans (ord L.1)), ?_⟩
  have U := Q.2
  cases E : w.upper i with
  | prior j =>
    have M : i≤j ∧ oldB.hi j≤newB.hi i := by
      unfold upperOK at U
      rw [E] at U
      exact of_decide_eq_true U
    exact (ord M.1).trans (((rad j).2).trans (Nat.cast_le.mpr M.2))
  | halfCap =>
    have M : i≤4 ∧ 3188≤newB.hi i := by
      unfold upperOK at U
      rw [E] at U
      exact of_decide_eq_true U
    have top : r 4≤r 5 := ord (by decide)
    have left := ord M.1
    have right : (3188:ℝ)≤(newB.hi i:ℝ) := by exact_mod_cast M.2
    linarith only [cap,top,left,right]
  | capMinus j =>
    have M : i≤5 ∧ j≤4 ∧ 6376≤oldB.lo j+newB.hi i := by
      unfold upperOK at U
      rw [E] at U
      exact of_decide_eq_true U
    have A : (oldB.lo j:ℝ)≤r 4 := (rad j).1.trans (ord M.2.1)
    have B := ord M.1
    have C : (6376:ℝ)≤(oldB.lo j:ℝ)+(newB.hi i:ℝ) := by exact_mod_cast M.2.2
    linarith only [A,B,C,cap]

def boxSame (a b : RadiusBox) : Bool :=
  (List.finRange 7).all (fun i=>decide (a.lo i=b.lo i ∧ a.hi i=b.hi i))

theorem in_same_box {a b : RadiusBox} {r : Fin 7→ℝ} (h : boxSame a b=true)
    (p : InBox a r) : InBox b r := by
  intro i
  have C : a.lo i=b.lo i ∧ a.hi i=b.hi i :=
    of_decide_eq_true (List.all_eq_true.mp h i (by simp))
  rw [←C.1,←C.2]
  exact p i

inductive Tree where
  | cell (number : Nat)
  | emptyAcute
  | cut (index : Fin 7) (value : Nat) (left right : Tree)
  | tighten (new : RadiusBox) (evidence : Tighten) (rest : Tree)

def runs (bases : Nat→RadiusBox) (b : RadiusBox) : Tree → Bool
  | .cell n => decide (n<55) && boxSame b (bases n)
  | .emptyAcute => decide (b.hi 0^2+b.hi 1^2<4000000)
  | .cut i k a c => runs bases (leftBox b i k) a && runs bases (rightBox b i k) c
  | .tighten e w z => tighteningOK b e w && runs bases e z

theorem cover_sound {bases : Nat→RadiusBox} {b : RadiusBox} {tree : Tree} {r : Fin 7→ℝ}
    (checked : runs bases b tree = true) (inside : InBox b r)
    (ord : Monotone r) (cap : r 4+r 5≤6376)
    (r0 : 0≤r 0) (r1 : 0≤r 1) (acute : 4000000≤r 0^2+r 1^2) :
    ∃ n<55, InBox (bases n) r := by
  induction tree generalizing b with
  | cell n =>
    have C := Bool.and_eq_true_iff.mp checked
    exact ⟨n,of_decide_eq_true C.1,in_same_box C.2 inside⟩
  | emptyAcute =>
    have g : b.hi 0^2+b.hi 1^2<4000000 := of_decide_eq_true checked
    have h : (b.hi 0:ℝ)^2+(b.hi 1:ℝ)^2<4000000 := by exact_mod_cast g
    have g0 := (inside 0).2
    have g1 := (inside 1).2
    have H0 := (sq_le_sq₀ r0 (r0.trans g0)).2 g0
    have H1 := (sq_le_sq₀ r1 (r1.trans g1)).2 g1
    exfalso
    linarith only [H0,H1,h,acute]
  | cut i k a c ih1 ih2 =>
    have C := Bool.and_eq_true_iff.mp checked
    rcases split_complete b i k inside with Q | Q
    · exact ih1 C.1 Q
    · exact ih2 C.2 Q
  | tighten e w z ih =>
    have C := Bool.and_eq_true_iff.mp checked
    exact ih C.2 (sound_tightening C.1 inside ord cap)

end A023393LiteralCover
#print axioms A023393LiteralCover.split_complete
#print axioms A023393LiteralCover.sound_tightening
#print axioms A023393LiteralCover.cover_sound

namespace A023393LiteralCover

def bases : Nat→RadiusBox := fun j=> (#[
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3108,3195,3785]),
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3108,3195,3785]),
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3100,3100,3195,3785]),
  (fromArrays #[1053,1650,3013,3013,3100,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1089,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1089,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1160,1700,3034,3100,3100,3195,3785]),
  (fromArrays #[1053,1650,3013,3013,3100,3113,3740] #[1160,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1160,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1053,1650,2613,3013,3013,3113,3740] #[1091,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1089,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1053,1650,3013,3013,3107,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]),
  (fromArrays #[1160,1600,2613,3013,3100,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1089,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1053,1650,3013,3013,3110,3113,3740] #[1160,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1160,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),
  (fromArrays #[1053,1650,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]),
  (fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1089,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3107,3195,3785]),
  (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1106,1700,3034,3107,3110,3195,3785]),
  (fromArrays #[1106,1600,3013,3013,3013,3113,3740] #[1160,1700,3034,3107,3110,3195,3785]),
  (fromArrays #[1053,1650,2613,3013,3100,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,3013,3013,3100,3113,3740] #[1200,1650,3023,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,3023,3023,3100,3113,3740] #[1200,1650,3034,3107,3188,3195,3785]),
  (fromArrays #[1089,1600,2613,3013,3013,3113,3740] #[1126,1700,3013,3100,3100,3195,3785]),
  (fromArrays #[1089,1600,2613,3013,3100,3113,3740] #[1126,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3013,3113,3740] #[1126,1700,3013,3013,3100,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3100,3113,3740] #[1126,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1106,1600,3013,3013,3100,3113,3740] #[1133,1650,3034,3107,3188,3195,3785]),
  (fromArrays #[1133,1600,3013,3013,3100,3113,3740] #[1160,1650,3034,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,3013,3013,3113,3740] #[1200,1650,3013,3107,3188,3195,3785]),
  (fromArrays #[1091,1650,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]),
  (fromArrays #[1091,1650,2613,3013,3100,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3013,3113,3740] #[1126,1700,3013,3013,3100,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3100,3113,3740] #[1126,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1126,1600,3013,3013,3107,3113,3740] #[1200,1650,3023,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,3023,3023,3107,3113,3740] #[1200,1650,3034,3107,3188,3195,3785]),
  (fromArrays #[1053,1600,2613,3013,3100,3113,3740] #[1106,1700,3013,3107,3144,3195,3785]),
  (fromArrays #[1106,1600,2613,3013,3100,3113,3740] #[1160,1700,3013,3107,3144,3195,3785]),
  (fromArrays #[1053,1600,2613,3013,3144,3144,3740] #[1106,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1106,1600,2613,3013,3144,3144,3740] #[1160,1700,3013,3107,3188,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3013,3113,3740] #[1126,1700,3013,3013,3100,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3100,3113,3740] #[1126,1700,3013,3013,3188,3195,3785]),
  (fromArrays #[1106,1600,3013,3013,3110,3113,3740] #[1160,1650,3023,3107,3149,3195,3785]),
  (fromArrays #[1106,1600,3013,3013,3149,3149,3740] #[1160,1650,3023,3107,3188,3195,3785]),
  (fromArrays #[1106,1600,3023,3023,3110,3113,3740] #[1160,1650,3034,3107,3188,3195,3785]),
  (fromArrays #[1126,1600,2613,3013,3013,3113,3740] #[1200,1650,3013,3107,3188,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3013,3113,3740] #[1126,1700,3013,3013,3100,3195,3785]),
  (fromArrays #[1089,1600,2613,2871,3100,3113,3740] #[1126,1700,3013,3013,3188,3195,3785])] : Array RadiusBox)[j]?.getD (fromArrays #[] #[])

structure Entry where
  mode : Nat
  style : Nat
  part : Nat
  box : RadiusBox
  tree : Tree

def entry0 : Entry := ⟨12,0,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3108,3195,3785]),(.cell 0)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry0_checked : runs bases entry0.box entry0.tree = true := by decide +kernel

def entry1 : Entry := ⟨12,4,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3108,3195,3785]),(.cell 1)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry1_checked : runs bases entry1.box entry1.tree = true := by decide +kernel

def entry2 : Entry := ⟨14,0,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),(.cut 4 3100 (.tighten (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3100,3100,3195,3785]) (proofArrays #[0,1,2,2,2,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 2)) (.cut 1 1650 (.cut 0 1126 .emptyAcute (.cut 2 3023 (.cell 28) (.tighten (fromArrays #[1126,1600,3023,3023,3100,3113,3740] #[1200,1650,3034,3107,3188,3195,3785]) (proofArrays #[0,1,2,2,4,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 3),(.prior 4),(.prior 5),(.prior 6)]) (.cell 29)))) (.cell 3)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry2_checked : runs bases entry2.box entry2.tree = true := by decide +kernel

def entry3 : Entry := ⟨14,0,1,(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),(.cut 0 1126 (.cut 0 1089 (.cell 4) (.cut 4 3100 (.tighten (fromArrays #[1089,1600,2613,3013,3013,3113,3740] #[1126,1700,3013,3100,3100,3195,3785]) (proofArrays #[0,1,2,3,3,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 30)) (.cell 31))) (.cell 5))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry3_checked : runs bases entry3.box entry3.tree = true := by decide +kernel

def entry4 : Entry := ⟨14,0,2,(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),(.cut 0 1126 (.cut 0 1089 (.cell 6) (.cut 4 3100 (.cell 32) (.cell 33))) (.cell 7))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry4_checked : runs bases entry4.box entry4.tree = true := by decide +kernel

def entry5 : Entry := ⟨14,4,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),(.cut 0 1160 (.cut 4 3100 (.tighten (fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1160,1700,3034,3100,3100,3195,3785]) (proofArrays #[0,1,2,2,2,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 8)) (.cut 1 1650 (.cut 0 1106 .emptyAcute (.cut 0 1133 (.cell 34) (.cell 35))) (.cell 9))) (.cell 10))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry5_checked : runs bases entry5.box entry5.tree = true := by decide +kernel

def entry6 : Entry := ⟨14,4,1,(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),(.cut 1 1650 (.cut 0 1126 .emptyAcute (.cell 36)) (.cut 0 1091 (.cell 11) (.cut 4 3100 (.tighten (fromArrays #[1091,1650,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]) (proofArrays #[0,1,2,3,3,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 37)) (.cell 38))))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry6_checked : runs bases entry6.box entry6.tree = true := by decide +kernel

def entry7 : Entry := ⟨14,4,2,(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),(.cut 0 1126 (.cut 0 1089 (.cell 12) (.cut 4 3100 (.cell 39) (.cell 40))) (.cell 13))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry7_checked : runs bases entry7.box entry7.tree = true := by decide +kernel

def entry8 : Entry := ⟨17,0,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),(.cut 4 3107 (.cell 24) (.cut 1 1650 (.cut 2 3023 (.cut 0 1126 .emptyAcute (.cell 41)) (.tighten (fromArrays #[1053,1600,3023,3023,3107,3113,3740] #[1200,1650,3034,3107,3188,3195,3785]) (proofArrays #[0,1,2,2,4,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 3),(.prior 4),(.prior 5),(.prior 6)]) (.cut 0 1126 .emptyAcute (.cell 42)))) (.cell 14)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry8_checked : runs bases entry8.box entry8.tree = true := by decide +kernel

def entry9 : Entry := ⟨17,0,1,(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),(.cut 4 3100 (.tighten (fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]) (proofArrays #[0,1,2,3,3,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 15)) (.cut 0 1160 (.cut 4 3144 (.cut 0 1106 (.cell 43) (.cell 44)) (.tighten (fromArrays #[1053,1600,2613,3013,3144,3144,3740] #[1160,1700,3013,3107,3188,3195,3785]) (proofArrays #[0,1,2,3,4,4,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 3),(.prior 4),(.prior 5),(.prior 6)]) (.cut 0 1106 (.cell 45) (.cell 46)))) (.cell 16)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry9_checked : runs bases entry9.box entry9.tree = true := by decide +kernel

def entry10 : Entry := ⟨17,0,2,(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),(.cut 0 1126 (.cut 0 1089 (.cell 17) (.cut 4 3100 (.cell 47) (.cell 48))) (.cell 18))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry10_checked : runs bases entry10.box entry10.tree = true := by decide +kernel

def entry11 : Entry := ⟨17,4,0,(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3188,3195,3785]),(.cut 0 1160 (.cut 4 3110 (.cut 0 1106 (.cell 25) (.cell 26)) (.cut 1 1650 (.cut 2 3023 (.cut 0 1106 .emptyAcute (.cut 4 3149 (.cell 49) (.tighten (fromArrays #[1106,1600,3013,3013,3149,3149,3740] #[1160,1650,3023,3107,3188,3195,3785]) (proofArrays #[0,1,2,2,4,4,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 3),(.prior 4),(.prior 5),(.prior 6)]) (.cell 50)))) (.tighten (fromArrays #[1053,1600,3023,3023,3110,3113,3740] #[1160,1650,3034,3107,3188,3195,3785]) (proofArrays #[0,1,2,2,4,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 3),(.prior 4),(.prior 5),(.prior 6)]) (.cut 0 1106 .emptyAcute (.cell 51)))) (.cell 19))) (.cell 20))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry11_checked : runs bases entry11.box entry11.tree = true := by decide +kernel

def entry12 : Entry := ⟨17,4,1,(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3188,3195,3785]),(.cut 1 1650 (.cut 0 1126 .emptyAcute (.cell 52)) (.cut 4 3100 (.tighten (fromArrays #[1053,1650,2613,3013,3013,3113,3740] #[1200,1700,3013,3100,3100,3195,3785]) (proofArrays #[0,1,2,3,3,5,6] #[(.prior 0),(.prior 1),(.prior 2),(.prior 4),(.prior 4),(.prior 5),(.prior 6)]) (.cell 21)) (.cell 27)))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry12_checked : runs bases entry12.box entry12.tree = true := by decide +kernel

def entry13 : Entry := ⟨17,4,2,(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3188,3195,3785]),(.cut 0 1126 (.cut 0 1089 (.cell 22) (.cut 4 3100 (.cell 53) (.cell 54))) (.cell 23))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1250000 in
private theorem entry13_checked : runs bases entry13.box entry13.tree = true := by decide +kernel

def entries : List Entry := [entry0, entry1, entry2, entry3, entry4, entry5, entry6, entry7, entry8, entry9, entry10, entry11, entry12, entry13]

theorem every_entry_checked (e : Entry) (h : e∈entries) : runs bases e.box e.tree=true := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry0_checked
  · exact entry1_checked
  · exact entry2_checked
  · exact entry3_checked
  · exact entry4_checked
  · exact entry5_checked
  · exact entry6_checked
  · exact entry7_checked
  · exact entry8_checked
  · exact entry9_checked
  · exact entry10_checked
  · exact entry11_checked
  · exact entry12_checked
  · exact entry13_checked


theorem exact_piece_cover {e : Entry} (h : e∈entries) {r : Fin 7→ℝ}
    (inside : InBox e.box r) (ord : Monotone r) (cap : r 4+r 5≤6376)
    (r0 : 0≤r 0) (r1 : 0≤r 1) (acute : 4000000≤r 0^2+r 1^2) :
    ∃ n<55, InBox (bases n) r :=
  cover_sound (every_entry_checked e h) inside ord cap r0 r1 acute

theorem count_roots : entries.length=14 := by decide +kernel

end A023393LiteralCover
#print axioms A023393LiteralCover.every_entry_checked
#print axioms A023393LiteralCover.exact_piece_cover
#print axioms A023393LiteralCover.count_roots
