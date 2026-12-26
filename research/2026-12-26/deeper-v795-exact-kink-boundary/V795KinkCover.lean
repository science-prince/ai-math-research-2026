import V788Structure

namespace A023393KinkCover
open A023393LiteralCover

def clamp (b : RadiusBox) (k : Nat) : RadiusBox :=
  ⟨fun i=>if 2+k≤i.val ∧ i.val<6 then max (b.lo i) 3013 else b.lo i,
   fun i=>if 2≤i.val ∧ i.val<2+k then min (b.hi i) 3013 else b.hi i⟩

def allFin : List (Fin 7) := List.finRange 7

def norm (b : RadiusBox) : RadiusBox :=
  ⟨fun i=>((allFin.filter (·≤i)).foldl (fun z j=>max z (b.lo j)) (b.lo i)),
   fun i=>((allFin.filter (i≤·)).foldl (fun z j=>min z (b.hi j)) (b.hi i))⟩

def normalizedPiece (b : RadiusBox) (k : Nat) : RadiusBox :=
  norm (clamp b k)

private theorem fold_left_max {α} {m : ℝ} (l : List α) (f : α → Nat) (z : Nat)
    (hz : (z:ℝ)≤m) (h : ∀ i∈l,(f i:ℝ)≤m) :
    ((l.foldl (fun a i=>max a (f i)) z:Nat):ℝ)≤m := by
  induction l generalizing z with
  | nil => exact hz
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Nat.cast_max]
      exact max_le hz (h j List.mem_cons_self)
    · exact fun i hi=>h i (List.mem_cons_of_mem _ hi)

private theorem fold_left_min {α} {m : ℝ} (l : List α) (f : α → Nat) (z : Nat)
    (hz : m≤(z:ℝ)) (h : ∀ i∈l,m≤(f i:ℝ)) :
    m≤((l.foldl (fun a i=>min a (f i)) z:Nat):ℝ) := by
  induction l generalizing z with
  | nil => exact hz
  | cons j js ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Nat.cast_min]
      exact le_min hz (h j List.mem_cons_self)
    · exact fun i hi=>h i (List.mem_cons_of_mem _ hi)

theorem ordered_box_normalization {b : RadiusBox} {r : Fin 7 → ℝ}
    (B : InBox b r) (O : Monotone r) :
    InBox (norm b) r := by
  intro i
  constructor
  · apply fold_left_max _ b.lo _ (B i).1
    intro j hj
    have G : j≤i := of_decide_eq_true ((List.mem_filter.mp hj).2)
    exact (B j).1.trans (O G)
  · apply fold_left_min _ b.hi _ (B i).2
    intro j hj
    have G : i≤j := of_decide_eq_true ((List.mem_filter.mp hj).2)
    exact (O G).trans (B j).2

theorem apply_threshold {b : RadiusBox} {r : Fin 7 → ℝ} {k : Nat}
    (B : InBox b r) (O : Monotone r)
    (low : ∀ i:Fin 7,2≤i.val → i.val<2+k → r i≤3013)
    (high : ∀ i:Fin 7,2+k≤i.val → i.val<6 → 3013≤r i) :
    InBox (normalizedPiece b k) r := by
  apply ordered_box_normalization _ O
  intro i
  constructor
  · by_cases h : 2+k≤i.val ∧ i.val<6
    · change ((if 2+k≤i.val ∧ i.val<6 then max (b.lo i) 3013 else b.lo i:Nat):ℝ)≤r i
      rw [if_pos h,Nat.cast_max]
      exact max_le (B i).1 (by simpa only [Nat.cast_ofNat] using high i h.1 h.2)
    · simpa only [clamp,if_neg h] using (B i).1
  · by_cases h : 2≤i.val ∧ i.val<2+k
    · change r i≤((if 2≤i.val ∧ i.val<2+k then min (b.hi i) 3013 else b.hi i:Nat):ℝ)
      rw [if_pos h,Nat.cast_min]
      exact le_min (B i).2 (by simpa only [Nat.cast_ofNat] using low i h.1 h.2)
    · simpa only [clamp,if_neg h] using (B i).2

theorem four_closed_prefixes {b : RadiusBox} {r : Fin 7 → ℝ}
    (B : InBox b r) (O : Monotone r) (last : 3013≤r 5) :
    ∃ k<4, InBox (normalizedPiece b k) r := by
  by_cases u2 : 3013≤r 2
  · refine ⟨0,by decide,apply_threshold B O ?_ ?_⟩
    · intro i a b
      omega
    · intro i a _
      exact u2.trans (O (by exact a))
  by_cases u3 : 3013≤r 3
  · refine ⟨1,by decide,apply_threshold B O ?_ ?_⟩
    · intro i a b
      exact (le_of_not_ge u2).trans' (O (show i≤2 by exact Nat.le_of_lt_succ b))
    · intro i a _
      exact u3.trans (O (by exact a))
  by_cases u4 : 3013≤r 4
  · refine ⟨2,by decide,apply_threshold B O ?_ ?_⟩
    · intro i a b
      exact (O (show i≤3 by exact Nat.le_of_lt_succ b)).trans (le_of_not_ge u3)
    · intro i a _
      exact u4.trans (O (by exact a))
  · refine ⟨3,by decide,apply_threshold B O ?_ ?_⟩
    · intro i a b
      exact (O (show i≤4 by exact Nat.le_of_lt_succ b)).trans (le_of_not_ge u4)
    · intro i a _
      exact last.trans (O (by exact a))

structure Root where
  boxIndex : Nat
  shape : Nat
  seam : Nat
  b : RadiusBox
  parts : List RadiusBox

def pieceIsExact (R : Root) (k : Nat) : Bool :=
  match R.parts[k]? with
  | none=>false
  | some b=>boxSame (normalizedPiece R.b k) b

def rootOK (R : Root) : Bool :=
  decide (3013≤R.b.lo 5) && ((List.range 4).all (pieceIsExact R))

theorem literal_part_sound {R : Root} {r : Fin 7 → ℝ}
    (H : rootOK R=true) (B : InBox R.b r) (O : Monotone r) :
    ∃ k<4, ∃ b, R.parts[k]?=some b ∧ InBox b r := by
  have G := Bool.and_eq_true_iff.mp H
  have lower : 3013≤R.b.lo 5 := of_decide_eq_true G.1
  have lowerR : (3013:ℝ)≤(R.b.lo 5:ℝ) := by exact_mod_cast lower
  obtain ⟨k,hk,hB⟩ := four_closed_prefixes B O (lowerR.trans (B 5).1)
  have good := List.all_eq_true.mp G.2 k (List.mem_range.mpr hk)
  unfold pieceIsExact at good
  cases e : R.parts[k]? with
  | none => simp [e] at good
  | some b =>
    exact ⟨k,hk,b,e,in_same_box (by simpa only [e] using good) hB⟩

/-- A closed split is allowed to overlap at exactly 3.013; no boundary can be dropped. -/
theorem common_boundary_allowed {b : RadiusBox} {r : Fin 7 → ℝ}
    (B : InBox b r) (O : Monotone r) (h2 : r 2=3013) :
    InBox (normalizedPiece b 0) r ∧ InBox (normalizedPiece b 1) r := by
  constructor
  · apply apply_threshold B O
    · intro i j k; omega
    · intro i j _
      exact h2.ge.trans (O (by exact j))
  · apply apply_threshold B O
    · intro i _ j
      exact (O (show i≤2 by exact Nat.le_of_lt_succ j)).trans h2.le
    · intro i j _
      have k : (2:Fin 7)≤i := by change 2≤i.val; omega
      exact h2.ge.trans (O k)

end A023393KinkCover
namespace A023393KinkCover
open A023393LiteralCover

def root0 : Root := ⟨0,1,4,(fromArrays #[1053,1600,2750,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2750,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2750,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2750,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root0_checked : rootOK root0=true := by decide +kernel

def root1 : Root := ⟨0,4,4,(fromArrays #[1053,1600,2750,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2750,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2750,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2750,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root1_checked : rootOK root1=true := by decide +kernel

def root2 : Root := ⟨0,9,0,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root2_checked : rootOK root2=true := by decide +kernel

def root3 : Root := ⟨0,9,4,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root3_checked : rootOK root3=true := by decide +kernel

def root4 : Root := ⟨0,12,0,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root4_checked : rootOK root4=true := by decide +kernel

def root5 : Root := ⟨0,12,4,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root5_checked : rootOK root5=true := by decide +kernel

def root6 : Root := ⟨0,14,0,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root6_checked : rootOK root6=true := by decide +kernel

def root7 : Root := ⟨0,14,4,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root7_checked : rootOK root7=true := by decide +kernel

def root8 : Root := ⟨0,17,0,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root8_checked : rootOK root8=true := by decide +kernel

def root9 : Root := ⟨0,17,4,(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1053,1600,3013,3013,3013,3113,3740] #[1200,1700,3034,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,3013,3013,3113,3740] #[1200,1700,3013,3107,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,3013,3113,3740] #[1200,1700,3013,3013,3195,3195,3785]),(fromArrays #[1053,1600,2613,2871,2871,3113,3740] #[1200,1700,3013,3013,3013,3195,3785])]⟩

private theorem root9_checked : rootOK root9=true := by decide +kernel

def root10 : Root := ⟨2,3,4,(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),[(fromArrays #[1263,1483,3013,3013,3013,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,3013,3013,3113,3740] #[1341,1550,3013,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,3013,3113,3740] #[1341,1550,3013,3013,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3013,3013,3013,3195,3785])]⟩

private theorem root10_checked : rootOK root10=true := by decide +kernel

def root11 : Root := ⟨2,4,4,(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),[(fromArrays #[1263,1483,3013,3013,3013,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,3013,3013,3113,3740] #[1341,1550,3013,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,3013,3113,3740] #[1341,1550,3013,3013,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3013,3013,3013,3195,3785])]⟩

private theorem root11_checked : rootOK root11=true := by decide +kernel

def root12 : Root := ⟨2,5,4,(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),[(fromArrays #[1263,1483,3013,3013,3013,3113,3740] #[1341,1550,3034,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,3013,3013,3113,3740] #[1341,1550,3013,3107,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,3013,3113,3740] #[1341,1550,3013,3013,3195,3195,3785]),(fromArrays #[1263,1483,2193,2871,2871,3113,3740] #[1341,1550,3013,3013,3013,3195,3785])]⟩

private theorem root12_checked : rootOK root12=true := by decide +kernel

def root13 : Root := ⟨3,1,0,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root13_checked : rootOK root13=true := by decide +kernel

def root14 : Root := ⟨3,1,4,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root14_checked : rootOK root14=true := by decide +kernel

def root15 : Root := ⟨3,4,0,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root15_checked : rootOK root15=true := by decide +kernel

def root16 : Root := ⟨3,4,4,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root16_checked : rootOK root16=true := by decide +kernel

def root17 : Root := ⟨3,9,4,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root17_checked : rootOK root17=true := by decide +kernel

def root18 : Root := ⟨3,12,0,(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),[(fromArrays #[1200,1550,3013,3013,3013,3113,3740] #[1420,1700,3034,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,3013,3013,3113,3740] #[1420,1700,3013,3107,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,3013,3113,3740] #[1420,1700,3013,3013,3195,3195,3785]),(fromArrays #[1200,1550,2613,2871,2871,3113,3740] #[1420,1700,3013,3013,3013,3195,3785])]⟩

private theorem root18_checked : rootOK root18=true := by decide +kernel

def sourceRoots : List Root := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18]

private theorem all_roots_ok : sourceRoots.all rootOK=true := by
  simp only [sourceRoots,List.all_cons,List.all_nil,Bool.and_self,root0_checked,root1_checked,root2_checked,root3_checked,root4_checked,root5_checked,root6_checked,root7_checked,root8_checked,root9_checked,root10_checked,root11_checked,root12_checked,root13_checked,root14_checked,root15_checked,root16_checked,root17_checked,root18_checked]


theorem exact_defined_prefix_coverage {R : Root} {r : Fin 7→ℝ}
    (Rsource : R∈sourceRoots) (B : InBox R.b r) (O : Monotone r) :
    ∃ k<4, ∃ b, R.parts[k]?=some b ∧ InBox b r :=
  literal_part_sound (List.all_eq_true.mp all_roots_ok R Rsource) B O

theorem exact_kink_census : sourceRoots.length=19 ∧ (sourceRoots.flatMap (·.parts)).length=76 :=
  by decide +kernel

end A023393KinkCover
#print axioms A023393KinkCover.four_closed_prefixes
#print axioms A023393KinkCover.common_boundary_allowed
#print axioms A023393KinkCover.exact_defined_prefix_coverage
#print axioms A023393KinkCover.exact_kink_census

