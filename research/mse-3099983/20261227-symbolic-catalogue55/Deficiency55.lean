import Lean

/-! Exact three-column obstruction for the 55×55 Lagrange catalogue.
For any five distinct rows, any three distinct fully adjacent columns
and any extra two columns, at most seven of the ten extra cells exist.
The mathematics recording the at-least-three-fully-adjacent observation
is in the accompanying note. -/

namespace WiderSquareGridDeficiency

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def C : Array (List Nat) := #[
  [0,1,2,3,4,5,6,10,12,14,17,22,23,24,25,26,27,28,33,40,45,51,53],
  [0,1,2,3,4,5,6,11,13,16,18,29,30,31,34,37,41,43,44,47,49,52,54],
  [0,1,2,3,8,10,11],
  [0,1,2,3,4,5,6,7,8,9,15,19,20,21,32,35,36,38,39,42,46,48,50],
  [0,2,3,7,8,9,10,12,14,15,17],
  [0,2,3,7,8,9,11,13,15,16,18],
  [0,2,3,10,11,12,13,14,16,17,18],
  [3,4,6,23,24,25,26,29,30,31,43],
  [1,2,4,5,28,34,35],
  [3,4,6,23,24,25,26,32,36,39,46],
  [1,3,4,6,23,29,32],
  [2,4,5,22,27,28,33,35,38,42,50],
  [3,4,6,29,30,31,32,36,39,43,46],
  [0,1,5,6,21,40,44],
  [2,4,5,22,27,28,33,34,37,41,49],
  [0,5,6,19,20,21,40,45,48,51,53],
  [2,4,5,34,35,37,38,41,42,49,50],
  [0,5,6,19,20,21,44,47,48,52,54],
  [0,5,6,40,44,45,47,51,52,53,54],
  [0,10,12,17],
  [2,11,13,16],
  [2,7,9],
  [2,7,9],
  [2,7,8,9],
  [0,12,17],
  [0,11,13,18],
  [2,13,16],
  [3,8,9,15],
  [2,10,12,14],
  [0,7,8,15],
  [2,7,9],
  [2,13,16],
  [3,9,15],
  [2,12,14],
  [0,7,15],
  [3,10,14,17],
  [0,13,18],
  [2,12,14],
  [0,12,17],
  [3,11,16,18],
  [0,12,17],
  [3,9,15],
  [3,14,17],
  [0,7,15],
  [3,16,18],
  [3,9,15],
  [3,14,17],
  [0,7,15],
  [0,13,18],
  [0,13,18],
  [3,16,18],
  [2,12,14],
  [2,13,16],
  [3,14,17],
  [3,16,18]
]

def neighbors (j : Nat) := C[j]!
def fullCols : List (Nat × Nat × Nat) :=
  [(0,1,3), (0,4,6), (0,7,9), (0,11,14), (0,15,18), (1,5,6), (1,7,12), (1,14,16), (1,17,18), (3,4,5), (3,9,12), (3,11,16), (3,15,17)]

def adjacent (i j : Nat) := (neighbors j).contains i

def common (t : Nat × Nat × Nat) : List Nat :=
  (neighbors t.1).filter (fun i => adjacent i t.2.1 && adjacent i t.2.2)

def single (t : Nat × Nat × Nat) (j : Nat) :=
  (common t).filter (fun i => adjacent i j)

def both (t : Nat × Nat × Nat) (j k : Nat) :=
  (common t).filter (fun i => adjacent i j && adjacent i k)

def extra (t : Nat × Nat × Nat) (j : Nat) : Bool :=
  (j != t.1) && (j != t.2.1) && (j != t.2.2)

def valid (t : Nat × Nat × Nat) : Bool :=
  let outs := (List.range 55).filter (extra t)
  let four := outs.filter (fun j => (single t j).length == 4)
  (outs.all (fun j => decide ((single t j).length ≤ 4))) &&
    (four.all (fun j => four.all (fun k =>
      (j == k) || decide ((both t j k).length ≤ 2))))

def within (q n : Nat) (p : Nat → Bool) : Bool :=
  (List.range n).all (fun j => if q ≤ j then p j else true)

def allowable (a b c : Nat) : Bool :=
  if a < b ∧ b < c then
    decide ((common (a,b,c)).length < 5) ||
      fullCols.contains (a,b,c)
  else true

theorem late_has_at_most_four :
    within 19 55 (fun j => decide ((neighbors j).length ≤ 4)) = true := by decide

def triplePrefix (a : Nat) : Bool :=
  (List.range 19).all fun b => (List.range 19).all fun c => allowable a b c

private theorem triplePrefix_0 : triplePrefix 0 = true := by decide
private theorem triplePrefix_1 : triplePrefix 1 = true := by decide
private theorem triplePrefix_2 : triplePrefix 2 = true := by decide
private theorem triplePrefix_3 : triplePrefix 3 = true := by decide
private theorem triplePrefix_4 : triplePrefix 4 = true := by decide
private theorem triplePrefix_5 : triplePrefix 5 = true := by decide
private theorem triplePrefix_6 : triplePrefix 6 = true := by decide
private theorem triplePrefix_7 : triplePrefix 7 = true := by decide
private theorem triplePrefix_8 : triplePrefix 8 = true := by decide
private theorem triplePrefix_9 : triplePrefix 9 = true := by decide
private theorem triplePrefix_10 : triplePrefix 10 = true := by decide
private theorem triplePrefix_11 : triplePrefix 11 = true := by decide
private theorem triplePrefix_12 : triplePrefix 12 = true := by decide
private theorem triplePrefix_13 : triplePrefix 13 = true := by decide
private theorem triplePrefix_14 : triplePrefix 14 = true := by decide
private theorem triplePrefix_15 : triplePrefix 15 = true := by decide
private theorem triplePrefix_16 : triplePrefix 16 = true := by decide
private theorem triplePrefix_17 : triplePrefix 17 = true := by decide
private theorem triplePrefix_18 : triplePrefix 18 = true := by decide

private theorem every_triple_prefix : ∀ i : Nat, i<19 → triplePrefix i = true
  | 0, _ => triplePrefix_0
  | 1, _ => triplePrefix_1
  | 2, _ => triplePrefix_2
  | 3, _ => triplePrefix_3
  | 4, _ => triplePrefix_4
  | 5, _ => triplePrefix_5
  | 6, _ => triplePrefix_6
  | 7, _ => triplePrefix_7
  | 8, _ => triplePrefix_8
  | 9, _ => triplePrefix_9
  | 10, _ => triplePrefix_10
  | 11, _ => triplePrefix_11
  | 12, _ => triplePrefix_12
  | 13, _ => triplePrefix_13
  | 14, _ => triplePrefix_14
  | 15, _ => triplePrefix_15
  | 16, _ => triplePrefix_16
  | 17, _ => triplePrefix_17
  | 18, _ => triplePrefix_18
  | n+19, h => by omega

theorem triple_table : ((List.range 19).all triplePrefix) = true :=
  List.all_eq_true.mpr fun i hi => every_triple_prefix i (List.mem_range.mp hi)

theorem allowed_guards : fullCols.all valid = true := by decide

theorem filter_le_of_subset
    (R S : List Nat) (hn : R.Nodup) (h : R ⊆ S) (p : Nat → Bool) :
    (R.filter p).length ≤ (S.filter p).length := by
  apply List.Nodup.length_le_of_subset (hn.filter _)
  intro x hx
  have hh := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨h hh.1, hh.2⟩

theorem counts_overlap (R : List Nat) (p q : Nat → Bool) :
    (R.filter p).length + (R.filter q).length ≤
      R.length + (R.filter fun i => p i && q i).length := by
  induction R with
  | nil => simp
  | cons x R ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] <;> omega

theorem extra_cells_bound
    (R : List Nat) (hn : R.Nodup) (h5 : R.length = 5)
    (a b c j k : Nat) (hab : a<b) (hbc : b<c)
    (h_a : a<55) (h_b : b<55) (h_c : c<55)
    (hj : j<55) (hk : k<55) (hjk : j≠k)
    (hje : extra (a,b,c) j = true) (hke : extra (a,b,c) k = true)
    (hR : ∀ i ∈ R, adjacent i a = true ∧ adjacent i b = true ∧ adjacent i c = true) :
    (R.filter fun i => adjacent i j).length +
      (R.filter fun i => adjacent i k).length ≤ 7 := by
  have toAll {x : Nat} (hx : x<55) (hs : R ⊆ neighbors x) : x<19 := by
    have hl : 5 ≤ (neighbors x).length := h5 ▸ hn.length_le_of_subset hs
    by_cases hh : x < 19
    · exact hh
    · have hh' : 19 ≤ x := by omega
      have hb := (List.all_eq_true.mp late_has_at_most_four) x (List.mem_range.mpr hx)
      have hf : (neighbors x).length ≤ 4 := by
        apply of_decide_eq_true
        simpa only [hh', if_true] using hb
      omega
  have Ra : R ⊆ neighbors a := by
    intro i hi
    exact List.contains_iff_mem.mp (hR i hi).1
  have Rb : R ⊆ neighbors b := by
    intro i hi
    exact List.contains_iff_mem.mp (hR i hi).2.1
  have Rc : R ⊆ neighbors c := by
    intro i hi
    exact List.contains_iff_mem.mp (hR i hi).2.2
  let T : Nat × Nat × Nat := (a,b,c)
  let S := common T
  have Rsub : R ⊆ S := by
    intro i hi
    have z := hR i hi
    exact List.mem_filter.mpr ⟨Ra hi, Bool.and_eq_true_iff.mpr ⟨z.2.1,z.2.2⟩⟩
  have hS : 5 ≤ S.length := h5 ▸ hn.length_le_of_subset Rsub
  have a19 := toAll h_a Ra
  have b19 := toAll h_b Rb
  have c19 := toAll h_c Rc
  have H1 := (List.all_eq_true.mp triple_table) a (List.mem_range.mpr a19)
  have H2 := (List.all_eq_true.mp H1) b (List.mem_range.mpr b19)
  have H3 := (List.all_eq_true.mp H2) c (List.mem_range.mpr c19)
  have hT : T ∈ fullCols := by
    have H4 : (decide (S.length < 5) || fullCols.contains T) = true := by
      simpa only [allowable, hab, hbc, and_self, if_true, S, T] using H3
    have H5 : ¬S.length<5 := by omega
    have H6 : fullCols.contains T = true := by simpa [H5] using H4
    exact List.contains_iff_mem.mp H6
  have G := (List.all_eq_true.mp allowed_guards) T hT
  let outs := (List.range 55).filter (extra T)
  let four := outs.filter (fun x => (single T x).length == 4)
  have G' : ((outs.all (fun x => decide ((single T x).length ≤ 4))) &&
       (four.all (fun x => four.all (fun y =>
          (x == y) || decide ((both T x y).length ≤ 2))))) = true := G
  obtain ⟨G1,G2⟩ := Bool.and_eq_true_iff.mp G'
  have mj : j∈outs := List.mem_filter.mpr ⟨List.mem_range.mpr hj,hje⟩
  have mk : k∈outs := List.mem_filter.mpr ⟨List.mem_range.mpr hk,hke⟩
  have hsj : (single T j).length ≤ 4 :=
    of_decide_eq_true ((List.all_eq_true.mp G1) j mj)
  have hsk : (single T k).length ≤ 4 :=
    of_decide_eq_true ((List.all_eq_true.mp G1) k mk)
  have qj : (R.filter fun i => adjacent i j).length ≤ (single T j).length :=
    filter_le_of_subset R S hn Rsub (fun i => adjacent i j)
  have qk : (R.filter fun i => adjacent i k).length ≤ (single T k).length :=
    filter_le_of_subset R S hn Rsub (fun i => adjacent i k)
  by_cases ej : (single T j).length = 4
  · by_cases ek : (single T k).length = 4
    · have fj : j∈four := List.mem_filter.mpr ⟨mj,by simp [ej]⟩
      have fk : k∈four := List.mem_filter.mpr ⟨mk,by simp [ek]⟩
      have D1 := (List.all_eq_true.mp G2) j fj
      have D2 := (List.all_eq_true.mp D1) k fk
      have D3 : (both T j k).length ≤ 2 := by
        apply of_decide_eq_true
        simpa [hjk] using D2
      have qjk : (R.filter fun i => adjacent i j && adjacent i k).length ≤ (both T j k).length :=
        filter_le_of_subset R S hn Rsub (fun i => adjacent i j && adjacent i k)
      have qq := counts_overlap R (fun i => adjacent i j) (fun i => adjacent i k)
      omega
    · omega
  · omega

def testRows : List Nat := [0,1,2,3,4]
def testCols : List Nat := [0,1,2,3,4]
theorem at_least_22_example :
    ((testCols.map fun j => (testRows.filter fun i => adjacent i j).length).foldl Nat.add 0) = 22 := by decide

def tally (R : List Nat) (j : Nat) : Nat :=
  (R.filter fun i => adjacent i j).length

theorem tally_cap (R : List Nat) (h5 : R.length=5) (j : Nat) : tally R j ≤ 5 := by
  have h : (R.filter fun i => adjacent i j).length ≤ R.length :=
    (List.filter_sublist).length_le
  rwa [h5] at h

theorem tally_full (R : List Nat) (h5 : R.length=5) (j : Nat)
    (h : tally R j=5) : ∀ i ∈ R, adjacent i j = true := by
  have hs : (R.filter fun i => adjacent i j).Sublist R := List.filter_sublist
  have H : (R.filter fun i => adjacent i j) = R :=
    hs.eq_of_length (h.trans h5.symm)
  intro i hi
  have hi' : i ∈ R.filter (fun i => adjacent i j) := H.symm ▸ hi
  exact (List.mem_filter.mp hi').2

theorem extra_of_ne (a b c j : Nat) (ha : j≠a) (hb : j≠b) (hc : j≠c) :
    extra (a,b,c) j = true := by simp [extra,ha,hb,hc]

theorem from_three_full
    (R : List Nat) (hn : R.Nodup) (h5 : R.length=5)
    (a b c j k : Nat) (hab : a<b) (hbc : b<c)
    (ha : a<55) (hb : b<55) (hc : c<55) (hj : j<55) (hk : k<55)
    (hjk : j≠k) (hj1 : j≠a) (hj2 : j≠b) (hj3 : j≠c)
    (hk1 : k≠a) (hk2 : k≠b) (hk3 : k≠c) :
    tally R a = 5 → tally R b = 5 → tally R c = 5 → tally R j + tally R k ≤ 7 := by
  intro ta tb tc
  exact extra_cells_bound R hn h5 a b c j k hab hbc ha hb hc hj hk hjk
    (extra_of_ne a b c j hj1 hj2 hj3) (extra_of_ne a b c k hk1 hk2 hk3)
    (fun i hi => ⟨tally_full R h5 a ta i hi,tally_full R h5 b tb i hi,tally_full R h5 c tc i hi⟩)

theorem no_box_over_22 (R : List Nat) (hn : R.Nodup) (h5 : R.length=5)
    (c0 c1 c2 c3 c4 : Nat)
    (h01 : c0<c1) (h12 : c1<c2) (h23 : c2<c3) (h34 : c3<c4) (h4 : c4<55) :
    tally R c0 + tally R c1 + tally R c2 + tally R c3 + tally R c4 ≤ 22 := by
  have b0 := tally_cap R h5 c0
  have b1 := tally_cap R h5 c1
  have b2 := tally_cap R h5 c2
  have b3 := tally_cap R h5 c3
  have b4 := tally_cap R h5 c4
  have t012 := from_three_full R hn h5 c0 c1 c2 c3 c4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t013 := from_three_full R hn h5 c0 c1 c3 c2 c4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t014 := from_three_full R hn h5 c0 c1 c4 c2 c3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t023 := from_three_full R hn h5 c0 c2 c3 c1 c4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t024 := from_three_full R hn h5 c0 c2 c4 c1 c3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t034 := from_three_full R hn h5 c0 c3 c4 c1 c2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t123 := from_three_full R hn h5 c1 c2 c3 c0 c4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t124 := from_three_full R hn h5 c1 c2 c4 c0 c3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t134 := from_three_full R hn h5 c1 c3 c4 c0 c2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t234 := from_three_full R hn h5 c2 c3 c4 c0 c1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms tally_cap
#print axioms tally_full
#print axioms extra_of_ne
#print axioms from_three_full
#print axioms no_box_over_22

#print axioms late_has_at_most_four
#print axioms triple_table
#print axioms allowed_guards
#print axioms filter_le_of_subset
#print axioms counts_overlap
#print axioms extra_cells_bound
#print axioms at_least_22_example

end WiderSquareGridDeficiency
