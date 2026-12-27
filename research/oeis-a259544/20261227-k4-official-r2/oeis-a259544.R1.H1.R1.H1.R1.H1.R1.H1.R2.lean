import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1

/-!
The finite (7,8) distinct-means lower bounds.

Normalize by translation and, at eight points, orient the unequal outer gaps.
A six-point admissible middle segment has diameter at least 31 by the parent
reduction. Split the eight-point width into three bands and retain only means
of subsets of size at most four. This yields an empty first band and two
explicit survivor lists. The concrete survivors are excluded by exact
cross-products in the implication below; the hypotheses concern only their
finite low-cardinality classification. This is different from testing
pairs supported on a union of at most six positions.
-/

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2

open scoped BigOperators
open OMA.S_oeis_a259544

def H1 : Prop :=
  ∀ b c d x y z : Nat, [0,b,c,d,x,y,z].Pairwise (· < ·) →
    2*d≤z → z≤62 → ¬ (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z] → v.Sublist [0,b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)

def H2 : Prop :=
  ∀ b c d x y z w : Nat,
    0 < b → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → 63≤z → b+31≤z → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False

def H3 : Prop :=
  ∀ b c d x y z w : Nat,
    0 < b → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → 63≤z → b+31≤z → 119≤w → w≤123 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) →
    [0,b,c,d,x,y,z,w] = [0,5,6,27,47,101,111,119] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,64,96,106,112,120] ∨
    [0,b,c,d,x,y,z,w] = [0,6,49,96,97,109,112,120] ∨
    [0,b,c,d,x,y,z,w] = [0,3,13,19,39,51,115,120] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,68,96,110,116,120] ∨
    [0,b,c,d,x,y,z,w] = [0,1,10,41,95,97,115,121] ∨
    [0,b,c,d,x,y,z,w] = [0,2,6,26,54,107,119,122] ∨
    [0,b,c,d,x,y,z,w] = [0,4,10,24,52,108,111,123] ∨
    [0,b,c,d,x,y,z,w] = [0,2,9,78,92,93,119,123]

def H4 : Prop :=
  ∀ b c d x y z w : Nat,
    0 < b → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → 63≤z → b+31≤z → 124≤w → w≤126 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) →
    [0,b,c,d,x,y,z,w] = [0,6,10,45,48,107,112,124] ∨
    [0,b,c,d,x,y,z,w] = [0,1,11,42,58,102,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,1,63,90,100,108,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,3,19,81,92,118,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,2,12,32,80,96,101,125] ∨
    [0,b,c,d,x,y,z,w] = [0,5,12,29,45,93,111,125] ∨
    [0,b,c,d,x,y,z,w] = [0,6,11,35,45,105,113,125] ∨
    [0,b,c,d,x,y,z,w] = [0,8,15,47,83,99,113,125] ∨
    [0,b,c,d,x,y,z,w] = [0,8,26,36,56,111,116,125] ∨
    [0,b,c,d,x,y,z,w] = [0,2,18,32,60,116,119,125] ∨
    [0,b,c,d,x,y,z,w] = [0,3,65,93,107,119,120,125] ∨
    [0,b,c,d,x,y,z,w] = [0,2,6,24,41,92,101,126] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,22,76,82,106,126] ∨
    [0,b,c,d,x,y,z,w] = [0,6,22,42,43,115,118,126] ∨
    [0,b,c,d,x,y,z,w] = [0,2,9,79,94,112,122,126]

theorem shift (s : List Nat) (a : Nat) (lo : ∀ x ∈ s, a ≤ x) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.map (fun x => x - a)) → v.Sublist (s.map (fun x => x - a)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, a ≤ x) :
      (v.map (fun x => x - a)).sum + a * v.length = v.sum := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  apply congrArg _
  apply h _ _ f g lu lv
  rw [←eq i (fun x hx => lo x (f.subset hx)),←eq j (fun x hx => lo x (g.subset hx)),
    Nat.add_mul,Nat.add_mul,e,Nat.mul_assoc a i.length j.length,
    Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length]

theorem reflect (s : List Nat) (a : Nat) (up : ∀ x ∈ s, x ≤ a) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.reverse.map (fun x => a - x)) → v.Sublist (s.reverse.map (fun x => a - x)) →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have eq (v : List Nat) (u : ∀ x ∈ v, x ≤ a) :
      (v.map (fun x => a - x)).sum + v.sum = a * v.length := by
    induction v with
    | nil => simp
    | cons y t ih =>
      have b := u y List.mem_cons_self
      have l := ih (fun x hx => u x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,List.sum_cons]
      omega
  intro u v hu hv lu lv e
  obtain ⟨i,f,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨j,g,rfl⟩ := List.sublist_map_iff.mp hv
  rw [List.length_map] at lu lv
  rw [List.length_map,List.length_map] at e
  have L := congrArg (fun q => q * j.length) (eq i (fun x hx =>
    up x (List.mem_reverse.mp (f.subset hx))))
  have R := congrArg (fun q => q * i.length) (eq j (fun x hx =>
    up x (List.mem_reverse.mp (g.subset hx))))
  rw [Nat.add_mul,Nat.mul_assoc a i.length j.length,e] at L
  rw [Nat.add_mul,Nat.mul_assoc a j.length i.length,Nat.mul_comm j.length i.length] at R
  have rev : i.reverse = j.reverse := by
    apply h _ _ (List.sublist_reverse_iff.mp f) (List.sublist_reverse_iff.mp g)
    · rwa [List.length_reverse]
    · rwa [List.length_reverse]
    · rw [List.length_reverse,List.length_reverse,List.sum_reverse,List.sum_reverse]
      omega
  have := congrArg List.reverse rev
  rw [List.reverse_reverse,List.reverse_reverse] at this
  rw [this]

theorem restrict {s t : List Nat} (f : t.Sublist s) (h : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : (∀ u v : List Nat, u.Sublist t → v.Sublist t →
    0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) :=
  fun u v i j => h u v (i.trans f) (j.trans f)

set_option maxHeartbeats 800000 in
theorem diameter7 (triangle : H1) {a b c d x y z : Nat}
    (ord : [a,b,c,d,x,y,z].Pairwise (· < ·)) (good : (∀ u v : List Nat, u.Sublist [a,b,c,d,x,y,z] → v.Sublist [a,b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : a + 63 ≤ z := by
  simp at ord
  by_cases high : a + 63 ≤ z
  · exact high
  by_cases left : 2 * d ≤ a + z
  · have h := shift _ a (show ∀ i ∈ [a,b,c,d,x,y,z], a ≤ i by simp;omega) good
    change (∀ u v : List Nat, u.Sublist [a - a,b - a,c - a,d - a,x - a,y - a,z - a] → v.Sublist [a - a,b - a,c - a,d - a,x - a,y - a,z - a] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) at h
    rw [Nat.sub_self] at h
    exact (triangle _ _ _ _ _ _ (by simp;omega) (by omega) (by omega) h).elim
  · have h := reflect _ z (show ∀ i ∈ [a,b,c,d,x,y,z], i ≤ z by simp;omega) good
    change (∀ u v : List Nat, u.Sublist [z - z,z - y,z - x,z - d,z - c,z - b,z - a] → v.Sublist [z - z,z - y,z - x,z - d,z - c,z - b,z - a] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) at h
    rw [Nat.sub_self] at h
    exact (triangle _ _ _ _ _ _ (by simp;omega) (by omega) (by omega) h).elim


theorem uncons {s : List Nat} {n : Nat} (h : s.length = n + 1) :
    ∃ a t, s = a::t ∧ t.length = n := by
  cases s with
  | nil => simp at h
  | cons a t => exact ⟨a,t,rfl,Nat.succ.inj h⟩

theorem lower7 (hyp : H1) {s : List Nat} {m : Nat} (len : s.length = 7)
    (ord : s.Pairwise (· < ·)) (good : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) (bd : ∀ x ∈ s, 0 < x ∧ x ≤ m) :
    64 ≤ m := by
  obtain ⟨a,s1,rfl,len1⟩ := uncons len
  obtain ⟨b,s2,rfl,len2⟩ := uncons len1
  obtain ⟨c,s3,rfl,len3⟩ := uncons len2
  obtain ⟨d,s4,rfl,len4⟩ := uncons len3
  obtain ⟨x,s5,rfl,len5⟩ := uncons len4
  obtain ⟨y,s6,rfl,len6⟩ := uncons len5
  obtain ⟨z,s7,rfl,len7⟩ := uncons len6
  have emp := List.eq_nil_of_length_eq_zero len7
  subst s7
  have wide := diameter7 hyp ord good
  have lo := (bd _ List.mem_cons_self).1
  have hi := (bd z (by simp)).2
  omega



private theorem excludeTicketGroup3 {b c d x y z w : Nat}
    (good : (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v))
    (listed :
      [0,b,c,d,x,y,z,w] = [0,5,6,27,47,101,111,119] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,64,96,106,112,120] ∨
    [0,b,c,d,x,y,z,w] = [0,6,49,96,97,109,112,120] ∨
    [0,b,c,d,x,y,z,w] = [0,3,13,19,39,51,115,120] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,68,96,110,116,120] ∨
    [0,b,c,d,x,y,z,w] = [0,1,10,41,95,97,115,121] ∨
    [0,b,c,d,x,y,z,w] = [0,2,6,26,54,107,119,122] ∨
    [0,b,c,d,x,y,z,w] = [0,4,10,24,52,108,111,123] ∨
    [0,b,c,d,x,y,z,w] = [0,2,9,78,92,93,119,123]) : False := by
  rcases listed with row0 | row1 | row2 | row3 | row4 | row5 | row6 | row7 | row8
  · rw [row0] at good
    have e := good [5,101] [0,6,47,101,111] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([5,101] : List Nat) ≠ [0,6,47,101,111]) e
  · rw [row1] at good
    have e := good [3,15,64,106,112] [0,120] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([3,15,64,106,112] : List Nat) ≠ [0,120]) e
  · rw [row2] at good
    have e := good [6,49,96,97,112] [0,96,120] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([6,49,96,97,112] : List Nat) ≠ [0,96,120]) e
  · rw [row3] at good
    have e := good [19,51] [0,3,13,39,120] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([19,51] : List Nat) ≠ [0,3,13,39,120]) e
  · rw [row4] at good
    have e := good [68] [3,15,96,110,116] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([68] : List Nat) ≠ [3,15,96,110,116]) e
  · rw [row5] at good
    have e := good [0,41,115] [0,1,41,97,121] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,41,115] : List Nat) ≠ [0,1,41,97,121]) e
  · rw [row6] at good
    have e := good [2,107,119] [6,26,107,119,122] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([2,107,119] : List Nat) ≠ [6,26,107,119,122]) e
  · rw [row7] at good
    have e := good [10,108] [0,24,52,108,111] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([10,108] : List Nat) ≠ [0,24,52,108,111]) e
  · rw [row8] at good
    have e := good [9,78,93] [2,9,78,92,119] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([9,78,93] : List Nat) ≠ [2,9,78,92,119]) e

private theorem excludeTicketGroup4 {b c d x y z w : Nat}
    (good : (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v))
    (listed :
      [0,b,c,d,x,y,z,w] = [0,6,10,45,48,107,112,124] ∨
    [0,b,c,d,x,y,z,w] = [0,1,11,42,58,102,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,1,63,90,100,108,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,3,19,81,92,118,120,124] ∨
    [0,b,c,d,x,y,z,w] = [0,2,12,32,80,96,101,125] ∨
    [0,b,c,d,x,y,z,w] = [0,5,12,29,45,93,111,125] ∨
    [0,b,c,d,x,y,z,w] = [0,6,11,35,45,105,113,125] ∨
    [0,b,c,d,x,y,z,w] = [0,8,15,47,83,99,113,125] ∨
    [0,b,c,d,x,y,z,w] = [0,8,26,36,56,111,116,125] ∨
    [0,b,c,d,x,y,z,w] = [0,2,18,32,60,116,119,125] ∨
    [0,b,c,d,x,y,z,w] = [0,3,65,93,107,119,120,125] ∨
    [0,b,c,d,x,y,z,w] = [0,2,6,24,41,92,101,126] ∨
    [0,b,c,d,x,y,z,w] = [0,3,15,22,76,82,106,126] ∨
    [0,b,c,d,x,y,z,w] = [0,6,22,42,43,115,118,126] ∨
    [0,b,c,d,x,y,z,w] = [0,2,9,79,94,112,122,126]) : False := by
  rcases listed with row0 | row1 | row2 | row3 | row4 | row5 | row6 | row7 | row8 | row9 | row10 | row11 | row12 | row13 | row14
  · rw [row0] at good
    have e := good [0,112] [6,10,45,107,112] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,112] : List Nat) ≠ [6,10,45,107,112]) e
  · rw [row1] at good
    have e := good [42,120] [1,58,102,120,124] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([42,120] : List Nat) ≠ [1,58,102,120,124]) e
  · rw [row2] at good
    have e := good [63] [0,1,90,100,124] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([63] : List Nat) ≠ [0,1,90,100,124]) e
  · rw [row3] at good
    have e := good [0,19,81,92,118] [0,124] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,19,81,92,118] : List Nat) ≠ [0,124]) e
  · rw [row4] at good
    have e := good [0,96] [0,2,12,101,125] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,96] : List Nat) ≠ [0,2,12,101,125]) e
  · rw [row5] at good
    have e := good [5,93] [0,12,29,93,111] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([5,93] : List Nat) ≠ [0,12,29,93,111]) e
  · rw [row6] at good
    have e := good [35] [0,6,11,45,113] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([35] : List Nat) ≠ [0,6,11,45,113]) e
  · rw [row7] at good
    have e := good [47] [0,8,15,99,113] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([47] : List Nat) ≠ [0,8,15,99,113]) e
  · rw [row8] at good
    have e := good [56] [0,8,36,111,125] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([56] : List Nat) ≠ [0,8,36,111,125]) e
  · rw [row9] at good
    have e := good [18,116] [2,32,60,116,125] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([18,116] : List Nat) ≠ [2,32,60,116,125]) e
  · rw [row10] at good
    have e := good [0,120] [0,3,65,107,125] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,120] : List Nat) ≠ [0,3,65,107,125]) e
  · rw [row11] at good
    have e := good [2,92] [0,2,6,101,126] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([2,92] : List Nat) ≠ [0,2,6,101,126]) e
  · rw [row12] at good
    have e := good [22,76] [0,15,22,82,126] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([22,76] : List Nat) ≠ [0,15,22,82,126]) e
  · rw [row13] at good
    have e := good [0,126] [6,22,43,118,126] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,126] : List Nat) ≠ [6,22,43,118,126]) e
  · rw [row14] at good
    have e := good [0,2,79,112,122] [0,126] (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact (by decide : ([0,2,79,112,122] : List Nat) ≠ [0,126]) e

private theorem canonicalFalse (side7 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (six : ∀ b c d x y z : Nat, [b,c,d,x,y,z].Pairwise (· < ·) →
      (∀ u v : List Nat, u.Sublist [b,c,d,x,y,z] → v.Sublist [b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) → b+31≤z) {b c d x y z w : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hi : w≤126) (left : b+z<w)
    (good : (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : False := by
  have p : [0,b,c,d,x,y,z].Sublist [0,b,c,d,x,y,z,w] :=
    List.sublist_append_left [0,b,c,d,x,y,z] [w]
  have q : [b,c,d,x,y,z].Sublist [0,b,c,d,x,y,z,w] :=
    List.Sublist.cons 0 (List.sublist_append_left [b,c,d,x,y,z] [w])
  have h7 : 63≤z := diameter7 side7 (a:=0) (by simp; omega) (restrict p good)
  have h6 := six b c d x y z (by simp; omega) (restrict q good)
  have small : (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) :=
    fun u v hu hv a b _ _ => good u v hu hv a b
  rcases ord with ⟨h0,hbc,hcd,hdx,hxy,hyz,hzw⟩
  by_cases first : w≤118
  · exact h2 b c d x y z w h0 hbc hcd hdx hxy hyz hzw left h7 h6 first small
  · by_cases second : w≤123
    · exact excludeTicketGroup3 good (h3 _ _ _ _ _ _ _ h0 hbc hcd hdx hxy hyz hzw
        left h7 h6 (by omega) second small)
    · exact excludeTicketGroup4 good (h4 _ _ _ _ _ _ _ h0 hbc hcd hdx hxy hyz hzw
        left h7 h6 (by omega) hi small)

private theorem noNormEight (side7 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (six : ∀ b c d x y z : Nat, [b,c,d,x,y,z].Pairwise (· < ·) →
      (∀ u v : List Nat, u.Sublist [b,c,d,x,y,z] → v.Sublist [b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) → b+31≤z) {b c d x y z w : Nat}
    (ord : 0 < b ∧ b < c ∧ c < d ∧ d < x ∧ x < y ∧ y < z ∧ z < w)
    (hi : w≤126) (good : (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : False := by
  by_cases left : b+z<w
  · exact canonicalFalse side7 h2 h3 h4 six ord hi left good
  by_cases tie : b+z=w
  · let s := [0,b,c,d,x,y,z,w]
    have p : [0,w].Sublist s :=
      List.Sublist.cons_cons _ (List.singleton_sublist.mpr (by simp))
    have q : [b,z].Sublist s :=
      List.Sublist.cons _ (List.Sublist.cons_cons _ (List.singleton_sublist.mpr (by simp)))
    have e := good _ _ p q (by simp) (by simp) (by simp [tie])
    have e0 := (List.cons.inj e).1
    omega
  · have flip := reflect [0,b,c,d,x,y,z,w] w (by
      intro u h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega) good
    have fo : 0 < w-z ∧ w-z < w-y ∧ w-y < w-x ∧ w-x < w-d ∧
        w-d < w-c ∧ w-c < w-b ∧ w-b < w :=
      ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      List.map_cons,List.map_nil,Nat.sub_self,Nat.sub_zero] at flip
    exact canonicalFalse side7 h2 h3 h4 six fo hi (by omega) flip

theorem lowerEightPure (side7 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (six : ∀ b c d x y z : Nat, [b,c,d,x,y,z].Pairwise (· < ·) →
      (∀ u v : List Nat, u.Sublist [b,c,d,x,y,z] → v.Sublist [b,c,d,x,y,z] →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) → b+31≤z) {s : List Nat} {m : Nat}
    (len : s.length = 8) (ord : s.Pairwise (· < ·))
    (good : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
        0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) (bd : ∀ x : Nat, x ∈ s → 0 < x ∧ x ≤ m) : Nat.le 128 m := by
  obtain ⟨a,s1,rfl,n1⟩ := uncons len
  obtain ⟨b,s2,rfl,n2⟩ := uncons n1
  obtain ⟨c,s3,rfl,n3⟩ := uncons n2
  obtain ⟨d,s4,rfl,n4⟩ := uncons n3
  obtain ⟨x,s5,rfl,n5⟩ := uncons n4
  obtain ⟨y,s6,rfl,n6⟩ := uncons n5
  obtain ⟨z,s7,rfl,n7⟩ := uncons n6
  obtain ⟨w,s8,rfl,n8⟩ := uncons n7
  have q := List.eq_nil_of_length_eq_zero n8
  subst s8
  apply Nat.le_of_not_gt
  intro hm
  have amin := (bd _ List.mem_cons_self).1
  have wmax := (bd w (by simp)).2
  simp at ord
  have n := shift [a,b,c,d,x,y,z,w] a
    (by simp; omega) good
  simp only [List.map_cons,List.map_nil,Nat.sub_self] at n
  exact noNormEight side7 h2 h3 h4 six
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩ (by omega) n


private theorem subset_mem (s u : List Nat) (h : u.Sublist s) :
    u ∈ s.foldr (fun x t => t ++ t.map (List.cons x)) ([[]] : List (List Nat)) := by
  induction h with
  | slnil => exact List.mem_cons_self
  | cons a _ ih => rw [List.foldr_cons]; exact List.mem_append.mpr (.inl ih)
  | cons_cons a _ ih =>
    rw [List.foldr_cons]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

private theorem divides840 (k : Nat) (pos : 0<k) (top : k≤8) : k*(840/k)=840 := by
  have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem witnessByKeys (s : List Nat) (l : s.length≤8)
    (checked : let p := s.foldr (fun x t => t ++ t.map (List.cons x)) ([[]] : List (List Nat))
      ((p.filter (fun t => 0 < t.length)).map (fun t => t.sum*(840/t.length))).Nodup) :
    (∀ u v : List Nat, u.Sublist s → v.Sublist s →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  let SS := (s.foldr (fun x t => t ++ t.map (List.cons x)) ([[]] : List (List Nat))).filter
    (fun t => 0<t.length)
  let f := fun t : List Nat => t.sum*(840/t.length)
  have kn : (SS.map f).Nodup := checked
  have ptr : SS.Pairwise (fun a b => f a≠f b) := List.pairwise_map.mp kn
  have hp := List.pairwise_iff_getElem.mp ptr
  intro a b ha hb ap bp same
  have sub (t : List Nat) (h : t.Sublist s) (p : 0<t.length) : t∈SS :=
    List.mem_filter.mpr ⟨subset_mem s t h,decide_eq_true p⟩
  have ah := divides840 a.length ap (Nat.le_trans ha.length_le l)
  have bh := divides840 b.length bp (Nat.le_trans hb.length_le l)
  have s1 : f a*(a.length*b.length) = (a.sum*b.length)*840 := calc
    _ = (a.sum*b.length)*(a.length*(840/a.length)) := by
      dsimp [f]; ac_rfl
    _ = _ := by rw [ah]
  have s2 : f b*(a.length*b.length) = (b.sum*a.length)*840 := calc
    _ = (b.sum*a.length)*(b.length*(840/b.length)) := by
      dsimp [f]; ac_rfl
    _ = _ := by rw [bh]
  have cross : f a=f b := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ap bp)
    (by rw [s1,s2,same])
  obtain ⟨i,hi,ai⟩ := List.getElem_of_mem (sub a ha ap)
  obtain ⟨j,hj,bj⟩ := List.getElem_of_mem (sub b hb bp)
  rcases Nat.lt_trichotomy i j with ht | he | hh
  · exact ((hp i j hi hj ht) (by rw [ai,bj,cross])).elim
  · subst j
    exact ai.symm.trans bj
  · exact ((hp j i hj hi hh) (by rw [ai,bj,cross])).elim

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
private theorem verifiedSevenWitness :
    (∀ u v : List Nat, u.Sublist [1,3,13,16,51,71,75] → v.Sublist [1,3,13,16,51,71,75] →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  apply witnessByKeys _ (by decide)
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 26000000 in
private theorem verifiedEightWitness :
    (∀ u v : List Nat, u.Sublist [1,2,8,31,77,143,154,169] → v.Sublist [1,2,8,31,77,143,154,169] →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  apply witnessByKeys _ (by decide)
  decide +kernel
private theorem sublistsEq {s u v : List Nat} (nd : s.Nodup)
    (hu : u.Sublist s) (hv : v.Sublist s) (eqMem : ∀ j, j∈u ↔ j∈v) : u=v := by
  induction s generalizing u v with
  | nil => rw [List.sublist_nil.mp hu, List.sublist_nil.mp hv]
  | cons x s ih =>
    have h := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp hu with a | ⟨p,rfl,a⟩
    · rcases List.sublist_cons_iff.mp hv with b | ⟨q,rfl,b⟩
      · exact ih h.2 a b eqMem
      · exact (h.1 (a.subset ((eqMem x).mpr List.mem_cons_self))).elim
    · rcases List.sublist_cons_iff.mp hv with b | ⟨q,rfl,b⟩
      · exact (h.1 (b.subset ((eqMem x).mp List.mem_cons_self))).elim
      · apply congrArg (List.cons x)
        apply ih h.2 a b
        intro j
        by_cases he : j=x
        · subst j
          have hp : x ∉ p := fun hx => h.1 (a.subset hx)
          have hq : x ∉ q := fun hx => h.1 (b.subset hx)
          simp [hp,hq]
        · simpa [List.mem_cons, he] using eqMem j

private theorem sumToFinset {l : List Nat} (nd : l.Nodup) :
    (∑ x ∈ l.toFinset, x) = l.sum := by
  simpa using List.sum_toFinset (id : Nat → Nat) nd

private theorem nonemptyToFinset {l : List Nat} (h : 0 < l.length) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => simp at h
  | cons x xs => exact ⟨x,List.mem_toFinset.mpr List.mem_cons_self⟩

theorem goodOfFinset {s : Finset Nat} {l : List Nat} (nd : l.Nodup)
    (inside : ∀ x ∈ l, x∈s) (good : hasDistinctMeans s) : (∀ u v : List Nat, u.Sublist l → v.Sublist l →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  intro u v hu hv nu nv e
  have hud := hu.nodup nd
  have hvd := hv.nodup nd
  have us : u.toFinset ⊆ s := fun _ hx => inside _ (hu.subset (List.mem_toFinset.mp hx))
  have vs : v.toFinset ⊆ s := fun _ hx => inside _ (hv.subset (List.mem_toFinset.mp hx))
  have eq : u.toFinset = v.toFinset :=
    good _ _ us vs (nonemptyToFinset nu) (nonemptyToFinset nv) (by
      rw [sumToFinset hud,sumToFinset hvd,List.toFinset_card_of_nodup hud,
        List.toFinset_card_of_nodup hvd,e])
  apply sublistsEq nd hu hv
  intro x
  exact List.mem_toFinset.symm.trans ((show x∈u.toFinset ↔ x∈v.toFinset by rw [eq]).trans List.mem_toFinset)

private theorem listOfSubset {s : List Nat} (u : Finset Nat) (incl : u ⊆ s.toFinset) :
    ∃ us : List Nat, us.Sublist s ∧ us.toFinset = u := by
  let us := s.filter (fun j => decide (j∈u))
  refine ⟨us, List.filter_sublist, ?_⟩
  apply Finset.ext
  intro j
  simp only [us,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (incl h),h⟩⟩

theorem finsetOfGood {l : List Nat} (nd : l.Nodup) (good : (∀ u v : List Nat, u.Sublist l → v.Sublist l →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    hasDistinctMeans l.toFinset := by
  intro u v inclU inclV nu nv cross
  obtain ⟨us,hs,hu⟩ := listOfSubset u inclU
  obtain ⟨vs,ht,hv⟩ := listOfSubset v inclV
  have cu : us.length = u.card := by rw [← hu,List.toFinset_card_of_nodup (hs.nodup nd)]
  have cv : vs.length = v.card := by rw [← hv,List.toFinset_card_of_nodup (ht.nodup nd)]
  have pu : 0 < us.length := by rw [cu]; exact Finset.card_pos.mpr nu
  have pv : 0 < vs.length := by rw [cv]; exact Finset.card_pos.mpr nv
  have e : us = vs := by
    apply good us vs hs ht pu pv
    calc
      us.sum * vs.length = (∑ x ∈ u, x) * v.card := by
        rw [cv, ← hu, sumToFinset (hs.nodup nd)]
      _ = (∑ x ∈ v, x) * u.card := cross
      _ = vs.sum * us.length := by rw [cu, ← hv, sumToFinset (ht.nodup nd)]
  exact hu.symm.trans ((congrArg List.toFinset e).trans hv)

private theorem arrange (s : Finset Nat) :
    ∃ l : List Nat, l.Pairwise (· < ·) ∧ l.length = s.card ∧ l.toFinset = s := by
  let cmp : Nat → Nat → Bool := fun x y => decide (x ≤ y)
  let l := s.toList.mergeSort cmp
  have trans : ∀ x y z, cmp x y → cmp y z → cmp x z := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ x y, cmp x y || cmp y x := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total
  have perm : l.Perm s.toList := List.mergeSort_perm s.toList cmp
  have inc : l.Pairwise (fun x y => cmp x y = true) := List.pairwise_mergeSort trans total _
  have nd : l.Pairwise (· ≠ ·) := perm.nodup_iff.mpr s.nodup_toList
  refine ⟨l,(inc.and nd).imp (fun h => Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2),
    perm.length_eq.trans (Finset.length_toList s),?_⟩
  apply Finset.ext
  intro x
  exact List.mem_toFinset.trans (perm.mem_iff.trans Finset.mem_toList)

private theorem hasWitness {n m : Nat} {l : List Nat} (nd : l.Nodup)
    (len : l.length = n) (bd : ∀ x : Nat, x ∈ l → 0 < x ∧ x ≤ m) (g : (∀ u v : List Nat, u.Sublist l → v.Sublist l →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) : (∃ S : Finset Nat, S.card = n ∧
      (∀ k∈S, 0 < k ∧ k ≤ m) ∧ hasDistinctMeans S) :=
  ⟨l.toFinset,(List.toFinset_card_of_nodup nd).trans len,
    fun x hx => bd x (List.mem_toFinset.mp hx),finsetOfGood nd g⟩

private theorem witnessSevenBound : (∃ S : Finset Nat, S.card = 7 ∧
      (∀ k∈S, 0 < k ∧ k ≤ 75) ∧ hasDistinctMeans S) :=
  hasWitness (l := [1,3,13,16,51,71,75]) (by decide) rfl (by simp) verifiedSevenWitness

private theorem witnessEightBound : (∃ S : Finset Nat, S.card = 8 ∧
      (∀ k∈S, 0 < k ∧ k ≤ 169) ∧ hasDistinctMeans S) :=
  hasWitness (l := [1,2,8,31,77,143,154,169]) (by decide) rfl (by simp) verifiedEightWitness

private theorem lowerAtA {n M witness : Nat} (nonempty : (∃ S : Finset Nat, S.card = n ∧
      (∀ k∈S, 0 < k ∧ k ≤ witness) ∧ hasDistinctMeans S))
    (lower : ∀ (l : List Nat) (m : Nat), l.length = n → l.Pairwise (· < ·) →
      (∀ u v : List Nat, u.Sublist l → v.Sublist l →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) → (∀ x : Nat, x ∈ l → 0 < x ∧ x ≤ m) → M ≤ m) : M ≤ a n := by
  unfold a
  refine le_csInf ⟨witness, nonempty⟩ ?_
  intro m hm
  change (∃ S : Finset Nat, S.card = n ∧
      (∀ k∈S, 0 < k ∧ k ≤ m) ∧ hasDistinctMeans S) at hm
  rcases hm with ⟨S,hcard,bd,hg⟩
  obtain ⟨l,hord,hc,same⟩ := arrange S
  have nd : l.Nodup := hord.imp (fun e => Nat.ne_of_lt e)
  have inc : ∀ x∈l, x∈S := by
    intro x hx
    rw [← same]
    exact List.mem_toFinset.mpr hx
  exact lower l m (hc.trans hcard) hord (goodOfFinset nd inc hg) (fun x hx => bd x (inc x hx))
private theorem add_good (s : List Nat) (k : Nat) (g : (∀ u v : List Nat, u.Sublist s → v.Sublist s →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)) :
    (∀ u v : List Nat, u.Sublist (s.map (·+k)) → v.Sublist (s.map (·+k)) →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) := by
  have plus (v : List Nat) : (v.map (·+k)).sum = v.sum + k*v.length := by
    induction v with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,ih,Nat.mul_succ]
      omega
  intro u v hu hv pu pv eq
  obtain ⟨s1,hs1,rfl⟩ := List.sublist_map_iff.mp hu
  obtain ⟨s2,hs2,rfl⟩ := List.sublist_map_iff.mp hv
  simp only [List.length_map, plus] at pu pv eq
  have scale : k*s1.length*s2.length = k*s2.length*s1.length := by ac_rfl
  rw [Nat.add_mul,Nat.add_mul,scale] at eq
  exact congrArg (List.map (·+k)) (g _ _ hs1 hs2 pu pv (Nat.add_right_cancel eq))

private theorem officialMiddleSix :
    ∀ b c d x y z : Nat, [b,c,d,x,y,z].Pairwise (· < ·) →
      (∀ u v : List Nat, u.Sublist [b,c,d,x,y,z] → v.Sublist [b,c,d,x,y,z] →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) → b+31≤z := by
  intro b c d x y z o good
  apply Nat.le_of_not_gt
  intro bad
  have q := o
  simp at q
  have sh : (∀ u v : List Nat, u.Sublist ([b,c,d,x,y,z].map (·-b)) → v.Sublist ([b,c,d,x,y,z].map (·-b)) →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) :=
    shift [b,c,d,x,y,z] b (by simp; omega) good
  have hh := add_good _ 1 sh
  let l := [1,c-b+1,d-b+1,x-b+1,y-b+1,z-b+1]
  change (∀ u v : List Nat, u.Sublist [b-b+1,c-b+1,d-b+1,x-b+1,y-b+1,z-b+1] → v.Sublist [b-b+1,c-b+1,d-b+1,x-b+1,y-b+1,z-b+1] →
      0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v) at hh
  rw [Nat.sub_self,Nat.zero_add] at hh
  have nd : l.Nodup := by simp [l]; omega
  have card : l.toFinset.card = 6 :=
    (List.toFinset_card_of_nodup nd).trans rfl
  have bd : l.toFinset ⊆ Finset.Icc 1 31 := by
    intro u hu
    have mu := List.mem_toFinset.mp hu
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at mu
    rw [Finset.mem_Icc]
    rcases mu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact SixGapCertificate.no_six_small l.toFinset card bd (finsetOfGood nd hh)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro seven e1 e2 e3 n lo hi
  have h : n = 7 ∨ n = 8 := by omega
  rcases h with rfl | rfl
  · change 64≤a 7
    exact lowerAtA witnessSevenBound (fun _ _ => lower7 seven)
  · change 128≤a 8
    exact lowerAtA witnessEightBound (fun _ _ => lowerEightPure seven e1 e2 e3 officialMiddleSix)

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2
