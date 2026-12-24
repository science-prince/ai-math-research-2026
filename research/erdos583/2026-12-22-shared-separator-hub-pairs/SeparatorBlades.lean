import Init
set_option warningAsError true
set_option autoImplicit false

namespace SeparatorBlades

def rot (m h j : Nat) : Nat :=
  if j + h < m then j + h else j + h - m

def back (m h k : Nat) : Nat :=
  if h ≤ k then k - h else k + m - h

theorem rot_lt {m h j : Nat} (hj : j < m) (hh : h < m) :
    rot m h j < m := by
  unfold rot
  split <;> omega

theorem back_lt {m h k : Nat} (hk : k < m) (hh : h < m) :
    back m h k < m := by
  unfold back
  split <;> omega

theorem rot_ne {m h j : Nat} (hp : 0 < h) (hh : h < m) :
    rot m h j ≠ j := by
  unfold rot
  split <;> omega

theorem back_rot {m h j : Nat} (hj : j < m) (hh : h < m) :
    back m h (rot m h j) = j := by
  unfold rot back
  split <;> split <;> omega

theorem rot_back {m h j : Nat} (hj : j < m) (hh : h < m) :
    rot m h (back m h j) = j := by
  unfold rot back
  split <;> split <;> omega

theorem rot_injective_below {m h i j : Nat}
    (hi : i < m) (hj : j < m) (hh : h < m)
    (eq : rot m h i = rot m h j) : i = j := by
  calc
    i = back m h (rot m h i) := (back_rot hi hh).symm
    _ = back m h (rot m h j) := congrArg (back m h) eq
    _ = j := back_rot hj hh

theorem no_two_connector_endpoints {m h j : Nat} (hm : 2 * h ≤ m)
    (hj : j < h) : h ≤ rot m h j := by
  unfold rot
  split <;> omega

theorem connector_predecessor_private {m h c : Nat}
    (hm : 2 * h ≤ m) (hc : c < h) : h ≤ back m h c := by
  unfold back
  split <;> omega

def skipPort (m : Nat) (odd : Bool) (j : Nat) : Prop := odd = true ∧ j = m - 1
instance {m : Nat} {odd : Bool} {j : Nat} : Decidable (skipPort m odd j) :=
  inferInstanceAs (Decidable (odd = true ∧ j = m - 1))

def localPath (m h j : Nat) (odd : Bool) : List Nat :=
  (if skipPort m odd j then [] else [j + 2]) ++ [0, m + j + 2, 1] ++
    (if skipPort m odd (rot m h j) then [] else [rot m h j + 2])

def edgeKey (a b : Nat) : Nat × Nat :=
  if a < 2 then (a, b - 2) else (b, a - 2)

def edgeKeys : List Nat → List (Nat × Nat)
  | a :: b :: t => edgeKey a b :: edgeKeys (b :: t)
  | _ => []

def edgeFormula (m h j : Nat) (odd : Bool) : List (Nat × Nat) :=
  (if skipPort m odd j then [] else [(0, j)]) ++ [(0, m+j), (1, m+j)] ++
    (if skipPort m odd (rot m h j) then [] else [(1, rot m h j)])

/-- These are the actual consecutive edges of the local piece, also at odd order. -/
theorem keys_localPath (m h j : Nat) (odd : Bool) :
    edgeKeys (localPath m h j odd) = edgeFormula m h j odd := by
  by_cases hj : skipPort m odd j <;> by_cases hr : skipPort m odd (rot m h j) <;>
    simp [localPath, edgeFormula, edgeKeys, edgeKey, hj, hr, Nat.not_lt_of_ge (Nat.le_add_left 2 j),
      Nat.not_lt_of_ge (Nat.le_add_left 2 (m+j))]

/-- No local path repeats a vertex. -/
theorem localPath_nodup {m h j : Nat} (hp : 0 < h) (hh : h < m)
    (hj : j < m) (odd : Bool) : (localPath m h j odd).Nodup := by
  have ht := rot_lt hj hh
  have hn := rot_ne (j := j) hp hh
  by_cases he : skipPort m odd j <;> by_cases hr : skipPort m odd (rot m h j) <;>
    simp [localPath, he, hr, List.nodup_cons] <;> omega

theorem connector_not_omitted {m h c : Nat} (hm : 2 * h ≤ m)
    (hc : c < h) (odd : Bool) : ¬ skipPort m odd c := by
  unfold skipPort
  omega

/-- One endpoint at each connector in each orientation, in distinct pieces. -/
theorem connector_pieces {m h c : Nat} (hm : 2 * h ≤ m)
    (hc : c < h) (odd : Bool) :
    ∃ outPiece inPiece : Nat, outPiece < m ∧ inPiece < m ∧ outPiece ≠ inPiece ∧
      (localPath m h outPiece odd).head? = some (c + 2) ∧
      (localPath m h inPiece odd).getLast? = some (c + 2) ∧
      h ≤ rot m h outPiece ∧ h ≤ inPiece := by
  have hh : h < m := by omega
  have hcm : c < m := by omega
  have hn := connector_not_omitted hm hc odd
  refine ⟨c, back m h c, hcm, back_lt hcm hh, ?_, ?_, ?_,
    no_two_connector_endpoints hm hc, connector_predecessor_private hm hc⟩
  · have := connector_predecessor_private hm hc
    omega
  · simp [localPath, hn]
  · have hrot := rot_back hcm hh
    simp [localPath, hrot, hn]

/-- Index of the unique piece covering a padded bipartite edge. -/
def owner (m h s t : Nat) : Nat :=
  if t < m then if s = 0 then t else back m h t else t - m

theorem owner_lt {m h s t : Nat} (hh : h < m) (ht : t < 2*m) :
    owner m h s t < m := by
  unfold owner
  split
  · split
    · assumption
    · apply back_lt <;> assumption
  · omega


theorem mem_edgeFormula {m h j s t : Nat} {odd : Bool} :
    (s, t) ∈ edgeFormula m h j odd ↔
      (s = 0 ∧ t = j ∧ ¬ skipPort m odd j) ∨
      (s = 0 ∧ t = m+j) ∨
      (s = 1 ∧ t = m+j) ∨
      (s = 1 ∧ t = rot m h j ∧ ¬ skipPort m odd (rot m h j)) := by
  by_cases hj : skipPort m odd j <;> by_cases hr : skipPort m odd (rot m h j) <;>
    simp [edgeFormula, hj, hr, Prod.mk.injEq] <;> omega

/-- Every present edge between its hub and right vertex has exactly one owner. -/
theorem keys_ownership {m h j s t : Nat} {odd : Bool} (hh : h < m) (hj : j < m)
    (hs : s ≤ 1) (hk : ¬ skipPort m odd t) :
    (s, t) ∈ edgeKeys (localPath m h j odd) ↔ owner m h s t = j := by
  rw [keys_localPath, mem_edgeFormula]
  have hkeepL : t = j → ¬ skipPort m odd j := by
    intro he
    rwa [← he]
  have hkeepR : t = rot m h j → ¬ skipPort m odd (rot m h j) := by
    intro he
    rwa [← he]
  have hr := rot_lt hj hh
  have hequiv (hlt : t < m) : t = rot m h j ↔ back m h t = j := by
    constructor
    · intro h
      rw [h, back_rot hj hh]
    · intro h
      rw [← h, rot_back hlt hh]
  have hcases : s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl <;> by_cases htm : t < m
  · simp [owner, htm]
    constructor
    · rintro (⟨eq, _⟩ | eq)
      · exact eq
      · omega
    · intro eq
      exact Or.inl ⟨eq, hkeepL eq⟩
  · simp [owner, htm]
    omega
  · simp [owner, htm]
    constructor
    · rintro (eq | ⟨eq, _⟩)
      · omega
      · exact (hequiv htm).mp eq
    · intro eq
      have ht' := (hequiv htm).mpr eq
      exact Or.inr ⟨ht', hkeepR ht'⟩
  · simp [owner, htm]
    omega

theorem keys_missing_port_absent {m h j s t : Nat} {odd : Bool}
    (hm : 0 < m) (hk : skipPort m odd t) :
    (s, t) ∉ edgeKeys (localPath m h j odd) := by
  rw [keys_localPath, mem_edgeFormula]
  obtain ⟨hodd, ht⟩ := hk
  intro h
  rcases h with ⟨_, eq, hneg⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq, hneg⟩
  · exact hneg ⟨hodd, eq.symm.trans ht⟩
  · omega
  · omega
  · exact hneg ⟨hodd, eq.symm.trans ht⟩

/-- Arithmetic core of the lower bound: any cut partition needs this many pieces. -/
theorem cut_budget_lower (components : List (Nat × Nat)) (paths savings : Nat)
    (hcount : (components.map Prod.snd).sum ≤ paths + savings)
    (hdegrees : ∀ a ∈ components, a.1 ≤ 2 * a.2) :
    (components.map fun a => (a.1 + 1) / 2).sum ≤ paths + savings := by
  have hsum : (components.map fun a => (a.1 + 1) / 2).sum ≤
      (components.map Prod.snd).sum := by
    clear hcount
    induction components with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have hd := hdegrees d (by simp)
      have hds : ∀ a ∈ ds, a.1 ≤ 2 * a.2 := by
        intro a ha
        exact hdegrees a (List.mem_cons_of_mem d ha)
      have hh := ih hds
      omega
  exact Nat.le_trans hsum hcount


/-- No edge is repeated inside a piece. -/
theorem keys_piece_nodup {m h j : Nat} {odd : Bool} (hh : h < m)
    (hj : j < m) : (edgeKeys (localPath m h j odd)).Nodup := by
  have hr := rot_lt hj hh
  rw [keys_localPath]
  by_cases hd : skipPort m odd j <;> by_cases hr' : skipPort m odd (rot m h j) <;>
    simp [edgeFormula, hd, hr', List.nodup_cons, Prod.mk.injEq] <;> omega

theorem edge_exists_unique_owner {m h s t : Nat} {odd : Bool} (hh : h < m)
    (hs : s ≤ 1) (ht : t < 2*m) (hk : ¬ skipPort m odd t) :
    ∃ j, j < m ∧ (s,t) ∈ edgeKeys (localPath m h j odd) ∧
      ∀ z, z < m → (s,t) ∈ edgeKeys (localPath m h z odd) → z = j := by
  have hi := owner_lt (s := s) hh ht
  refine ⟨owner m h s t, hi, (keys_ownership hh hi hs hk).mpr rfl, ?_⟩
  intro z hz mem
  exact ((keys_ownership hh hz hs hk).mp mem).symm

theorem keys_only_present_edges {m h j s t : Nat} {odd : Bool}
    (hh : h < m) (hj : j < m)
    (mem : (s, t) ∈ edgeKeys (localPath m h j odd)) :
    s ≤ 1 ∧ t < 2*m ∧ ¬ skipPort m odd t := by
  rw [keys_localPath, mem_edgeFormula] at mem
  have hr := rot_lt hj hh
  have hmid : ¬ skipPort m odd (m+j) := by
    intro h
    have hd := h.2
    omega
  rcases mem with ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hn⟩
  · exact ⟨by decide, by omega, hn⟩
  · exact ⟨by decide, by omega, hmid⟩
  · exact ⟨by decide, by omega, hmid⟩
  · exact ⟨by decide, by omega, hn⟩

/-- Sharp local budget needed to keep every port at a separate endpoint piece. -/
theorem separate_port_local_budget (leaves ports : Nat) :
    2 * ports ≤ (leaves + ports + 1) / 2 ↔ 3 * ports ≤ leaves + 1 := by
  omega


/-- An end-to-end splice at a common connector preserves simple paths. -/
theorem splice_nodup {α : Type} {xs ys : List α} {a : α}
    (hx : (xs ++ [a]).Nodup) (hy : (a :: ys).Nodup)
    (hdis : ∀ x ∈ xs, x ∉ ys) : (xs ++ a :: ys).Nodup := by
  obtain ⟨hs, _, hd⟩ := List.nodup_append.mp hx
  apply List.nodup_append.mpr
  refine ⟨hs, hy, ?_⟩
  intro x hxs y hys heq
  subst y
  rcases List.mem_cons.mp hys with h | h
  · exact hd x hxs a (by simp) h
  · exact hdis x hxs h

/-- Splicing neither creates nor drops an edge. -/
theorem splice_exact_edges (xs ys : List Nat) (a : Nat) :
    edgeKeys (xs ++ a :: ys) = edgeKeys (xs ++ [a]) ++ edgeKeys (a :: ys) := by
  induction xs with
  | nil => simp [edgeKeys]
  | cons x xs ih =>
    cases xs with
    | nil => simp [edgeKeys]
    | cons z zs =>
      simp only [List.cons_append, edgeKeys] at ih ⊢
      simpa only [List.cons_append] using congrArg (List.cons (edgeKey x z)) ih

theorem branch_port_padding {leaves ports : Nat} (hp : 0 < ports)
    (hmin : 3 * ports ≤ leaves + 1) :
    2 * ports ≤ (leaves + ports + 1) / 2 ∧
      ports < (leaves + ports + 1) / 2 ∧
      ports ≤ (leaves + ports + 1) / 2 - 1 := by omega

theorem branch_cost_formula {ports leaves : Nat} (hle : ports ≤ leaves) :
    (leaves + ports + 1) / 2 - ports = (leaves - ports + 1) / 2 := by omega


theorem load_sum_cap (loads : List Nat) (hcap : ∀ a ∈ loads, a ≤ 2) :
    loads.sum ≤ 2 * loads.length := by
  induction loads with
  | nil => simp
  | cons a as ih =>
    have ha := hcap a (by simp)
    have hca : ∀ b ∈ as, b ≤ 2 := fun b hb => hcap b (List.mem_cons_of_mem a hb)
    have h := ih hca
    simp only [List.sum_cons, List.length_cons]
    omega

theorem saturated_loads (loads : List Nat) (hsum : loads.sum = 2 * loads.length)
    (hcap : ∀ a ∈ loads, a ≤ 2) : ∀ a ∈ loads, a = 2 := by
  induction loads with
  | nil => simp
  | cons a as ih =>
    have ha := hcap a (by simp)
    have hca : ∀ b ∈ as, b ≤ 2 := fun b hb => hcap b (List.mem_cons_of_mem a hb)
    have h := load_sum_cap as hca
    simp only [List.sum_cons, List.length_cons] at hsum
    have hta : a = 2 := by omega
    have hts : as.sum = 2 * as.length := by omega
    intro b hb
    rcases List.mem_cons.mp hb with eq | hm
    · exact eq.trans hta
    · exact ih hts hca b hm

/-- At one unit of slack every piece still visits the hub; exactly one uses one edge. -/
theorem one_deficit_loads (loads : List Nat) (hsum : loads.sum + 1 = 2 * loads.length)
    (hcap : ∀ a ∈ loads, a ≤ 2) :
    ∃ xs ys : List Nat, loads = xs ++ 1 :: ys ∧ ∀ a ∈ xs ++ ys, a = 2 := by
  induction loads with
  | nil => simp at hsum
  | cons a as ih =>
    have ha := hcap a (by simp)
    have hca : ∀ b ∈ as, b ≤ 2 := fun b hb => hcap b (List.mem_cons_of_mem a hb)
    have h := load_sum_cap as hca
    simp only [List.sum_cons, List.length_cons] at hsum
    have has : a = 1 ∨ a = 2 := by omega
    rcases has with eq | eq
    · subst a
      refine ⟨[], as, rfl, ?_⟩
      simpa only [List.nil_append] using saturated_loads as (by omega) hca
    · obtain ⟨xs, ys, hsplit, hrest⟩ := ih (by omega) hca
      refine ⟨a :: xs, ys, ?_, ?_⟩
      · simp only [List.cons_append, hsplit]
      · intro b hb
        rcases List.mem_cons.mp hb with hb' | hb'
        · exact hb'.trans eq
        · exact hrest b hb'


/-- No hidden internal contacts: a separator label can only come from an end. -/
theorem connector_mem_iff {m h j c : Nat} (hm : 2*h ≤ m) (hc : c < h)
    (odd : Bool) :
    c+2 ∈ localPath m h j odd ↔ c = j ∨ c = rot m h j := by
  have hleft (hs : skipPort m odd j) : h ≤ j := by
    have := hs.2
    omega
  have hright (hs : skipPort m odd (rot m h j)) : h ≤ rot m h j := by
    have := hs.2
    omega
  by_cases he : skipPort m odd j <;> by_cases hr : skipPort m odd (rot m h j) <;>
    simp [localPath, he, hr]
  · have := hleft he
    have := hright hr
    omega
  · have := hleft he
    omega
  · have := hright hr
    omega
  · omega

theorem exact_connector_indices {m h c j : Nat} (hm : 2*h ≤ m) (hc : c < h)
    (hj : j < m) (odd : Bool) :
    c+2 ∈ localPath m h j odd ↔ j = c ∨ j = back m h c := by
  rw [connector_mem_iff hm hc]
  have hh : h < m := by omega
  have hm' : c < m := by omega
  constructor
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, back_rot hj hh])
  · rintro (e | e)
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, rot_back hm' hh])

theorem at_most_one_connector {m h j c d : Nat} (hm : 2*h ≤ m)
    (hc : c < h) (hd : d < h) (odd : Bool)
    (hleft : c+2 ∈ localPath m h j odd) (hright : d+2 ∈ localPath m h j odd) :
    c = d := by
  rw [connector_mem_iff hm hc] at hleft
  rw [connector_mem_iff hm hd] at hright
  rcases hleft with he | he <;> rcases hright with hf | hf
  · omega
  · have h := no_two_connector_endpoints hm (show j < h by omega)
    omega
  · have h := no_two_connector_endpoints hm (show j < h by omega)
    omega
  · omega

end SeparatorBlades

#print axioms SeparatorBlades.rot_lt
#print axioms SeparatorBlades.back_lt
#print axioms SeparatorBlades.rot_ne
#print axioms SeparatorBlades.back_rot
#print axioms SeparatorBlades.rot_back
#print axioms SeparatorBlades.rot_injective_below
#print axioms SeparatorBlades.no_two_connector_endpoints
#print axioms SeparatorBlades.connector_predecessor_private
#print axioms SeparatorBlades.keys_localPath
#print axioms SeparatorBlades.localPath_nodup
#print axioms SeparatorBlades.connector_not_omitted
#print axioms SeparatorBlades.connector_pieces
#print axioms SeparatorBlades.owner_lt
#print axioms SeparatorBlades.mem_edgeFormula
#print axioms SeparatorBlades.keys_ownership
#print axioms SeparatorBlades.keys_missing_port_absent
#print axioms SeparatorBlades.cut_budget_lower
#print axioms SeparatorBlades.keys_piece_nodup
#print axioms SeparatorBlades.edge_exists_unique_owner
#print axioms SeparatorBlades.keys_only_present_edges
#print axioms SeparatorBlades.separate_port_local_budget
#print axioms SeparatorBlades.splice_nodup
#print axioms SeparatorBlades.splice_exact_edges
#print axioms SeparatorBlades.branch_port_padding
#print axioms SeparatorBlades.branch_cost_formula
#print axioms SeparatorBlades.load_sum_cap
#print axioms SeparatorBlades.saturated_loads
#print axioms SeparatorBlades.one_deficit_loads
#print axioms SeparatorBlades.connector_mem_iff
#print axioms SeparatorBlades.exact_connector_indices
#print axioms SeparatorBlades.at_most_one_connector
