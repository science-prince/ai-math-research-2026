import Lean

namespace MO138287

set_option linter.unusedSectionVars false

/-- A Boolean record of the last projected letter at a fixed vertex.
    True marks the vertex itself, false a neighbour. -/
def Good (busy : Bool) : List Bool → Prop
  | [] => True
  | b :: bs => (busy = false ∨ b = false) ∧ Good b bs

def ct (s : List Bool) : Nat := s.countP id
def cf (s : List Bool) : Nat := s.countP (! ·)

def bit (b : Bool) : Nat := if b then 1 else 0

theorem good_reset {s : List Bool} {b : Bool} (h : Good b s) : Good false s := by
  cases s with
  | nil => exact True.intro
  | cons x xs => exact ⟨Or.inl rfl, h.2⟩

theorem good_insert_false (p q : List Bool) (b : Bool)
    (h : Good b (p ++ q)) : Good b (p ++ false :: q) := by
  induction p generalizing b with
  | nil => exact ⟨Or.inr rfl, good_reset h⟩
  | cons x xs ih => exact ⟨h.1, ih x h.2⟩

theorem good_count (s : List Bool) (b : Bool) (h : Good b s) :
    ct s + bit b ≤ cf s + 1 := by
  induction s generalizing b with
  | nil => cases b <;> decide
  | cons x xs ih =>
    have hi := ih x h.2
    have hbx := h.1
    cases x <;> cases b <;> simp_all [ct, cf, bit] <;> omega

def proj (f : α → Option Bool) (s : List α) : List Bool := s.filterMap f

theorem proj_append (f : α → Option Bool) (p q : List α) :
    proj f (p ++ q) = proj f p ++ proj f q := List.filterMap_append

theorem fill_gap (f : α → Option Bool) (x : α) (hx : f x = some true)
    (s : List α) (b : Bool) (h : Good b (proj f s))
    (hl : ct (proj f s) + bit b < cf (proj f s) + 1) :
    ∃ p q : List α, s = p ++ q ∧ Good b (proj f (p ++ x :: q)) := by
  induction s generalizing b with
  | nil =>
    cases b with
    | false => exact ⟨[], [], rfl, by simp [proj, hx, Good]⟩
    | true => simp [ct, cf, bit, proj] at hl
  | cons y ys ih =>
    cases he : f y with
    | none =>
      have hp : proj f (y :: ys) = proj f ys := by simp [proj, he]
      rw [hp] at h hl
      obtain ⟨p, q, hr, hh⟩ := ih b h hl
      exact ⟨y :: p, q, by simp [hr], by simpa [proj, he] using hh⟩
    | some z =>
      have hp : proj f (y :: ys) = z :: proj f ys := by simp [proj, he]
      rw [hp] at h hl
      cases z with
      | true =>
        have hb : b = false := h.1.resolve_right (by decide)
        have hs : ct (proj f ys) + bit true < cf (proj f ys) + 1 := by
          subst b
          simpa [ct, cf, bit, List.countP_cons] using hl
        obtain ⟨p, q, hr, hh⟩ := ih true h.2 hs
        exact ⟨y :: p, q, by simp [hr], by simpa [proj, he, Good, hb] using hh⟩
      | false =>
        cases b with
        | false =>
          refine ⟨[], y :: ys, rfl, ?_⟩
          have hh : Good false (proj f ys) := h.2
          simpa [proj, hx, he, Good] using hh
        | true =>
          have hs : ct (proj f ys) + bit false < cf (proj f ys) + 1 := by
            simp [ct, cf, bit] at hl ⊢
            omega
          obtain ⟨p, q, hr, hh⟩ := ih false h.2 hs
          exact ⟨y :: p, q, by simp [hr], by simpa [proj, he, Good] using hh⟩

theorem proj_insert_safe (f : α → Option Bool) (x : α) (p q : List α)
    (b : Bool) (hx : f x ≠ some true) (h : Good b (proj f (p ++ q))) :
    Good b (proj f (p ++ x :: q)) := by
  rw [proj_append] at h ⊢
  cases he : f x with
  | none => simpa [proj, he] using h
  | some z =>
    cases z with
    | true => exact False.elim (hx he)
    | false =>
      rw [show proj f (x :: q) = false :: proj f q by simp [proj, he]]
      exact good_insert_false (proj f p) (proj f q) b h

variable {α : Type} [DecidableEq α]

/-- The simple graph is encoded by its symmetric irreflexive neighbour predicate. -/
def code (adj : α → α → Bool) (v y : α) : Option Bool :=
  if v = y then some true else if adj v y then some false else none

def hits (v : α) (s : List α) : Nat := s.countP (fun y => decide (v = y))
def neighbours (adj : α → α → Bool) (v : α) (s : List α) : Nat := s.countP (adj v)

def Valid (adj : α → α → Bool) (s : List α) : Prop :=
  ∀ v : α, Good false (proj (code adj v) s)

def Feasible (adj : α → α → Bool) (s : List α) : Prop :=
  ∀ v : α, hits v s ≤ neighbours adj v s + 1

/-- The history is reversed. If the most recent projected event is that
    vertex itself, it is currently blocked. -/
def busyOn (f : α → Option Bool) (past : List α) : Bool :=
  (proj f past).head?.getD false

/-- Literal append rule: a repeat requires an intervening neighbour. -/
def AppendLegal (adj : α → α → Bool) (past : List α) : List α → Prop
  | [] => True
  | x :: xs => busyOn (code adj x) past = false ∧ AppendLegal adj (x :: past) xs

theorem code_true_iff (adj : α → α → Bool) (u v : α) :
    code adj u v = some true ↔ u = v := by
  by_cases h : u = v
  · simp [code, h]
  · cases he : adj u v <;> simp [code, h, he]

theorem appendLegal_iff_scan (adj : α → α → Bool) (past s : List α) :
    AppendLegal adj past s ↔
    ∀ v : α, Good (busyOn (code adj v) past) (proj (code adj v) s) := by
  induction s generalizing past with
  | nil => simp [AppendLegal, Good, proj]
  | cons x xs ih =>
    change (busyOn (code adj x) past = false ∧ AppendLegal adj (x :: past) xs) ↔ _
    rw [ih (x :: past)]
    constructor
    · rintro ⟨hx, hs⟩ v
      have h := hs v
      cases he : code adj v x with
      | none => simpa [busyOn, proj, he] using h
      | some b =>
        have ht : Good b (proj (code adj v) xs) := by
          simpa [busyOn, proj, he] using h
        have hh : busyOn (code adj v) past = false ∨ b = false := by
          cases b with
          | false => exact Or.inr rfl
          | true =>
            have hvx := (code_true_iff adj v x).mp he
            exact Or.inl (by simpa [hvx] using hx)
        simpa [proj, he, Good] using And.intro hh ht
    · intro h
      constructor
      · have hs := h x
        have he : code adj x x = some true := (code_true_iff adj x x).mpr rfl
        simp [proj, he, Good] at hs
        exact hs.1
      · intro v
        have hv := h v
        cases he : code adj v x with
        | none => simpa [busyOn, proj, he] using hv
        | some b =>
          simp [proj, he, Good] at hv
          simpa [busyOn, proj, he] using hv.2

theorem source_iff_valid (adj : α → α → Bool) (s : List α) :
    AppendLegal adj [] s ↔ Valid adj s := by
  simpa [Valid, busyOn, proj] using appendLegal_iff_scan adj [] s

theorem proj_ct (adj : α → α → Bool) (v : α) (s : List α) :
    ct (proj (code adj v) s) = hits v s := by
  unfold ct proj hits
  rw [List.countP_filterMap]
  congr 1
  funext y
  by_cases h : v = y
  · simp [code, h]
  · cases hy : adj v y <;> simp [code, h, hy]

theorem proj_cf (adj : α → α → Bool) (hloop : ∀ x, adj x x = false)
    (v : α) (s : List α) :
    cf (proj (code adj v) s) = neighbours adj v s := by
  unfold cf proj neighbours
  rw [List.countP_filterMap]
  congr 1
  funext y
  by_cases h : v = y
  · subst y
    simp [code, hloop]
  · cases hy : adj v y <;> simp [code, h, hy]

theorem valid_feasible (adj : α → α → Bool) (hloop : ∀ x, adj x x = false)
    {s : List α} (h : Valid adj s) : Feasible adj s := by
  intro v
  have hh := good_count _ false (h v)
  simpa [proj_ct, proj_cf adj hloop, bit] using hh

theorem valid_insert (adj : α → α → Bool) (hloop : ∀ x, adj x x = false)
    {s : List α} {v : α} (h : Valid adj s)
    (hs : hits v s < neighbours adj v s + 1) :
    ∃ p q : List α, s = p ++ q ∧ Valid adj (p ++ v :: q) := by
  have hc : code adj v v = some true := by simp [code]
  have hi : ct (proj (code adj v) s) + bit false < cf (proj (code adj v) s) + 1 := by
    simpa [proj_ct, proj_cf adj hloop, bit] using hs
  obtain ⟨p, q, rfl, hnew⟩ := fill_gap _ v hc s false (h v) hi
  refine ⟨p, q, rfl, ?_⟩
  intro u
  by_cases he : u = v
  · simpa [he] using hnew
  · apply proj_insert_safe _ _ _ _ _ _ (h u)
    cases hu : adj u v <;> simp [code, he, hu]

theorem countP_mono (p q : α → Bool) (s : List α)
    (h : ∀ x : α, p x = true → q x = true) :
    s.countP p ≤ s.countP q := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | false => simp [List.countP_cons, hp]; omega
    | true => simp [hp, h x hp]; omega

theorem adjacent_count_le (adj : α → α → Bool) {u v : α}
    (h : adj u v = true) (s : List α) :
    hits v s ≤ neighbours adj u s := by
  apply countP_mono
  intro x hx
  have h' : v = x := of_decide_eq_true hx
  simpa [← h'] using h

theorem hits_append (v : α) (p q : List α) :
    hits v (p ++ q) = hits v p + hits v q := List.countP_append

theorem neighbours_append (adj : α → α → Bool) (v : α) (p q : List α) :
    neighbours adj v (p ++ q) = neighbours adj v p + neighbours adj v q :=
  List.countP_append

theorem feasible_perm {adj : α → α → Bool} {s t : List α}
    (h : s.Perm t) (ht : Feasible adj t) : Feasible adj s := by
  intro v
  unfold hits neighbours
  rw [h.countP_eq, h.countP_eq]
  exact ht v

theorem min_member (f : α → Nat) (a : α) (r : List α) :
    ∃ v ∈ a :: r, ∀ u ∈ a :: r, f v ≤ f u := by
  induction r generalizing a with
  | nil => exact ⟨a, List.mem_cons_self, by simp⟩
  | cons b r ih =>
    obtain ⟨x, hx, hm⟩ := ih b
    by_cases h : f a ≤ f x
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hm u hu)
    · refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      · exact hm u hu

/-- A blocked vertex with minimal current count among the unfinished ones
    cannot have an unfinished recommender, even in a directed graph. -/
theorem slack_exists (adj : α → α → Bool)
    (s r : List α) (hne : r ≠ []) (hf : Feasible adj (s ++ r)) :
    ∃ v ∈ r, hits v s < neighbours adj v s + 1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have h (v : α) (hv : v ∈ r) : neighbours adj v s + 1 ≤ hits v s := by
    apply Nat.le_of_not_gt
    intro hlt
    exact hn ⟨v, hv, hlt⟩
  obtain ⟨v, hv, hm⟩ : ∃ v ∈ r, ∀ u ∈ r, hits v s ≤ hits u s := by
    cases r with
    | nil => contradiction
    | cons v r => exact min_member (fun u => hits u s) v r
  have hnv : neighbours adj v r = 0 := by
    apply List.countP_eq_zero.mpr
    intro u hu hA
    have h1 := h v hv
    have h2 := adjacent_count_le adj hA s
    have h3 := hm u hu
    omega
  have hpos : 0 < hits v r := List.countP_pos_iff.mpr ⟨v, hv, by simp⟩
  have hbound := hf v
  rw [hits_append, neighbours_append, hnv] at hbound
  have hx := h v hv
  omega

theorem realize_aux (adj : α → α → Bool)
    (hloop : ∀ x, adj x x = false)
    (n : Nat) (s r : List α) (hr : r.length = n)
    (hs : Valid adj s) (hf : Feasible adj (s ++ r)) :
    ∃ t, Valid adj t ∧ t.Perm (s ++ r) := by
  induction n using Nat.strongRecOn generalizing s r with
  | ind n ih =>
    by_cases he : r = []
    · subst r
      exact ⟨s, hs, by simp⟩
    · obtain ⟨v, hv, hslack⟩ := slack_exists adj s r he hf
      obtain ⟨p, q, hsEq, hNew⟩ := valid_insert adj hloop hs hslack
      obtain ⟨a, b, hrEq⟩ := List.append_of_mem hv
      have hlt : (a ++ b).length < n := by
        rw [hrEq] at hr
        simp at hr ⊢
        omega
      have hp₁ : (p ++ v :: q).Perm (v :: s) := by rw [hsEq]; exact List.perm_middle
      have hp₂ : (s ++ r).Perm (v :: (s ++ (a ++ b))) := by
        rw [hrEq, ← List.append_assoc]
        simpa [List.append_assoc] using
          (List.perm_middle : ((s ++ a) ++ v :: b).Perm (v :: ((s ++ a) ++ b)))
      have hp : ((p ++ v :: q) ++ (a ++ b)).Perm (s ++ r) :=
        (hp₁.append_right (a ++ b)).trans hp₂.symm
      obtain ⟨t, ht, hp₃⟩ := ih _ hlt _ _ rfl hNew (feasible_perm hp hf)
      exact ⟨t, ht, hp₃.trans hp⟩

/-- Exact count-profile characterization, including constructive sufficiency. -/
theorem feasible_iff_permutation (adj : α → α → Bool)
    (hloop : ∀ x, adj x x = false) (r : List α) :
    Feasible adj r ↔ ∃ t, Valid adj t ∧ t.Perm r := by
  constructor
  · intro hf
    have hz : Valid adj ([] : List α) := fun _ => True.intro
    simpa using realize_aux adj hloop r.length [] r rfl hz (by simpa using hf)
  · rintro ⟨t, vt, hp⟩
    exact feasible_perm hp.symm (valid_feasible adj hloop vt)

/-- Any permutation-invariant objective has exactly the same attainable scores
    on the word problem and on the local count inequalities, at fixed length. -/
theorem same_scores (adj : α → α → Bool)
    (hloop : ∀ x, adj x x = false)
    {β : Type} (score : List α → β)
    (hscore : ∀ p q, p.Perm q → score p = score q) (k : Nat) (z : β) :
    (∃ t, t.length = k ∧ Valid adj t ∧ score t = z) ↔
    (∃ r, r.length = k ∧ Feasible adj r ∧ score r = z) := by
  constructor
  · rintro ⟨t, hlen, hv, hval⟩
    exact ⟨t, hlen, valid_feasible adj hloop hv, hval⟩
  · rintro ⟨r, hlen, hf, hval⟩
    obtain ⟨t, hv, hp⟩ := (feasible_iff_permutation adj hloop r).mp hf
    exact ⟨t, hp.length_eq.trans hlen, hv, (hscore t r hp).trans hval⟩


/-- Turn an explicit histogram on a catalogue of vertices into a bag. -/
def expand (c : α → Nat) : List α → List α
  | [] => []
  | v :: vs => List.replicate (c v) v ++ expand c vs

def mass (p : α → Bool) (c : α → Nat) (vs : List α) : Nat :=
  (vs.map (fun v => if p v then c v else 0)).sum

theorem countP_expand (p : α → Bool) (c : α → Nat) (vs : List α) :
    (expand c vs).countP p = mass p c vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [expand, List.countP_append, List.countP_replicate, ih, mass,
      List.map_cons, List.sum_cons]

theorem sum_indicator (c : α → Nat) (vs : List α) (v : α) (hn : vs.Nodup) :
    mass (fun u => decide (v = u)) c vs = if v ∈ vs then c v else 0 := by
  induction vs with
  | nil => simp [mass]
  | cons u us ih =>
    have hu : u ∉ us := List.nodup_cons.mp hn |>.1
    have ht : us.Nodup := List.nodup_cons.mp hn |>.2
    have hh : mass (fun x => decide (v = x)) c (u :: us) =
        (if v = u then c u else 0) + mass (fun x => decide (v = x)) c us := by
      simp [mass]
    rw [hh, ih ht]
    by_cases hv : v = u
    · subst u
      simp [hu]
    · simp [hv]

theorem expand_hits (c : α → Nat) (vs : List α) (v : α)
    (hn : vs.Nodup) (hv : v ∈ vs) : hits v (expand c vs) = c v := by
  rw [hits, countP_expand, sum_indicator c vs v hn, if_pos hv]

theorem expand_length (c : α → Nat) (vs : List α) :
    (expand c vs).length = (vs.map c).sum := by
  induction vs with
  | nil => simp [expand]
  | cons v vs ih => simp [expand, ih]

/-- Any finite histogram satisfying the graph-local inequalities is realized
    at its specified length by a sequence satisfying the literal append rule. -/
theorem histogram_attained (adj : α → α → Bool) (hloop : ∀ x, adj x x = false)
    (vs : List α) (hn : vs.Nodup) (hcover : ∀ v, v ∈ vs) (c : α → Nat)
    (hc : ∀ v : α, c v ≤ mass (adj v) c vs + 1) :
    ∃ s, AppendLegal adj [] s ∧ s.length = (vs.map c).sum ∧ ∀ v, hits v s = c v := by
  have hf : Feasible adj (expand c vs) := by
    intro v
    rw [expand_hits c vs v hn (hcover v), neighbours, countP_expand]
    exact hc v
  obtain ⟨s, hs, hp⟩ := (feasible_iff_permutation adj hloop _).mp hf
  refine ⟨s, (source_iff_valid adj s).mpr hs, hp.length_eq.trans (expand_length _ _), ?_⟩
  intro v
  unfold hits
  rw [hp.countP_eq]
  exact expand_hits c vs v hn (hcover v)

def weightSum {β : Type} [Lean.Grind.AddCommMonoid β] (w : α → β) :
    List α → β
  | [] => 0
  | v :: vs => w v + weightSum w vs

theorem weightSum_perm {β : Type} [Lean.Grind.AddCommMonoid β]
    (w : α → β) {p q : List α} (hp : p.Perm q) :
    weightSum w p = weightSum w q := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [weightSum, ih]
  | swap x y l => apply Lean.Grind.AddCommMonoid.add_left_comm
  | trans _ _ h₁ h₂ => rw [h₁, h₂]

theorem same_weight_sums (adj : α → α → Bool)
    (hloop : ∀ x, adj x x = false)
    {β : Type} [Lean.Grind.AddCommMonoid β]
    (w : α → β) (k : Nat) (z : β) :
    (∃ t, t.length = k ∧ AppendLegal adj [] t ∧ weightSum w t = z) ↔
    (∃ r, r.length = k ∧ Feasible adj r ∧ weightSum w r = z) := by
  simpa only [source_iff_valid] using
    same_scores adj hloop (weightSum w) (fun _ _ h => weightSum_perm w h) k z

end MO138287

-- Strict check audit of every theorem in this capsule.
#print axioms MO138287.good_reset
#print axioms MO138287.good_insert_false
#print axioms MO138287.good_count
#print axioms MO138287.proj_append
#print axioms MO138287.fill_gap
#print axioms MO138287.proj_insert_safe
#print axioms MO138287.code_true_iff
#print axioms MO138287.appendLegal_iff_scan
#print axioms MO138287.source_iff_valid
#print axioms MO138287.proj_ct
#print axioms MO138287.proj_cf
#print axioms MO138287.valid_feasible
#print axioms MO138287.valid_insert
#print axioms MO138287.countP_mono
#print axioms MO138287.adjacent_count_le
#print axioms MO138287.hits_append
#print axioms MO138287.neighbours_append
#print axioms MO138287.feasible_perm
#print axioms MO138287.min_member
#print axioms MO138287.slack_exists
#print axioms MO138287.realize_aux
#print axioms MO138287.feasible_iff_permutation
#print axioms MO138287.same_scores
#print axioms MO138287.countP_expand
#print axioms MO138287.sum_indicator
#print axioms MO138287.expand_hits
#print axioms MO138287.expand_length
#print axioms MO138287.histogram_attained
#print axioms MO138287.weightSum_perm
#print axioms MO138287.same_weight_sums
