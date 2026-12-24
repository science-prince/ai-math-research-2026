import Init

namespace OrdinalFibres

def Below (a : Nat) (w : List Nat) : Prop := ∀ x ∈ w, x < a
def Bounded (a : Nat) (w : List Nat) : Prop := ∀ x ∈ w, x ≤ a
def test (a : Nat) (w : List Nat) : Bool := w.all (fun x => decide (x ≤ a))

theorem test_true {a : Nat} {w : List Nat} : test a w = true ↔ Bounded a w := by
  simp [test, Bounded, List.all_eq_true]

/-- Keep precisely weak right-to-left records, without collapsing ties. -/
def norm : List Nat → List Nat
  | [] => []
  | x :: w => if test x w then x :: norm w else norm w

theorem mem_raw {a : Nat} {w : List Nat} (ha : a ∈ norm w) : a ∈ w := by
  induction w with
  | nil => simp [norm] at ha
  | cons x w ih =>
    by_cases h : test x w = true
    · have hm : a = x ∨ a ∈ norm w := by simpa [norm,h] using ha
      rcases hm with e | hm
      · simp [e]
      · exact List.mem_cons_of_mem _ (ih hm)
    · exact List.mem_cons_of_mem _ (ih (by simpa [norm,h] using ha))

theorem norm_nil (w : List Nat) : norm w = [] ↔ w = [] := by
  induction w with
  | nil => simp [norm]
  | cons x w ih =>
    constructor
    · intro hn
      by_cases h : test x w = true
      · simp [norm,h] at hn
      · have ht : norm w = [] := by simpa [norm,h] using hn
        have hw := ih.mp ht
        simp [test,hw] at h
    · simp

theorem head_max {w ys : List Nat} {a : Nat} (h : norm w = a :: ys) :
    a ∈ w ∧ Bounded a w := by
  induction w with
  | nil => simp [norm] at h
  | cons x w ih =>
    by_cases ht : test x w = true
    · have hx : x = a := (List.cons.inj (by simpa [norm,ht] using h)).1
      subst a
      refine ⟨by simp, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with eq | hw
      · simp [eq]
      · exact test_true.mp ht i hw
    · have hn : norm w = a :: ys := by simpa [norm,ht] using h
      obtain ⟨hm, hb⟩ := ih hn
      have hl : x < a := by
        apply Nat.lt_of_not_ge
        intro hna
        exact ht (test_true.mpr (fun i hi => Nat.le_trans (hb i hi) (by omega)))
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with eq | hw
      · exact eq.symm ▸ Nat.le_of_lt hl
      · exact hb i hw

theorem descending (w : List Nat) : (norm w).Pairwise (fun a b => b ≤ a) := by
  induction w with
  | nil => simp [norm]
  | cons x w ih =>
    by_cases h : test x w = true
    · simp only [norm, h, if_true, List.pairwise_cons]
      exact ⟨fun i hi => test_true.mp h i (mem_raw hi), ih⟩
    · simpa [norm,h] using ih

theorem norm_snoc (w : List Nat) (a : Nat) :
    norm (w ++ [a]) = (norm w).filter (fun x => decide (a ≤ x)) ++ [a] := by
  induction w with
  | nil => simp [norm,test]
  | cons x w ih =>
    have eq : test x (w ++ [a]) = (test x w && decide (a ≤ x)) := by
      simp [test]
    change (if test x (w ++ [a]) then x :: norm (w ++ [a]) else norm (w ++ [a])) = _
    rw [eq, ih]
    cases hx : test x w <;> cases hy : decide (a ≤ x) <;> simp [norm,hx,hy]

theorem block (b r : List Nat) (a : Nat) (hs : Below a b) (hr : Bounded a r) :
    norm (b ++ a :: r) = a :: norm r := by
  induction b with
  | nil => simp [norm,test_true.mpr hr]
  | cons x w ih =>
    have hxa := hs x (by simp)
    have ht : test x (w ++ a :: r) ≠ true := by
      intro hh
      have := test_true.mp hh a (by simp)
      omega
    simpa [norm,ht] using ih (fun i hi => hs i (List.mem_cons_of_mem _ hi))

def assemble : List Nat → List (List Nat) → List Nat
  | a :: as, b :: bs => b ++ a :: assemble as bs
  | _, _ => []

def Valid : List Nat → List (List Nat) → Prop
  | [], [] => True
  | a :: as, b :: bs => Below a b ∧ Bounded a (assemble as bs) ∧ Valid as bs
  | _, _ => False

theorem sections_sound (s : List Nat) (bs : List (List Nat)) (h : Valid s bs) :
    norm (assemble s bs) = s := by
  induction s generalizing bs with
  | nil =>
    cases bs
    · rfl
    · simp [Valid] at h
  | cons a s ih =>
    cases bs with
    | nil => simp [Valid] at h
    | cons b bs =>
      obtain ⟨hb, hr, hs⟩ := h
      simpa [assemble, ih bs hs] using block b (assemble s bs) a hb hr

theorem sections_complete (w : List Nat) :
    ∃ bs, Valid (norm w) bs ∧ assemble (norm w) bs = w := by
  induction w with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons x w ih =>
    obtain ⟨bs, hv, he⟩ := ih
    by_cases ht : test x w = true
    · rw [show norm (x :: w) = x :: norm w by simp [norm,ht]]
      refine ⟨[] :: bs, ⟨by simp [Below], ?_, hv⟩, ?_⟩
      · rw [he]; exact test_true.mp ht
      · simp [assemble,he]
    · have hnorm : norm (x :: w) = norm w := by simp [norm,ht]
      rw [hnorm]
      cases hn : norm w with
      | nil =>
        have hw := (norm_nil w).mp hn
        simp [test,hw] at ht
      | cons a s =>
        rw [hn] at hv he
        have hm := (head_max hn).2
        have hxa : x < a := by
          apply Nat.lt_of_not_ge
          intro hna
          exact ht (test_true.mpr (fun i hi => Nat.le_trans (hm i hi) (by omega)))
        cases bs with
        | nil => simp [Valid] at hv
        | cons b bs =>
          obtain ⟨hb, hr, hs⟩ := hv
          refine ⟨(x :: b) :: bs, ⟨?_, hr, hs⟩, ?_⟩
          · intro i hi
            rcases List.mem_cons.mp hi with e | hi
            · exact e.symm ▸ hxa
            · exact hb i hi
          · simpa [assemble] using congrArg (List.cons x) he

def cut (a : Nat) : List Nat → List Nat × List Nat
  | [] => ([],[])
  | x :: w => if x < a then
      let (b,r) := cut a w
      (x :: b,r)
    else ([], x :: w)

theorem cut_block (a : Nat) (b r : List Nat) (hb : Below a b) :
    cut a (b ++ a :: r) = (b, a :: r) := by
  induction b with
  | nil => simp [cut]
  | cons x b ih =>
    have hx := hb x (by simp)
    have hh := ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))
    simp [cut,hx,hh]

theorem sections_unique (s : List Nat) (bs cs : List (List Nat))
    (hb : Valid s bs) (hc : Valid s cs) (e : assemble s bs = assemble s cs) :
    bs = cs := by
  induction s generalizing bs cs with
  | nil =>
    cases bs <;> cases cs <;> simp_all [Valid]
  | cons a s ih =>
    cases bs with
    | nil => simp [Valid] at hb
    | cons b bs =>
      cases cs with
      | nil => simp [Valid] at hc
      | cons c cs =>
        obtain ⟨hb, _, hv⟩ := hb
        obtain ⟨hc, _, hw⟩ := hc
        have ec := congrArg (cut a) e
        change cut a (b ++ a :: assemble s bs) = cut a (c ++ a :: assemble s cs) at ec
        rw [cut_block a b _ hb, cut_block a c _ hc] at ec
        have eb : b = c := congrArg Prod.fst ec
        have et := (List.cons.inj (congrArg Prod.snd ec)).2
        rw [eb, ih bs cs hv hw et]

theorem exact_sections (w s : List Nat) :
    norm w = s ↔ ∃ bs, Valid s bs ∧ assemble s bs = w := by
  constructor
  · intro e
    simpa [e] using sections_complete w
  · rintro ⟨bs, hb, e⟩
    simpa [e] using sections_sound s bs hb

def SmallBlocks : List Nat → List (List Nat) → Prop
  | [], [] => True
  | a :: as, b :: bs => Below a b ∧ SmallBlocks as bs
  | _, _ => False

theorem assemble_bound (s : List Nat) (bs : List (List Nat)) (a : Nat)
    (hs : Bounded a s) (hb : SmallBlocks s bs) : Bounded a (assemble s bs) := by
  induction s generalizing bs with
  | nil =>
    intro x hx
    simp [assemble] at hx
  | cons d s ih =>
    cases bs with
    | nil => simp [SmallBlocks] at hb
    | cons b bs =>
      obtain ⟨hb, ht⟩ := hb
      have hd : d ≤ a := hs d (by simp)
      have hr : Bounded a (assemble s bs) := ih bs
        (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ht
      intro x hx
      change x ∈ b ++ d :: assemble s bs at hx
      rcases List.mem_append.mp hx with h | h
      · exact Nat.le_trans (Nat.le_of_lt (hb x h)) hd
      · rcases List.mem_cons.mp h with e | h
        · exact e.symm ▸ hd
        · exact hr x h

theorem sections_independent (s : List Nat) (bs : List (List Nat))
    (hs : s.Pairwise (fun a b => b ≤ a)) : Valid s bs ↔ SmallBlocks s bs := by
  induction s generalizing bs with
  | nil => cases bs <;> simp [Valid,SmallBlocks]
  | cons a s ih =>
    cases bs with
    | nil => simp [Valid,SmallBlocks]
    | cons b bs =>
      obtain ⟨hs, ht⟩ := List.pairwise_cons.mp hs
      constructor
      · rintro ⟨hb, _, hh⟩
        exact ⟨hb, (ih bs ht).mp hh⟩
      · rintro ⟨hb, hh⟩
        exact ⟨hb, assemble_bound s bs a hs hh, (ih bs ht).mpr hh⟩

theorem height_bound_iff (w : List Nat) (h : Nat → Nat) (m : Nat)
    (monotone : ∀ ⦃a b⦄, a ≤ b → h a ≤ h b) :
    (∀ x ∈ norm w, h x ≤ m) ↔ (∀ x ∈ w, h x ≤ m) := by
  constructor
  · intro hl x hx
    cases hn : norm w with
    | nil =>
      have hw := (norm_nil w).mp hn
      simp [hw] at hx
    | cons a s =>
      have ha : a ∈ norm w := by simp [hn]
      exact Nat.le_trans (monotone ((head_max hn).2 x hx)) (hl a ha)
  · intro hh x hx
    exact hh x (mem_raw hx)

def LexLT : List Nat → List Nat → Prop
  | [], _ :: _ => True
  | x :: xs, y :: ys => x < y ∨ x = y ∧ LexLT xs ys
  | _, _ => False

theorem sublevel_step (w : List Nat) (a : Nat) (s : List Nat) :
    LexLT (norm w) (a :: s) ↔ Below a w ∨
      ∃ b r, Below a b ∧ Bounded a r ∧ w = b ++ a :: r ∧ LexLT (norm r) s := by
  constructor
  · intro h
    cases hn : norm w with
    | nil =>
      left
      simp [(norm_nil w).mp hn, Below]
    | cons d ds =>
      rw [hn] at h
      change d < a ∨ d = a ∧ LexLT ds s at h
      rcases h with hh | ⟨rfl, hh⟩
      · left
        exact fun x hx => Nat.lt_of_le_of_lt ((head_max hn).2 x hx) hh
      · right
        obtain ⟨bs, hb, e⟩ := (exact_sections w (d :: ds)).mp hn
        cases bs with
        | nil => simp [Valid] at hb
        | cons b bs =>
          obtain ⟨hb, hr, hs⟩ := hb
          exact ⟨b, assemble ds bs, hb, hr, e.symm, by simpa [sections_sound ds bs hs] using hh⟩
  · rintro (hb | ⟨b, r, hb, hr, rfl, hh⟩)
    · cases hn : norm w with
      | nil => trivial
      | cons d ds =>
        exact Or.inl (hb d ((head_max hn).1))
    · rw [block b r a hb hr]
      exact Or.inr ⟨rfl,hh⟩

theorem lex_irrefl (s : List Nat) : ¬ LexLT s s := by
  induction s with
  | nil => exact id
  | cons a s ih => simp [LexLT,ih]

theorem lex_trans {s t u : List Nat} (h : LexLT s t) (g : LexLT t u) :
    LexLT s u := by
  induction s generalizing t u with
  | nil =>
    cases t with
    | nil => exact False.elim h
    | cons y t =>
      cases u with
      | nil => exact False.elim g
      | cons z u => trivial
  | cons x s ih =>
    cases t with
    | nil => exact False.elim h
    | cons y t =>
      cases u with
      | nil => exact False.elim g
      | cons z u =>
        change x < y ∨ x = y ∧ LexLT s t at h
        change y < z ∨ y = z ∧ LexLT t u at g
        change x < z ∨ x = z ∧ LexLT s u
        rcases h with h | ⟨rfl,h⟩ <;> rcases g with g | ⟨rfl,g⟩
        · exact Or.inl (Nat.lt_trans h g)
        · exact Or.inl h
        · exact Or.inl g
        · exact Or.inr ⟨rfl,ih h g⟩

theorem lex_snoc_rule (s : List Nat) (a : Nat) (hs : s.Pairwise (fun x y => y ≤ x)) :
    LexLT s (s.filter (fun x => decide (a ≤ x)) ++ [a]) := by
  induction s with
  | nil => trivial
  | cons x s ih =>
    obtain ⟨hb,hr⟩ := List.pairwise_cons.mp hs
    by_cases hax : a ≤ x
    · have h : decide (a ≤ x) = true := by simp [hax]
      simp only [List.filter_cons,h,if_true,List.cons_append,LexLT]
      exact Or.inr ⟨trivial,ih hr⟩
    · have h : decide (a ≤ x) = false := by simp [hax]
      have hf : s.filter (fun x => decide (a ≤ x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi hh
        have hai : a ≤ i := of_decide_eq_true hh
        exact hax (Nat.le_trans hai (hb i hi))
      have hf' : (x :: s).filter (fun y => decide (a ≤ y)) = [] := by
        simp [h,hf]
      rw [hf']
      exact Or.inl (by omega)

theorem norm_grow (w : List Nat) (a : Nat) : LexLT (norm w) (norm (w ++ [a])) := by
  rw [norm_snoc]
  exact lex_snoc_rule (norm w) a (descending w)

theorem norm_extend (w v : List Nat) (hv : v ≠ []) : LexLT (norm w) (norm (w ++ v)) := by
  induction v generalizing w with
  | nil => exact False.elim (hv rfl)
  | cons x v ih =>
    have hg := norm_grow w x
    by_cases h : v = []
    · simpa [h] using hg
    · have ht := ih (w ++ [x]) h
      rw [List.append_assoc,List.singleton_append] at ht
      exact lex_trans hg ht

theorem unique_normed_prefix (p q w : List Nat)
    (hp : p <+: w) (hq : q <+: w) (e : norm p = norm q) : p = q := by
  by_cases h : p.length = q.length
  · obtain ⟨a,hp⟩ := hp
    obtain ⟨b,hq⟩ := hq
    rw [← hp] at hq
    exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le
      (List.prefix_append p a) ⟨b,hq⟩ (Nat.le_of_eq h)) h
  · rcases Nat.lt_or_gt_of_ne h with hl | hl
    · obtain ⟨r,he⟩ := List.prefix_of_prefix_length_le hp hq (Nat.le_of_lt hl)
      have hn : r ≠ [] := by
        intro hr
        simp [hr] at he
        simp [he] at hl
      have hy := norm_extend p r hn
      rw [he, e] at hy
      exact False.elim (lex_irrefl _ hy)
    · obtain ⟨r,he⟩ := List.prefix_of_prefix_length_le hq hp (Nat.le_of_lt hl)
      have hn : r ≠ [] := by
        intro hr
        simp [hr] at he
        simp [he] at hl
      have hy := norm_extend q r hn
      rw [he, ← e] at hy
      exact False.elim (lex_irrefl _ hy)

inductive Bracketing where
  | leaf
  | pow (left right : Bracketing)

def spine : Bracketing → List Bracketing
  | .leaf => []
  | .pow l r => spine l ++ [r]

def build (w : List Bracketing) : Bracketing := w.foldl .pow .leaf

theorem build_spine (t : Bracketing) : build (spine t) = t := by
  induction t with
  | leaf => rfl
  | pow l r ih _ =>
    simp [spine,build,List.foldl_append,show List.foldl Bracketing.pow Bracketing.leaf (spine l) = l from ih]

theorem spine_fold (w : List Bracketing) (start : Bracketing) :
    spine (w.foldl .pow start) = spine start ++ w := by
  induction w generalizing start with
  | nil => simp
  | cons x w ih => simpa [List.foldl,spine,List.append_assoc] using ih (.pow start x)

theorem spine_build (w : List Bracketing) : spine (build w) = w := by
  simp [build,spine_fold,spine]

def leaves : Bracketing → Nat
  | .leaf => 1
  | .pow l r => leaves l + leaves r

theorem leaves_spine (t : Bracketing) : leaves t = 1 + ((spine t).map leaves).sum := by
  induction t with
  | leaf => rfl
  | pow l r ih _ =>
    simp [leaves,spine,List.sum_append]
    rw [ih, Nat.add_assoc]

theorem leaves_build (w : List Bracketing) :
    leaves (build w) = 1 + (w.map leaves).sum := by
  simpa [spine_build] using leaves_spine (build w)

#print axioms test_true
#print axioms mem_raw
#print axioms norm_nil
#print axioms head_max
#print axioms descending
#print axioms norm_snoc
#print axioms block
#print axioms sections_sound
#print axioms sections_complete
#print axioms cut_block
#print axioms sections_unique
#print axioms exact_sections
#print axioms assemble_bound
#print axioms sections_independent
#print axioms height_bound_iff
#print axioms sublevel_step
#print axioms lex_irrefl
#print axioms lex_trans
#print axioms lex_snoc_rule
#print axioms norm_grow
#print axioms norm_extend
#print axioms unique_normed_prefix
#print axioms build_spine
#print axioms spine_fold
#print axioms spine_build
#print axioms leaves_spine
#print axioms leaves_build

end OrdinalFibres
