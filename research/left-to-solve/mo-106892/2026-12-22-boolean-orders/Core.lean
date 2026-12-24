import Lean

namespace CrossBoolean

abbrev Cut := Nat → Nat

def CutOK (n : Nat) (f : Cut) : Prop :=
  (∀ ⦃i j : Nat⦄, i ≤ j → f i ≤ f j) ∧ (∀ i, f i ≤ n) ∧ (∀ i, n ≤ i → f i = n)

def Sorted (x : Cut) : Prop := ∀ ⦃i j : Nat⦄, i ≤ j → x i ≤ x j

def TypeOf (n : Nat) (x y f : Cut) : Prop :=
  ∀ i j, i < n → j < n → (x i < y j ↔ f i ≤ j)

def lower (g : Cut) (k : Nat) : Nat :=
  if k = 0 then 0 else g (k - 1)

def PairBounds (n : Nat) (f g h : Cut) : Prop :=
  ∀ i, i < n → lower g (f i) ≤ h i ∧ h i ≤ g (f i)

theorem actual_bounds {n : Nat} {x y z f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (hxy : TypeOf n x y f) (hyz : TypeOf n y z g) (hxz : TypeOf n x z h) :
    PairBounds n f g h := by
  intro i hi
  constructor
  · by_cases h0 : f i = 0
    · simp [lower, h0]
    · simp only [lower, h0, if_false]
      apply Classical.byContradiction
      intro hlt
      have hj : h i < g (f i - 1) := by omega
      have hhn := hh.2.1 i
      have hgn := hg.2.1 (f i - 1)
      have hfn := hf.2.1 i
      have hk : f i - 1 < n := by omega
      have hl : h i < n := by omega
      have hxz' := (hxz i (h i) hi hl).2 (by omega)
      have hyx : y (f i - 1) ≤ x i := by
        apply Classical.byContradiction
        intro hlt
        have := (hxy i (f i-1) hi hk).1 (by omega)
        omega
      have := (hyz (f i - 1) (h i) hk hl).1 (by omega)
      omega
  · apply Classical.byContradiction
    intro hlt
    have hj : g (f i) < h i := by omega
    have hhn := hh.2.1 i
    have hfn := hf.2.1 i
    have hgn : g (f i) < n := by omega
    have hk : f i < n := by
      apply Classical.byContradiction
      intro hc
      have := hg.2.2 (f i) (by omega)
      omega
    have := (hxy i (f i) hi hk).2 (by omega)
    have := (hyz (f i) (g (f i)) hk hgn).2 (by omega)
    have := (hxz i (g (f i)) hi hgn).1 (by omega)
    omega

theorem no_forward_cycle {n : Nat} {f g h : Cut} (hg : CutOK n g)
    (H : PairBounds n f g h) {i j k : Nat} (hi : i < n)
    (a : f i ≤ j) (b : g j ≤ k) : h i ≤ k := by
  have := (H i hi).2
  have := hg.1 a
  omega

theorem no_reverse_cycle {n : Nat} {f g h : Cut} (hg : CutOK n g)
    (H : PairBounds n f g h) {i j k : Nat} (hi : i < n)
    (a : j < f i) (b : k < g j) : k < h i := by
  have h0 : f i ≠ 0 := by omega
  have hh := (H i hi).1
  simp only [lower, h0, if_false] at hh
  have := hg.1 (show j ≤ f i - 1 by omega)
  omega

theorem isCut_comp {n : Nat} {f g : Cut} (hf : CutOK n f) (hg : CutOK n g) :
    CutOK n (g ∘ f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact hg.1 (hf.1 hij)
  · exact fun i => hg.2.1 (f i)
  · intro i hi
    change g (f i) = n
    rw [hf.2.2 i hi, hg.2.2 n (by omega)]

theorem right_endpoint {n : Nat} {f g : Cut} (hg : CutOK n g) :
    PairBounds n f g (g ∘ f) := by
  intro i _
  change lower g (f i) ≤ g (f i) ∧ g (f i) ≤ g (f i)
  refine ⟨?_, Nat.le_refl _⟩
  by_cases h0 : f i = 0
  · simp [lower, h0]
  · simp only [lower, h0, if_false]
    exact hg.1 (by omega)

def full (n : Nat) : Cut := fun _ => n

def Closed (n : Nat) (S : Cut → Prop) : Prop :=
  ∀ f g h, S f → S g → CutOK n h → PairBounds n f g h → S h

theorem closure_comp {n : Nat} {S : Cut → Prop}
    (good : ∀ f, S f → CutOK n f) (cl : Closed n S)
    {f g : Cut} (hf : S f) (hg : S g) : S (g ∘ f) :=
  cl f g _ hf hg (isCut_comp (good f hf) (good g hg)) (right_endpoint (good g hg))

theorem raise_to_top {n : Nat} {S : Cut → Prop}
    (good : ∀ f, S f → CutOK n f) (cl : Closed n S)
    (mv : ∀ i, i < n → ∃ f, S f ∧ i < f i) :
    ∀ i, i < n → ∃ f, S f ∧ f i = n := by
  have p : ∀ d, ∀ i, i < n → n-i = d → ∃ f, S f ∧ f i = n := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hi he
      obtain ⟨f, fs, fm⟩ := mv i hi
      have fb := (good f fs).2.1 i
      by_cases hfn : f i = n
      · exact ⟨f, fs, hfn⟩
      · have hlt : n - f i < d := by omega
        obtain ⟨g, gs, ge⟩ := ih (n-f i) hlt (f i) (by omega) rfl
        exact ⟨g ∘ f, closure_comp good cl fs gs, ge⟩
  exact fun i hi => p (n-i) i hi rfl

theorem coordinate_exists {n : Nat} {S : Cut → Prop} (hn : 0 < n)
    (good : ∀ f, S f → CutOK n f) (cl : Closed n S) (nofull : ¬ S (full n)) :
    ∃ i, i < n ∧ ∀ f, S f → f i ≤ i := by
  classical
  apply Classical.byContradiction
  intro z
  have mv : ∀ i, i < n → ∃ f, S f ∧ i < f i := by
    intro i hi
    apply Classical.byContradiction
    intro hnone
    apply z
    refine ⟨i, hi, ?_⟩
    intro f fs
    by_cases hfi : f i ≤ i
    · exact hfi
    · exact False.elim (hnone ⟨f, fs, by omega⟩)
  obtain ⟨f, fs, fe⟩ := raise_to_top good cl mv 0 hn
  have allfull : f = full n := by
    funext j
    have := (good f fs).1 (show 0 ≤ j by omega)
    have := (good f fs).2.1 j
    unfold full
    omega
  rw [allfull] at fs
  exact nofull fs

def coordinate (n i : Nat) (f : Cut) : Prop := CutOK n f ∧ f i ≤ i

theorem coordinate_closed {n i : Nat} (hi : i < n) : Closed n (coordinate n i) := by
  intro f g h hf hg hh bh
  refine ⟨hh, ?_⟩
  have pg := hg.1.1 hf.2
  have := (bh i hi).2
  exact Nat.le_trans this (Nat.le_trans pg hg.2)

def pointCut (n i j : Nat) : Nat := if j ≤ i then i else n

theorem pointCut_ok {n i : Nat} (hi : i < n) : CutOK n (pointCut n i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j k h
    unfold pointCut
    split <;> split <;> omega
  · intro j
    unfold pointCut
    split <;> omega
  · intro j h
    unfold pointCut
    split <;> omega

theorem pointCut_separator {n i j : Nat} (hi : i < n) (hj : j < n) :
    coordinate n j (pointCut n i) ↔ i = j := by
  constructor
  · intro h
    have hz := h.2
    unfold pointCut at hz
    split at hz <;> omega
  · intro h
    subst j
    exact ⟨pointCut_ok hi, by simp [pointCut]⟩

def belowId (n : Nat) (f : Cut) : Prop := CutOK n f ∧ ∀ i, i < n → f i ≤ i

def idCut (n : Nat) (i : Nat) : Nat := min i n

def hole (n t i : Nat) : Nat := if i = t then t-1 else min i n

theorem upper_below {n : Nat} {f g h : Cut} (hf : belowId n f)
    (hg : belowId n g) (hh : CutOK n h) (bh : PairBounds n f g h) :
    belowId n h := by
  refine ⟨hh, ?_⟩
  intro i hi
  have a := (bh i hi).2
  have b := hf.2 i hi
  have c := hg.2 (f i) (by omega)
  omega

theorem outside_hole_agree {n t : Nat} {f g : Cut}
    (hf : belowId n f) (hg : belowId n g) (bh : PairBounds n f g (hole n t))
    {i : Nat} (hi : i < n) (hit : i ≠ t) : f i = i ∧ g i = i := by
  have u := (bh i hi).2
  simp only [hole, hit, if_false, Nat.min_eq_left (by omega : i≤n)] at u
  have a := hf.2 i hi
  have b : f i < n := by omega
  have c := hg.2 (f i) b
  have d := hg.2 i hi
  have e : f i = i := by omega
  rw [e] at u
  omega

theorem either_id_or_hole {n t : Nat} {f : Cut} (ht : 0 < t) (htn : t < n)
    (hf : belowId n f) (other : ∀ i, i < n → i ≠ t → f i = i) :
    f = idCut n ∨ f = hole n t := by
  have hd : t-1 < n := by omega
  have hm : t-1 ≠ t := by omega
  have h := hf.1.1 (show t-1≤t by omega)
  rw [other (t-1) hd hm] at h
  have ht' := hf.2 t htn
  have hw : f t = t ∨ f t = t-1 := by omega
  rcases hw with h0|h1
  · left
    funext i
    unfold idCut
    by_cases hi : i < n
    · rw [Nat.min_eq_left (by omega : i≤n)]
      by_cases he : i=t
      · simpa [he] using h0
      · exact other i hi he
    · rw [Nat.min_eq_right (by omega : n≤i)]
      exact hf.1.2.2 i (by omega)
  · right
    funext i
    unfold hole
    by_cases he : i=t
    · simpa [he] using h1
    · simp only [he, if_false]
      by_cases hi : i < n
      · rw [Nat.min_eq_left (by omega : i≤n)]
        exact other i hi he
      · rw [Nat.min_eq_right (by omega : n≤i)]
        exact hf.1.2.2 i (by omega)

theorem unique_sharp_pair {n t : Nat} {f g : Cut} (ht : 0<t) (htn : t<n)
    (hf : belowId n f) (hg : belowId n g) (hf' : f ≠ hole n t) (hg' : g ≠ hole n t)
    (bh : PairBounds n f g (hole n t)) : f = idCut n ∧ g = idCut n := by
  constructor
  · exact (either_id_or_hole ht htn hf (fun i hi hi' => (outside_hole_agree hf hg bh hi hi').1)).resolve_right hf'
  · exact (either_id_or_hole ht htn hg (fun i hi hi' => (outside_hole_agree hf hg bh hi hi').2)).resolve_right hg'

inductive Color where
  | x | y | z
  deriving DecidableEq

abbrev Event := Color × Nat

def before (f g h : Cut) : Event → Event → Prop
  | (.x,i),(.x,j) => i<j
  | (.y,i),(.y,j) => i<j
  | (.z,i),(.z,j) => i<j
  | (.x,i),(.y,j) => f i ≤ j
  | (.y,j),(.x,i) => j < f i
  | (.y,i),(.z,j) => g i ≤ j
  | (.z,j),(.y,i) => j < g i
  | (.x,i),(.z,j) => h i ≤ j
  | (.z,j),(.x,i) => j < h i

instance (f g h : Cut) : DecidableRel (before f g h) := fun ⟨c,i⟩ ⟨d,j⟩ => by
  cases c <;> cases d <;> unfold before <;> infer_instance

theorem before_irrefl (f g h : Cut) (a : Event) : ¬ before f g h a a := by
  obtain ⟨c,i⟩ := a
  cases c <;> simp [before]

theorem before_complete (f g h : Cut) (a b : Event) :
    before f g h a b ∨ a = b ∨ before f g h b a := by
  obtain ⟨c,i⟩ := a
  obtain ⟨d,j⟩ := b
  cases c <;> cases d <;> simp [before, Prod.mk.injEq] <;> omega

theorem before_acyclic {n : Nat} {f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (bh : PairBounds n f g h)
    {a b c : Event} (ha : a.2<n) (hb : b.2<n) (hc : c.2<n)
    (ab : before f g h a b) (bc : before f g h b c) (ca : before f g h c a) : False := by
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  obtain ⟨w,k⟩ := c
  simp only at ha hb hc
  cases u <;> cases v <;> cases w <;> simp only [before] at ab bc ca
  · omega
  · have := hf.1 (Nat.le_of_lt ab)
    omega
  · have := hh.1 (Nat.le_of_lt ab)
    omega
  · have := hf.1 (Nat.le_of_lt ca)
    omega
  · omega
  · have := no_forward_cycle hg bh ha ab bc
    omega
  · have := hh.1 (Nat.le_of_lt ca)
    omega
  · have := no_reverse_cycle hg bh ha ca bc
    omega
  · omega
  · have := hf.1 (Nat.le_of_lt bc)
    omega
  · omega
  · have := no_reverse_cycle hg bh hb ab ca
    omega
  · omega
  · omega
  · have := hg.1 (Nat.le_of_lt ab)
    omega
  · have := no_forward_cycle hg bh hc ca ab
    omega
  · have := hg.1 (Nat.le_of_lt ca)
    omega
  · omega
  · have := hh.1 (Nat.le_of_lt bc)
    omega
  · have := no_forward_cycle hg bh hb bc ca
    omega
  · omega
  · have := no_reverse_cycle hg bh hc bc ab
    omega
  · have := hg.1 (Nat.le_of_lt bc)
    omega
  · omega
  · omega
  · omega
  · omega

theorem before_trans {n : Nat} {f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (bh : PairBounds n f g h)
    {a b c : Event} (ha : a.2<n) (hb : b.2<n) (hc : c.2<n)
    (ab : before f g h a b) (bc : before f g h b c) : before f g h a c := by
  rcases before_complete f g h a c with h|e|r
  · exact h
  · subst c
    exfalso
    obtain ⟨ac,ai⟩ := a
    obtain ⟨bc0,bi⟩ := b
    cases ac <;> cases bc0 <;> simp only [before] at ab bc <;> omega
  · exact False.elim (before_acyclic hf hg hh bh ha hb hc ab bc r)

def events (n : Nat) : List Event :=
  (List.range n).flatMap (fun i => [(.x,i),(.y,i),(.z,i)])

theorem mem_events (n : Nat) (a : Event) : a ∈ events n ↔ a.2 < n := by
  obtain ⟨c,i⟩ := a
  cases c <;> simp [events, Prod.mk.injEq]

theorem before_asymm (f g h : Cut) (a b : Event) :
    before f g h a b → ¬ before f g h b a := by
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  cases u <;> cases v <;> simp only [before] <;> omega

theorem count_le_strict {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ v ∈ l, p v = true → q v = true) :
    l.countP p ≤ l.countP q ∧
    ((∃ v ∈ l, p v = false ∧ q v = true) → l.countP p < l.countP q) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun v hv => h v (by simp [hv]))
    rw [List.countP_cons, List.countP_cons]
    have ha := h a (by simp)
    have hl := ih'.1
    constructor
    · cases hp : p a <;> cases hq : q a <;> simp_all <;> omega
    · rintro ⟨v,hv,hp,hq⟩
      cases List.mem_cons.mp hv with
      | inl ev =>
        subst v
        simp [hp,hq]
        omega
      | inr ev =>
        have := ih'.2 ⟨v,ev,hp,hq⟩
        cases hp' : p a <;> cases hq' : q a <;> simp_all <;> omega

def rank (n : Nat) (f g h : Cut) (a : Event) : Nat :=
  (events n).countP (fun b => decide (before f g h b a))

theorem rank_lt_of_before {n : Nat} {f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (bh : PairBounds n f g h)
    {a b : Event} (ha : a.2 < n) (hb : b.2 < n)
    (ab : before f g h a b) : rank n f g h a < rank n f g h b := by
  unfold rank
  apply (count_le_strict _ _ _ ?_).2
  · refine ⟨a, (mem_events n a).2 ha, ?_, ?_⟩
    · exact decide_eq_false (before_irrefl f g h a)
    · exact decide_eq_true ab
  · intro c hc hw
    exact decide_eq_true (before_trans hf hg hh bh ((mem_events n c).1 hc) ha hb (of_decide_eq_true hw) ab)

theorem rank_before_iff {n : Nat} {f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (bh : PairBounds n f g h)
    {a b : Event} (ha : a.2 < n) (hb : b.2 < n) :
    rank n f g h a < rank n f g h b ↔ before f g h a b := by
  refine ⟨?_, rank_lt_of_before hf hg hh bh ha hb⟩
  intro less
  rcases before_complete f g h a b with ab|e|ba
  · exact ab
  · subst b
    omega
  · have := rank_lt_of_before hf hg hh bh hb ha ba
    omega

def SortedOn (n : Nat) (x : Cut) : Prop :=
  ∀ i j, i ≤ j → j < n → x i ≤ x j

theorem realize {n : Nat} {f g h : Cut}
    (hf : CutOK n f) (hg : CutOK n g) (hh : CutOK n h)
    (bh : PairBounds n f g h) :
    ∃ x y z, SortedOn n x ∧ SortedOn n y ∧ SortedOn n z ∧
      TypeOf n x y f ∧ TypeOf n y z g ∧ TypeOf n x z h := by
  refine ⟨(fun i => rank n f g h (.x,i)), (fun i => rank n f g h (.y,i)),
    (fun i => rank n f g h (.z,i)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j ij jn
    by_cases he : i=j
    · simp [he]
    · exact Nat.le_of_lt (rank_lt_of_before hf hg hh bh (a := (.x,i)) (b := (.x,j))
        (by change i<n; omega) (by exact jn) (by change i<j; omega))
  · intro i j ij jn
    by_cases he : i=j
    · simp [he]
    · exact Nat.le_of_lt (rank_lt_of_before hf hg hh bh (a := (.y,i)) (b := (.y,j))
        (by change i<n; omega) (by exact jn) (by change i<j; omega))
  · intro i j ij jn
    by_cases he : i=j
    · simp [he]
    · exact Nat.le_of_lt (rank_lt_of_before hf hg hh bh (a := (.z,i)) (b := (.z,j))
        (by change i<n; omega) (by exact jn) (by change i<j; omega))
  · intro i j hi hj
    exact rank_before_iff hf hg hh bh (a := (.x,i)) (b := (.y,j)) hi hj
  · intro i j hi hj
    exact rank_before_iff hf hg hh bh (a := (.y,i)) (b := (.z,j)) hi hj
  · intro i j hi hj
    exact rank_before_iff hf hg hh bh (a := (.x,i)) (b := (.z,j)) hi hj

theorem unique_cut {n : Nat} {x y f g : Cut}
    (hf : CutOK n f) (hg : CutOK n g)
    (tf : TypeOf n x y f) (tg : TypeOf n x y g) : f = g := by
  funext i
  by_cases hi : i<n
  · have fi := hf.2.1 i
    have gi := hg.2.1 i
    by_cases hf' : f i < g i
    · have h := (tg i (f i) hi (by omega)).1 ((tf i (f i) hi (by omega)).2 (by omega))
      omega
    · by_cases hg' : g i < f i
      · have h := (tf i (g i) hi (by omega)).1 ((tg i (g i) hi (by omega)).2 (by omega))
        omega
      · omega
  · rw [hf.2.2 i (by omega), hg.2.2 i (by omega)]

def Rel (n : Nat) (S : Cut → Prop) (x y : Cut) : Prop :=
  ∃ f, S f ∧ TypeOf n x y f

def TransOn (n : Nat) (S : Cut → Prop) : Prop :=
  ∀ x y z, SortedOn n x → SortedOn n y → SortedOn n z → Rel n S x y → Rel n S y z → Rel n S x z

def findCut (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if findCut p n < n then findCut p n else if p n then n else n+1

theorem findCut_bounds (p : Nat → Bool) (n : Nat) : findCut p n ≤ n := by
  induction n with
  | zero => simp [findCut]
  | succ n ih =>
    simp only [findCut]
    split
    · omega
    · split <;> omega

theorem findCut_sound (p : Nat → Bool) (n : Nat) :
    findCut p n < n → p (findCut p n) = true := by
  induction n with
  | zero => simp [findCut]
  | succ n ih =>
    simp only [findCut]
    split
    · intro _
      exact ih (by assumption)
    · split <;> simp_all

theorem findCut_min (p : Nat → Bool) (n : Nat) :
    ∀ j, j<n → p j=true → findCut p n ≤ j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj ph
    simp only [findCut]
    split
    · by_cases jn : j<n
      · exact ih j jn ph
      · omega
    · have no : ¬findCut p n < n := by assumption
      have je : j = n := by
        apply Classical.byContradiction
        intro ine
        have := ih j (by omega) ph
        omega
      subst j
      simp [ph]

theorem exact_classification {n : Nat} {S : Cut → Prop} (good : ∀ f, S f → CutOK n f) :
    TransOn n S ↔ Closed n S := by
  constructor
  · intro tr f g h fs gs hok bh
    obtain ⟨x,y,z,sx,sy,sz,tf,tg,th⟩ := realize (good f fs) (good g gs) hok bh
    obtain ⟨k,ks,tk⟩ := tr x y z sx sy sz ⟨f,fs,tf⟩ ⟨g,gs,tg⟩
    rw [unique_cut (good k ks) hok tk th] at ks
    exact ks
  · intro cl x y z sx _ sz hxy hyz
    obtain ⟨f,fs,tf⟩ := hxy
    obtain ⟨g,gs,tg⟩ := hyz
    let f0 (i : Nat) : Nat := if i<n then findCut (fun j => decide (x i < z j)) n else n
    have ft : TypeOf n x z f0 := by
      intro i j hi hj
      simp only [f0, if_pos hi]
      constructor
      · intro h
        exact findCut_min _ _ j hj (decide_eq_true h)
      · intro h
        have hfi : findCut (fun j => decide (x i < z j)) n < n := by omega
        have spec := of_decide_eq_true (findCut_sound _ _ hfi)
        exact Nat.lt_of_lt_of_le spec (sz _ _ h hj)
    have f0bound : ∀ i, f0 i ≤ n := by
      intro i
      unfold f0
      split
      · exact findCut_bounds _ _
      · omega
    have f0tail : ∀ i, n≤i → f0 i=n := by
      intro i hi
      simp [f0, show ¬i<n by omega]
    have f0mono : ∀ ⦃i j : Nat⦄, i≤j → f0 i≤f0 j := by
      intro i j ij
      by_cases hj : j<n
      · by_cases hj0 : f0 j<n
        · have h := (ft j (f0 j) hj hj0).2 (by omega)
          exact (ft i (f0 j) (by omega) hj0).1 (Nat.lt_of_le_of_lt (sx i j ij hj) h)
        · have := f0bound i
          omega
      · rw [f0tail j (by omega)]
        exact f0bound i
    have fh : CutOK n f0 := ⟨f0mono,f0bound,f0tail⟩
    exact ⟨f0, cl f g f0 fs gs fh (actual_bounds (good f fs) (good g gs) fh tf tg ft), ft⟩

def IrreflOn (n : Nat) (S : Cut → Prop) : Prop :=
  ∀ x, SortedOn n x → ¬ Rel n S x x

theorem full_for_constant (n : Nat) : TypeOf n (fun _ => 0) (fun _ => 0) (full n) := by
  intro i j hi hj
  simp [full, show ¬ n ≤ j by omega]

theorem irrefl_excludes_full {n : Nat} {S : Cut → Prop} (h : IrreflOn n S) :
    ¬ S (full n) := by
  intro sf
  exact h (fun _ => 0) (fun _ _ _ _ => Nat.le_refl _) ⟨full n, sf, full_for_constant n⟩

theorem represented_dominator {n i : Nat} {S : Cut → Prop} (hi : i<n)
    (hit : ∀ f, S f → f i≤i) {x y : Cut} (h : Rel n S x y) : x i<y i := by
  obtain ⟨f,fs,tf⟩ := h
  exact (tf i i hi hi).2 (hit f fs)

theorem all_boolean_orders {n : Nat} {S : Cut → Prop} (hn : 0<n)
    (good : ∀ f, S f → CutOK n f) :
    (TransOn n S ∧ IrreflOn n S) ↔ (Closed n S ∧ ¬ S (full n)) := by
  constructor
  · rintro ⟨ht,hr⟩
    exact ⟨(exact_classification good).1 ht, irrefl_excludes_full hr⟩
  · rintro ⟨cl,hr⟩
    obtain ⟨i,hi,hit⟩ := coordinate_exists hn good cl hr
    refine ⟨(exact_classification good).2 cl, ?_⟩
    intro x _ hx
    have := represented_dominator hi hit hx
    omega

theorem any_order_contained {n : Nat} {S : Cut → Prop} (hn : 0<n)
    (good : ∀ f, S f → CutOK n f) (ht : TransOn n S) (hr : IrreflOn n S) :
    ∃ i, i<n ∧ ∀ f, S f → coordinate n i f := by
  obtain ⟨i,hi,k⟩ := coordinate_exists hn good ((exact_classification good).1 ht) (irrefl_excludes_full hr)
  exact ⟨i,hi,fun f sf => ⟨good f sf,k f sf⟩⟩

theorem coordinate_is_order {n i : Nat} (hi : i<n) :
    TransOn n (coordinate n i) ∧ IrreflOn n (coordinate n i) := by
  constructor
  · exact (exact_classification (fun _ h => h.1)).2 (coordinate_closed hi)
  · intro x _ hx
    have := represented_dominator hi (fun _ h => h.2) hx
    omega

theorem coordinate_maximal {n i : Nat} {S : Cut → Prop}
    (hi : i<n) (good : ∀ f, S f → CutOK n f)
    (ht : TransOn n S) (hr : IrreflOn n S)
    (below : ∀ f, coordinate n i f → S f) :
    ∀ f, S f ↔ coordinate n i f := by
  obtain ⟨j,hj,hit⟩ := any_order_contained (by omega) good ht hr
  have hc : coordinate n i (pointCut n i) := (pointCut_separator hi hi).2 rfl
  have ij : i=j := (pointCut_separator hi hj).1 (hit _ (below _ hc))
  subst j
  exact fun f => ⟨hit f, below f⟩

def DownClosed (n : Nat) (S : Cut → Prop) : Prop :=
  ∀ x y, S y → CutOK n x → (∀ i, i<n → x i≤y i) → S x

theorem monotone_specialization {n : Nat} {S : Cut → Prop}
    (good : ∀ f, S f → CutOK n f) (down : DownClosed n S) :
    Closed n S ↔ ∀ f g : Cut, S f → S g → S (g ∘ f) := by
  constructor
  · exact fun c _ _ sf sg => closure_comp good c sf sg
  · intro mul f g h sf sg hok bh
    exact down h (g ∘ f) (mul f g sf sg) hok (fun i hi => (bh i hi).2)

end CrossBoolean

#print axioms CrossBoolean.actual_bounds
#print axioms CrossBoolean.no_forward_cycle
#print axioms CrossBoolean.no_reverse_cycle
#print axioms CrossBoolean.isCut_comp
#print axioms CrossBoolean.right_endpoint
#print axioms CrossBoolean.closure_comp
#print axioms CrossBoolean.raise_to_top
#print axioms CrossBoolean.coordinate_exists
#print axioms CrossBoolean.coordinate_closed
#print axioms CrossBoolean.pointCut_ok
#print axioms CrossBoolean.pointCut_separator
#print axioms CrossBoolean.upper_below
#print axioms CrossBoolean.outside_hole_agree
#print axioms CrossBoolean.either_id_or_hole
#print axioms CrossBoolean.unique_sharp_pair
#print axioms CrossBoolean.before_irrefl
#print axioms CrossBoolean.before_complete
#print axioms CrossBoolean.before_acyclic
#print axioms CrossBoolean.before_trans
#print axioms CrossBoolean.mem_events
#print axioms CrossBoolean.before_asymm
#print axioms CrossBoolean.count_le_strict
#print axioms CrossBoolean.rank_lt_of_before
#print axioms CrossBoolean.rank_before_iff
#print axioms CrossBoolean.realize
#print axioms CrossBoolean.unique_cut
#print axioms CrossBoolean.findCut_bounds
#print axioms CrossBoolean.findCut_sound
#print axioms CrossBoolean.findCut_min
#print axioms CrossBoolean.exact_classification
#print axioms CrossBoolean.full_for_constant
#print axioms CrossBoolean.irrefl_excludes_full
#print axioms CrossBoolean.represented_dominator
#print axioms CrossBoolean.all_boolean_orders
#print axioms CrossBoolean.any_order_contained
#print axioms CrossBoolean.coordinate_is_order
#print axioms CrossBoolean.coordinate_maximal
#print axioms CrossBoolean.monotone_specialization
