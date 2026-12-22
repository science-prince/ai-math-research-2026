import Lean
namespace TihanyJoin

universe u v w
structure Graph (α : Type u) where
  adj : α → α → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

namespace Graph
variable {α : Type u} {β : Type v}

def ind (G : Graph α) (P : α → Prop) : Graph {x // P x} :=
  ⟨fun x y => G.adj x.1 y.1, fun h => G.symm h, fun x => G.loopless x.1⟩

def joinRel (G : Graph α) (J : Graph β) : α ⊕ β → α ⊕ β → Prop
  | .inl x, .inl y => G.adj x y
  | .inr x, .inr y => J.adj x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True

def join (G : Graph α) (J : Graph β) : Graph (α ⊕ β) where
  adj := joinRel G J
  symm := by
    intro x y h
    cases x <;> cases y
    · exact G.symm h
    · trivial
    · trivial
    · exact J.symm h
  loopless := by
    intro x
    cases x
    · exact G.loopless _
    · exact J.loopless _

def Colorable (G : Graph α) (r : Nat) : Prop :=
  ∃ c : α → Fin r, ∀ x y, G.adj x y → c x ≠ c y

def AtLeast (G : Graph α) (r : Nat) : Prop :=
  ∀ q, G.Colorable q → r ≤ q

def Exact (G : Graph α) (r : Nat) : Prop :=
  G.Colorable r ∧ G.AtLeast r

def Critical (G : Graph α) (r : Nat) : Prop :=
  G.Exact r ∧ ∀ x : α, (G.ind (fun y => y ≠ x)).Colorable (r - 1)

def Split (G : Graph α) (a b : Nat) : Prop :=
  ∃ P : α → Prop, (G.ind P).AtLeast a ∧ (G.ind (fun x => ¬ P x)).AtLeast b

theorem colorPull {G : Graph α} {J : Graph β} {r : Nat} (f : α → β)
    (hf : ∀ x y, G.adj x y → J.adj (f x) (f y)) (h : J.Colorable r) :
    G.Colorable r := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ f, fun x y hxy => hc _ _ (hf x y hxy)⟩

theorem colorMono {G : Graph α} {q r : Nat} (h : G.Colorable q) (hle : q ≤ r) :
    G.Colorable r := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => ⟨(c x).val, by omega⟩, ?_⟩
  intro x y hxy h
  exact hc x y hxy (Fin.ext (congrArg (@Fin.val r) h))

theorem exact_of_colorable {G : Graph α} {q : Nat} (h : G.Colorable q) :
    ∃ r, G.Exact r := by
  classical
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hex : ∃ t, t < q ∧ G.Colorable t
    · obtain ⟨t, ht, hct⟩ := hex
      exact ih t ht hct
    · exact ⟨q, h, fun t hct => by
        by_cases hlt : t < q
        · exact False.elim (hex ⟨t, hlt, hct⟩)
        · omega⟩

theorem ind_color (G : Graph α) (P : α → Prop) {r : Nat} (h : G.Colorable r) :
    (G.ind P).Colorable r :=
  colorPull Subtype.val (fun _ _ hxy => hxy) h

theorem colorJoin_upper {G : Graph α} {J : Graph β} {p q : Nat}
    (hG : G.Colorable p) (hJ : J.Colorable q) : (G.join J).Colorable (p+q) := by
  obtain ⟨c, hc⟩ := hG
  obtain ⟨d, hd⟩ := hJ
  let e : α ⊕ β → Fin (p+q) := fun x => match x with
    | .inl x => Fin.castAdd q (c x)
    | .inr y => Fin.natAdd p (d y)
  refine ⟨e, ?_⟩
  intro x y hxy he
  have hval := congrArg Fin.val he
  cases x <;> cases y
  · exact hc _ _ hxy (Fin.ext hval)
  · change (c _).val = p + (d _).val at hval
    omega
  · change p + (d _).val = (c _).val at hval
    omega
  · change p + (d _).val = p + (d _).val at hval
    exact hd _ _ hxy (Fin.ext (by omega))

theorem length_filter_compl {γ : Type w} (f : γ → Bool) (L : List γ) :
    (L.filter f).length + (L.filter (fun x => !(f x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

def rank {γ : Type w} [BEq γ] [LawfulBEq γ] (L : List γ) (x : γ) (hx : x ∈ L) :
    Fin L.length := ⟨L.idxOf x, List.idxOf_lt_length_of_mem hx⟩

theorem rank_inj {γ : Type w} [BEq γ] [LawfulBEq γ] {L : List γ}
    {x y : γ} {hx : x ∈ L} {hy : y ∈ L}
    (h : rank L x hx = rank L y hy) : x = y := by
  have hget := congrArg (fun i : Fin L.length => L[i.val]) h
  have ex := List.getElem_idxOf (x := x) (xs := L) (List.idxOf_lt_length_of_mem hx)
  have ey := List.getElem_idxOf (x := y) (xs := L) (List.idxOf_lt_length_of_mem hy)
  change L[L.idxOf x]'(List.idxOf_lt_length_of_mem hx) =
    L[L.idxOf y]'(List.idxOf_lt_length_of_mem hy) at hget
  rwa [ex, ey] at hget

theorem colorJoin_extract {G : Graph α} {J : Graph β} {r : Nat}
    (h : (G.join J).Colorable r) : ∃ p q, p+q = r ∧ G.Colorable p ∧ J.Colorable q := by
  classical
  obtain ⟨c, hc⟩ := h
  let used : Fin r → Bool := fun i => decide (∃ x : α, c (.inl x) = i)
  let left := (List.finRange r).filter used
  let right := (List.finRange r).filter (fun i => !(used i))
  refine ⟨left.length, right.length, ?_, ?_, ?_⟩
  · exact (length_filter_compl used _).trans List.length_finRange
  · have hleft (x : α) : c (.inl x) ∈ left := by
      simp [left, used, List.mem_finRange] 
    exact ⟨fun x => rank left (c (.inl x)) (hleft x),
      fun x y hxy he => hc (.inl x) (.inl y) hxy (rank_inj he)⟩
  · have hright (y : β) : c (.inr y) ∈ right := by
      simp only [right, used, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not]
      rintro ⟨x, h⟩
      exact hc (.inl x) (.inr y) True.intro h
    exact ⟨fun x => rank right (c (.inr x)) (hright x),
      fun x y hxy he => hc (.inr x) (.inr y) hxy (rank_inj he)⟩

theorem lowerJoin {G : Graph α} {J : Graph β} {p q : Nat}
    (hG : G.AtLeast p) (hJ : J.AtLeast q) : (G.join J).AtLeast (p+q) := by
  intro r hr
  obtain ⟨s,t,hst,hs,ht⟩ := colorJoin_extract hr
  have hl := hG s hs; have hh := hJ t ht
  omega

theorem exactJoin {G : Graph α} {J : Graph β} {p q : Nat}
    (hG : G.Exact p) (hJ : J.Exact q) : (G.join J).Exact (p+q) :=
  ⟨colorJoin_upper hG.1 hJ.1, lowerJoin hG.2 hJ.2⟩

theorem colorGlue (G : Graph α) (P : α → Prop) {p q : Nat}
    (hP : (G.ind P).Colorable p) (hN : (G.ind (fun x => ¬ P x)).Colorable q) :
    G.Colorable (p+q) := by
  classical
  obtain ⟨c,hc⟩ := hP
  obtain ⟨d,hd⟩ := hN
  let e : α → Fin (p+q) := fun x =>
    if hx : P x then Fin.castAdd q (c ⟨x,hx⟩) else Fin.natAdd p (d ⟨x,hx⟩)
  refine ⟨e, ?_⟩
  intro x y hxy he
  have hv := congrArg Fin.val he
  by_cases hx : P x <;> by_cases hy : P y <;> simp only [e, hx, hy, dite_true, dite_false] at hv
  · exact hc ⟨x,hx⟩ ⟨y,hy⟩ hxy (Fin.ext hv)
  · change (c ⟨x,hx⟩).val = p + (d ⟨y,hy⟩).val at hv
    have := (c ⟨x,hx⟩).isLt
    omega
  · change p + (d ⟨x,hx⟩).val = (c ⟨y,hy⟩).val at hv
    have := (c ⟨y,hy⟩).isLt
    omega
  · change p + (d ⟨x,hx⟩).val = p + (d ⟨y,hy⟩).val at hv
    exact hd ⟨x,hx⟩ ⟨y,hy⟩ hxy (Fin.ext (by omega))

theorem splitOfExact {G : Graph α} {p q : Nat} (hG : G.Exact (p+q)) :
    G.Split p q := by
  obtain ⟨⟨c,hc⟩,hl⟩ := hG
  let P : α → Prop := fun x => (c x).val < p
  have hp : (G.ind P).Colorable p := by
    refine ⟨fun x => ⟨(c x.1).val,x.2⟩, ?_⟩
    intro x y hxy he
    exact hc _ _ hxy (Fin.ext (congrArg (@Fin.val p) he))
  have hq : (G.ind (fun x => ¬ P x)).Colorable q := by
    refine ⟨fun x => ⟨(c x.1).val - p, ?_⟩, ?_⟩
    · have hx : ¬ (c x.1).val < p := x.2
      have hxpq := (c x.1).isLt
      omega
    · intro x y hxy he
      have hx : ¬ (c x.1).val < p := x.2
      have hy : ¬ (c y.1).val < p := y.2
      have h := congrArg (@Fin.val q) he
      change (c x.1).val - p = (c y.1).val - p at h
      exact hc _ _ hxy (Fin.ext (by omega))
  exact ⟨P, fun r hr => by
    have h := hl (r+q) (colorGlue G P hr hq)
    omega, fun r hr => by
    have h := hl (p+r) (colorGlue G P hp hr)
    omega⟩

theorem lowerIndJoin {G : Graph α} {J : Graph β} (P : α ⊕ β → Prop)
    {p q : Nat} (hG : (G.ind (fun x => P (.inl x))).AtLeast p)
    (hJ : (J.ind (fun y => P (.inr y))).AtLeast q) :
    ((G.join J).ind P).AtLeast (p+q) := by
  intro r h
  let f : {x : α // P (.inl x)} ⊕ {y : β // P (.inr y)} → {z // P z}
    | .inl x => ⟨.inl x.1, x.2⟩
    | .inr y => ⟨.inr y.1, y.2⟩
  have hh : ((G.ind (fun x => P (.inl x))).join (J.ind (fun y => P (.inr y)))).Colorable r :=
    colorPull f (by intro x y hxy; cases x <;> cases y <;> exact hxy) h
  exact lowerJoin hG hJ r hh

theorem splitJoin {G : Graph α} {J : Graph β} {a b c d : Nat}
    (hG : G.Split a b) (hJ : J.Split c d) : (G.join J).Split (a+c) (b+d) := by
  obtain ⟨P,hP,hP'⟩ := hG
  obtain ⟨Q,hQ,hQ'⟩ := hJ
  let R : α ⊕ β → Prop
    | .inl x => P x
    | .inr y => Q y
  exact ⟨R, lowerIndJoin R hP hQ, lowerIndJoin (fun z => ¬ R z) hP' hQ'⟩

theorem splitTransport {G : Graph α} {J : Graph β} {a b s t d : Nat}
    (hJ : J.Exact d) (hs : s ≤ a) (ht : t ≤ b) (hd : (a-s) + (b-t) = d)
    (hG : G.Split s t) : (G.join J).Split a b := by
  have hc : J.Exact ((a-s)+(b-t)) := hd ▸ hJ
  have hz := splitJoin hG (splitOfExact hc)
  have ha : s + (a-s) = a := by omega
  have hb : t + (b-t) = b := by omega
  simpa only [ha,hb] using hz

theorem noSplitTransport {G : Graph α} {J : Graph β} {k a b h d s t : Nat}
    (hJ : J.Exact d) (hs : s ≤ a) (ht : t ≤ b) (hab : a+b = k+1)
    (sh : s+t = h+1) (hk : h+d = k) (no : ¬ (G.join J).Split a b) :
    ¬ G.Split s t := by
  intro H
  exact no (splitTransport hJ hs ht (by omega) H)

theorem joinCriticalLeft {G : Graph α} {J : Graph β} {h d : Nat}
    (hG : G.Exact h) (hJ : J.Exact d) (hh : 1 ≤ h)
    (hcrit : (G.join J).Critical (h+d)) : G.Critical h := by
  refine ⟨hG, fun v => ?_⟩
  let f : {x : α // x ≠ v} ⊕ β → {z : α ⊕ β // z ≠ .inl v}
    | .inl x => ⟨.inl x.1, fun hc => x.2 (Sum.inl.inj hc)⟩
    | .inr y => ⟨.inr y, by intro hc; cases hc⟩
  have hex : ((G.ind (fun x => x ≠ v)).join J).Colorable (h+d-1) :=
    colorPull f (by intro x y hxy; cases x <;> cases y <;> exact hxy) (hcrit.2 (.inl v))
  obtain ⟨p,q,hpq,hp,hq⟩ := colorJoin_extract hex
  have hd := hJ.2 q hq
  exact colorMono hp (by omega)

def Clique (G : Graph α) (s : Nat) : Prop :=
  ∃ L : List α, L.length = s ∧ L.Pairwise G.adj

theorem cliqueShrink {G : Graph α} {s t : Nat} (h : G.Clique s) (hle : t ≤ s) :
    G.Clique t := by
  obtain ⟨L, hL, hc⟩ := h
  refine ⟨L.take t, ?_, List.Pairwise.sublist (List.take_sublist t L) hc⟩
  rw [List.length_take, hL, Nat.min_eq_left hle]

theorem cliqueAtLeast (G : Graph α) (L : List α) (hL : L.Pairwise G.adj) :
    (G.ind (fun x => x ∈ L)).AtLeast L.length := by
  intro r hr
  obtain ⟨c,hc⟩ := hr
  have hl : L.attach.Pairwise (fun x y => G.adj x.1 y.1) := by
    rw [List.pairwise_iff_getElem] at hL ⊢
    intro i j hi hj hij
    simp only [List.length_attach] at hi hj
    rw [List.getElem_attach, List.getElem_attach]
    exact hL i j hi hj hij
  have hh : (L.attach.map c).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact hl.map c (fun x y hxy => hc x y hxy)
  have hm : L.attach.map c ⊆ List.finRange r := fun {_} _ => List.mem_finRange _
  have hn := hh.length_le_of_subset hm
  simpa only [List.length_map, List.length_attach, List.length_finRange] using hn

theorem cliqueLengthColorable (G : Graph α) {L : List α} {r : Nat}
    (hL : L.Pairwise G.adj) (hr : G.Colorable r) : L.length ≤ r :=
  cliqueAtLeast G L hL r (ind_color G (fun x => x ∈ L) hr)

theorem adj_of_mem_clique (G : Graph α) {L : List α} (hL : L.Pairwise G.adj)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hneq : x ≠ y) : G.adj x y := by
  induction L with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hL
    rcases List.mem_cons.mp hx with hx | hx
    · rcases List.mem_cons.mp hy with hy | hy
      · exact False.elim (hneq (hx.trans hy.symm))
      · rw [hx]
        exact ha y hy
    · rcases List.mem_cons.mp hy with hy | hy
      · rw [hy]
        exact G.symm (ha x hx)
      · exact ih hs hx hy

theorem critical_cliqueFree (G : Graph α) {h : Nat} (hz : 1 ≤ h)
    (hc : G.Critical h) {x y : α} (hxy : x ≠ y) (hnot : ¬ G.adj x y) :
    ¬ G.Clique h := by
  intro hex
  obtain ⟨L,hL,hp⟩ := hex
  have miss : ∃ v : α, v ∉ L := by
    by_cases hx : x ∈ L
    · exact ⟨y, fun hy => hnot (adj_of_mem_clique G hp hx hy hxy)⟩
    · exact ⟨x,hx⟩
  obtain ⟨v,hv⟩ := miss
  obtain ⟨c,hc'⟩ := hc.2 v
  have hr : (G.ind (fun z => z ∈ L)).Colorable (h-1) :=
    colorPull (fun z => (⟨z.1, fun e => hv (e ▸ z.2)⟩ : {w // w ≠ v}))
      (fun _ _ h => h) ⟨c,hc'⟩
  have := cliqueAtLeast G L hp (h-1) hr
  omega

theorem cliqueJoin_parts {G : Graph α} {J : Graph β} {L : List (α ⊕ β)}
    (hL : L.Pairwise (G.join J).adj) :
    ∃ A : List α, ∃ B : List β, A.length+B.length=L.length ∧
      A.Pairwise G.adj ∧ B.Pairwise J.adj ∧
      (∀ x ∈ A, Sum.inl x ∈ L) ∧ (∀ y ∈ B, Sum.inr y ∈ L) := by
  induction L with
  | nil => exact ⟨[],[],rfl,List.Pairwise.nil,List.Pairwise.nil, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨hva,hvs⟩ := List.pairwise_cons.mp hL
    obtain ⟨A,B,hAB,hA,hB,hMA,hMB⟩ := ih hvs
    cases v with
    | inl x =>
      refine ⟨x::A,B,by simp only [List.length_cons]; omega, ?_, hB, ?_, ?_⟩
      · exact List.pairwise_cons.mpr ⟨fun x' hx' => hva (.inl x') (hMA x' hx'),hA⟩
      · intro t ht
        rcases List.mem_cons.mp ht with e | ht
        · exact List.mem_cons.mpr (Or.inl (congrArg Sum.inl e))
        · exact List.mem_cons_of_mem _ (hMA t ht)
      · exact fun y hy => List.mem_cons_of_mem _ (hMB y hy)
    | inr y =>
      refine ⟨A,y::B,by simp only [List.length_cons]; omega,hA,?_,?_,?_⟩
      · exact List.pairwise_cons.mpr ⟨fun y' hy' => hva (.inr y') (hMB y' hy'),hB⟩
      · exact fun x hx => List.mem_cons_of_mem _ (hMA x hx)
      · intro t ht
        rcases List.mem_cons.mp ht with e | ht
        · exact List.mem_cons.mpr (Or.inl (congrArg Sum.inr e))
        · exact List.mem_cons_of_mem _ (hMB t ht)

theorem joinCliqueLeft {G : Graph α} {J : Graph β} {a d s : Nat}
    (h : (G.join J).Clique a) (hJ : J.Colorable d) (hle : s+d ≤ a) : G.Clique s := by
  obtain ⟨L,hL,hCL⟩ := h
  obtain ⟨A,B,hAB,hA,hB,_,_⟩ := cliqueJoin_parts hCL
  have hBD := cliqueLengthColorable J hB hJ
  exact cliqueShrink ⟨A,rfl,hA⟩ (by omega)

theorem joinCliqueFreeLeft {G : Graph α} {J : Graph β} {b : Nat}
    (h : ¬ (G.join J).Clique b) : ¬ G.Clique b := by
  rintro ⟨L,hL,hC⟩
  exact h ⟨L.map Sum.inl, by simp [hL], hC.map Sum.inl (fun _ _ h => h)⟩

theorem colorOfNotAtLeast {G : Graph α} {r : Nat} (h : ¬ G.AtLeast (r+1)) :
    G.Colorable r := by
  classical
  by_cases he : ∃ q, q ≤ r ∧ G.Colorable q
  · obtain ⟨q,hq,hc⟩ := he
    exact colorMono hc hq
  · exact False.elim (h (fun q hc => by
      by_cases hl : q ≤ r
      · exact False.elim (he ⟨q,hl,hc⟩)
      · omega))

theorem cliqueDeleteColorable {G : Graph α} {L : List α} {s r : Nat}
    (hL : L.length = s) (hc : L.Pairwise G.adj) (h : ¬ G.Split s (r+1)) :
    (G.ind (fun x => x ∉ L)).Colorable r := by
  apply colorOfNotAtLeast
  intro hr
  apply h
  exact ⟨fun x => x ∈ L, hL ▸ cliqueAtLeast G L hc, hr⟩

theorem splitSymm {G : Graph α} {a b : Nat} (h : G.Split a b) : G.Split b a := by
  classical
  obtain ⟨P,hP,hnP⟩ := h
  refine ⟨fun x => ¬ P x, hnP, ?_⟩
  intro q hq
  apply hP q
  exact colorPull (fun x => ⟨x.1, fun h => h x.2⟩) (fun _ _ h => h) hq

/-- A missing old color contact would save a color. This is the standard clique recoloring lemma. -/
theorem allColorsMeetCommon {G : Graph α} {L : List α} {r : Nat}
    (hG : G.AtLeast (L.length + r)) (c : {x : α // x ∉ L} → Fin r)
    (hc : ∀ x y, (G.ind (fun x => x ∉ L)).adj x y → c x ≠ c y) (i : Fin r) :
    ∃ v : {x : α // x ∉ L}, c v = i ∧ ∀ z ∈ L, G.adj v.1 z := by
  classical
  let claim := ∃ v : {x : α // x ∉ L}, c v = i ∧ ∀ z ∈ L, G.adj v.1 z
  by_cases hit : claim
  · exact hit
  have miss (x : {x : α // x ∉ L}) (hx : c x = i) : ∃ z, z ∈ L ∧ ¬ G.adj x.1 z := by
    have hn : ¬ ∀ z ∈ L, G.adj x.1 z := fun hh => hit ⟨x,hx,hh⟩
    obtain ⟨z,hz⟩ := Classical.not_forall.mp hn
    exact ⟨z,Classical.not_imp.mp hz⟩
  let M := (List.finRange r).erase i
  let P : α → Prop := fun x => ∃ hx : x ∉ L, c ⟨x,hx⟩ ≠ i
  let chooseOut (x : {x // P x}) : {x : α // x ∉ L} := ⟨x.1,Classical.choose x.2⟩
  have chooseOutNe (x : {x // P x}) : c (chooseOut x) ≠ i := Classical.choose_spec x.2
  have goodMem (x : {x // P x}) : c (chooseOut x) ∈ M :=
    (List.mem_erase_of_ne (chooseOutNe x)).mpr (List.mem_finRange _)
  have goodColor : (G.ind P).Colorable M.length :=
    ⟨fun x => rank M (c (chooseOut x)) (goodMem x), fun x y hxy eq =>
      hc (chooseOut x) (chooseOut y) hxy (rank_inj eq)⟩
  have outsideEq (x : {x // ¬ P x}) (hx : x.1 ∉ L) : c ⟨x.1,hx⟩ = i :=
    Classical.not_not.mp (fun he => x.2 ⟨hx,he⟩)
  let target (x : {x // ¬ P x}) : {z : α // z ∈ L} :=
    if hx : x.1 ∈ L then ⟨x.1,hx⟩ else
      ⟨Classical.choose (miss ⟨x.1,hx⟩ (outsideEq x hx)),
        (Classical.choose_spec (miss ⟨x.1,hx⟩ (outsideEq x hx))).1⟩
  have targetIn (x : {x // ¬ P x}) (hx : x.1 ∈ L) : (target x).1 = x.1 := by
    simp only [target, hx, dite_true]
  have targetOut (x : {x // ¬ P x}) (hx : x.1 ∉ L) : ¬ G.adj x.1 (target x).1 := by
    simp only [target, hx, dite_false]
    exact (Classical.choose_spec (miss ⟨x.1,hx⟩ (outsideEq x hx))).2
  have badColor : (G.ind (fun x => ¬ P x)).Colorable L.length := by
    refine ⟨fun x => rank L (target x).1 (target x).2, ?_⟩
    intro x y hxy he
    have ht := rank_inj he
    change G.adj x.1 y.1 at hxy
    by_cases hx : x.1 ∈ L <;> by_cases hy : y.1 ∈ L
    · rw [targetIn x hx, targetIn y hy] at ht
      exact G.loopless x.1 (ht ▸ hxy)
    · rw [targetIn x hx] at ht
      exact targetOut y hy (ht ▸ G.symm hxy)
    · rw [targetIn y hy] at ht
      exact targetOut x hx (ht.symm ▸ hxy)
    · exact hc ⟨x.1,hx⟩ ⟨y.1,hy⟩ hxy ((outsideEq x hx).trans (outsideEq y hy).symm)
  have hm : M.length = r-1 := by
    change ((List.finRange r).erase i).length = r-1
    rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]
  have hbad := hG (M.length + L.length) (colorGlue G P goodColor badColor)
  have hi := i.isLt
  omega

def CommonLower (G : Graph α) (s r : Nat) : Prop :=
  ∀ L : List α, L.length = s → L.Pairwise G.adj →
    ∃ W : List α, W.length = r ∧ W.Nodup ∧ ∀ x ∈ W, ∀ z ∈ L, G.adj x z

theorem noSplitCommon {G : Graph α} {s r : Nat} (hl : G.AtLeast (s+r))
    (h : ¬ G.Split s (r+1)) : G.CommonLower s r := by
  classical
  intro L hL hp
  obtain ⟨c,hc⟩ := cliqueDeleteColorable hL hp h
  have hx : G.AtLeast (L.length+r) := hL.symm ▸ hl
  let g (i : Fin r) := Classical.choose (allColorsMeetCommon hx c hc i)
  have hgm (i : Fin r) : c (g i) = i ∧ ∀ z ∈ L, G.adj (g i).1 z :=
    Classical.choose_spec (allColorsMeetCommon hx c hc i)
  let f (i : Fin r) := (g i).1
  refine ⟨(List.finRange r).map f, by simp, ?_, ?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange r)).map f
    intro i j hij he
    have hh : g i = g j := Subtype.ext he
    apply hij
    calc i = c (g i) := (hgm i).1.symm
         _ = c (g j) := congrArg c hh
         _ = j := (hgm j).1
  · intro x hx z hz
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact hi ▸ (hgm i).2 z hz

theorem cliqueExtend {G : Graph α} {s r : Nat} (hs : G.Clique s)
    (hr : 1 ≤ r) (h : G.CommonLower s r) : G.Clique (s+1) := by
  obtain ⟨L,hL,hp⟩ := hs
  obtain ⟨W,hW,_,hc⟩ := h L hL hp
  cases W with
  | nil =>
    simp at hW
    omega
  | cons w ws =>
    refine ⟨w::L, by simp [hL], List.pairwise_cons.mpr ⟨hc w (by simp),hp⟩⟩

theorem cliqueColor (G : Graph α) (L : List α) :
    (G.ind (fun x => x ∈ L)).Colorable L.length := by
  classical
  refine ⟨fun x => rank L x.1 x.2, ?_⟩
  intro x y hxy he
  have h : x.1 = y.1 := rank_inj he
  change G.adj x.1 y.1 at hxy
  exact G.loopless x.1 (h ▸ hxy)

theorem cliqueDeleteExact {G : Graph α} {L : List α} {s r : Nat}
    (hL : L.length = s) (hc : L.Pairwise G.adj) (hG : G.AtLeast (s+r))
    (h : ¬ G.Split s (r+1)) : (G.ind (fun x => x ∉ L)).Exact r := by
  refine ⟨cliqueDeleteColorable hL hc h, fun t ht => ?_⟩
  have hct : (G.ind (fun x => x ∈ L)).Colorable s := hL ▸ cliqueColor G L
  have he := hG (s+t) (colorGlue G (fun x => x ∈ L) hct ht)
  omega

theorem cliqueTwoOfAtLeast {G : Graph α} {h : Nat} (hh : 2 ≤ h)
    (hc : G.AtLeast h) : G.Clique 2 := by
  classical
  by_cases he : ∃ x y, G.adj x y
  · obtain ⟨x,y,hxy⟩ := he
    exact ⟨[x,y], rfl, by simp [hxy]⟩
  · have h1 : G.Colorable 1 := ⟨fun _ => 0,
      fun x y hxy => False.elim (he ⟨x,y,hxy⟩)⟩
    have := hc 1 h1
    omega

theorem noncompleteCriticalAtLeastThree {G : Graph α} {h : Nat}
    (hc : G.Critical h) {x y : α} (hxy : x ≠ y) (hne : ¬ G.adj x y) : 3 ≤ h := by
  obtain ⟨c,_⟩ := hc.1.1
  have hp : 1 ≤ h := by have := (c x).isLt; omega
  have hcf := critical_cliqueFree G hp hc hxy hne
  by_cases h1 : h = 1
  · exfalso
    subst h
    exact hcf ⟨[x],rfl,by simp⟩
  · by_cases h2 : h = 2
    · exfalso
      subst h
      exact hcf (cliqueTwoOfAtLeast (by omega) hc.1.2)
    · omega

/-- Interface for Longbrake--Tariq, Theorem 1.10; a hypothesis, not a new axiom. -/
def NarrowComplete (G : Graph α) (h : Nat) : Prop :=
  ∀ l, 2 ≤ l → l < h → h ≤ 2*l+1 → G.Critical h → G.Clique l →
    (∀ L : List α, L.length = l → L.Pairwise G.adj →
      (G.ind (fun x => x ∉ L)).Exact (h-l)) → G.Clique h

theorem noNarrowCounterexample {G : Graph α} {h l : Nat} (hn : G.NarrowComplete h)
    (hcri : G.Critical h) (hf : ¬ G.Clique h) (hl : 2 ≤ l) (hlh : l < h)
    (hu : h ≤ 2*l+1) (hc : G.Clique l) (hN : ¬ G.Split l (h-l+1)) : False := by
  apply hf
  apply hn l hl hlh hu hcri hc
  intro L hL hPair
  have ha : l+(h-l) = h := by omega
  exact cliqueDeleteExact hL hPair (ha.symm ▸ hcri.1.2) hN

/-- The exact wide-family conditions in this elementary finite-graph representation. -/
structure WideObstruction (G : Graph α) (h a b : Nat) : Prop where
  critical : G.Critical h
  cliqueFreeH : ¬ G.Clique h
  threeLe : 3 ≤ a
  ordered : a ≤ b
  sum : a+b = h+1
  wide : 2*a+2 ≤ h
  cliqueFreeB : ¬ G.Clique b
  cliqueA : G.Clique a
  common : G.CommonLower a (b-1)
  noSplit : ¬ G.Split a b

theorem joinFactorWideObstruction {G : Graph α} {J : Graph β} {h d a b : Nat}
    (hG : G.Exact h) (hJ : J.Exact d) (ha : 3 ≤ a) (hb : a ≤ b)
    (hsum : a+b = h+d+1)
    (hcrit : (G.join J).Critical (h+d)) (hglob : (G.join J).Clique a)
    (hN : ¬ (G.join J).Split a b)
    {x y : α} (hne : x ≠ y) (hnon : ¬ G.adj x y) (narrow : G.NarrowComplete h) :
    G.WideObstruction h a (h-a+1) := by
  have hp : 1 ≤ h := by obtain ⟨c,_⟩ := hG.1; have := (c x).isLt; omega
  have lc : G.Critical h := joinCriticalLeft hG hJ hp hcrit
  have hf : ¬ G.Clique h := critical_cliqueFree G hp lc hne hnon
  have h3 : 3 ≤ h := noncompleteCriticalAtLeastThree lc hne hnon
  let lo := max 2 (a-d)
  have hlo2 : 2 ≤ lo := Nat.le_max_left _ _
  have hlod : a-d ≤ lo := Nat.le_max_right _ _
  have hila : lo ≤ a := Nat.max_le.mpr ⟨by omega, Nat.sub_le _ _⟩
  have hlih : lo < h := by
    have hz : a-d < h := by omega
    exact Nat.max_lt.mpr ⟨by omega,hz⟩
  have start : G.Clique lo := by
    by_cases hd : 2 ≤ a-d
    · have he : lo = a-d := Nat.max_eq_right hd
      rw [he]
      apply joinCliqueLeft hglob hJ.1
      omega
    · have he : lo = 2 := Nat.max_eq_left (by omega)
      rw [he]
      exact cliqueTwoOfAtLeast (by omega) hG.2
  have inheritN (p : Nat) (hpl : lo ≤ p) (hpa : p ≤ a) (hph : p < h) :
      ¬ G.Split p (h-p+1) := by
    apply noSplitTransport (k := h+d) (h := h) hJ hpa (by omega) hsum (by omega) rfl hN
  have reach (m : Nat) : lo ≤ m → m ≤ min (a+1) h → G.Clique m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hml hmu
      by_cases he : m = lo
      · exact he.symm ▸ start
      · let p := m-1
        have hplt : p < m := by omega
        have hpl : lo ≤ p := by omega
        have hma : m ≤ a+1 := Nat.le_trans hmu (Nat.min_le_left _ _)
        have hmh : m ≤ h := Nat.le_trans hmu (Nat.min_le_right _ _)
        have hh : p+(h-p) = h := by omega
        have hc := ih p hplt hpl (by omega)
        have hcc := noSplitCommon (hh.symm ▸ hG.2) (inheritN p hpl (by omega) (by omega))
        have hstep := cliqueExtend hc (show 1 ≤ h-p by omega) hcc
        have hh' : p+1 = m := by omega
        exact hh' ▸ hstep
  have hbig : a+1 < h := by
    by_cases hle : h ≤ a+1
    · have he : min (a+1) h = h := Nat.min_eq_right hle
      exact False.elim (hf (reach h (by omega) (by rw [he]; exact Nat.le_refl _)))
    · omega
  have hha : G.Clique (a+1) :=
    reach (a+1) (by omega) (by simp only [Nat.min_eq_left (show a+1 ≤ h by omega), Nat.le_refl])
  have hclA : G.Clique a := cliqueShrink hha (by omega)
  have noA : ¬ G.Split a (h-a+1) := inheritN a hila (Nat.le_refl _) (by omega)
  have hw : 2*a+2 ≤ h := by
    by_cases hh : h ≤ 2*a+1
    · exact False.elim (noNarrowCounterexample narrow lc hf (by omega) (by omega) hh hclA noA)
    · omega
  let t := h-a+1
  have ht2 : 2 ≤ t := by omega
  have hth : t < h := by omega
  have hnt : ¬ G.Split t (h-t+1) := by
    intro ht
    have he : h-t+1 = a := by omega
    have hs := splitSymm ht
    rw [he] at hs
    exact noA hs
  have hfB : ¬ G.Clique t := fun ht =>
    noNarrowCounterexample narrow lc hf ht2 hth (by omega) ht hnt
  have hr : t-1 = h-a := by omega
  refine ⟨lc,hf,ha,by omega,by omega,hw,hfB,hclA,?_,noA⟩
  rw [hr]
  have he : a+(h-a) = h := by omega
  exact noSplitCommon (he.symm ▸ hG.2) noA

theorem complementJoinExclusion {G : Graph α} {J : Graph β} {h d a b : Nat}
    (hG : G.Exact h) (hJ : J.Exact d) (ha : 3 ≤ a) (hb : a ≤ b)
    (hsum : a+b = h+d+1) (hn : h+d ≤ 2*a+2) (hd : 1 ≤ d)
    (hcrit : (G.join J).Critical (h+d)) (hglob : (G.join J).Clique a)
    {x y : α} (hne : x ≠ y) (hnon : ¬ G.adj x y) (narrow : G.NarrowComplete h) :
    (G.join J).Split a b := by
  classical
  by_cases hp : (G.join J).Split a b
  · exact hp
  · have hWide := joinFactorWideObstruction hG hJ ha hb hsum hcrit hglob hp hne hnon narrow
    have hh := hWide.wide
    omega

end Graph
#print axioms Graph.colorJoin_extract
#print axioms Graph.exactJoin
#print axioms Graph.splitOfExact
#print axioms Graph.splitTransport
#print axioms Graph.noSplitTransport
#print axioms Graph.joinCriticalLeft
#print axioms Graph.joinCliqueLeft
#print axioms Graph.critical_cliqueFree
#print axioms Graph.allColorsMeetCommon
#print axioms Graph.noSplitCommon
#print axioms Graph.noNarrowCounterexample
#print axioms Graph.joinFactorWideObstruction
#print axioms Graph.complementJoinExclusion

end TihanyJoin
