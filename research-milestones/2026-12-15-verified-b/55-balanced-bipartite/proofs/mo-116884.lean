import OMAStatements.S_mo_116884

-- Credit: @science-prince
-- Count unbalanced cuts by anchoring one vertex on each side. When every vertex
-- sees a common neighbor with its anchor, every proper coloring is constant on
-- each side. Each exceptional vertex costs at most (3/4)^(opposite side size).
-- No connectivity enumeration is needed. The argument already works at n = 21.

open Finset OMA.S_mo_116884
open scoped Classical
noncomputable section

private theorem growth (k : Nat) (hk : 20 ≤ k) : 13 * (k+2) * 3^k ≤ 4^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 20 ≤ k
    · rw [Nat.pow_succ, Nat.pow_succ]
      apply Nat.le_trans _ (Nat.mul_le_mul_right 4 (ih h))
      rw [← Nat.mul_assoc, Nat.mul_right_comm _ (3^k) 3, Nat.mul_right_comm _ (3^k) 4]
      exact Nat.mul_le_mul_right _ (by omega)
    · have : k = 19 := by omega
      subst k
      decide

private theorem price {a b c : Nat} (ha : a ≤ b+2) (hb : 20 ≤ b) (hc : 4*c ≤ 3*2^a) :
    13 * a * c^b ≤ 2^(a*b) := by
  apply Nat.le_of_mul_le_mul_left (c := 4^b) _ (Nat.pow_pos (by decide))
  calc
    _ = 13 * a * (4 * c)^b := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 13 * (b+2) * (3 * 2^a)^b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (Nat.pow_le_pow_left hc _)
    _ ≤ _ := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (growth b hb)

private theorem compareCounts {n p q b u t : Nat} (hn : 21 ≤ n)
    (rel : p*n = q*(n+1)) (hb : b*2 ≤ p*2^(n*n))
    (hu : q*(11*2^((n-1)*(n+1))) ≤ 13*u)
    (ht : b+u ≤ t) : 9*b ≤ 5*t := by
  let z := 2^((n-1)*(n+1))
  have h1 : b ≤ p*z := by
    have e : n*n = (n-1)*(n+1)+1 := by
      have r : n-1+1 = n := by omega
      calc
        n*n = (n-1+1)*n := congrArg (· * n) r.symm
        _ = (n-1)*(n+1)+1 := by rw [Nat.add_mul, Nat.mul_succ, Nat.one_mul]; omega
    rw [e, Nat.pow_succ, ← Nat.mul_assoc] at hb
    exact Nat.le_of_mul_le_mul_right hb (by decide)
  have h2 : 52*p ≤ 55*q := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ (by omega)
    rw [Nat.mul_assoc,rel]
    calc
      _ = q*(52*(n+1)) := by ac_rfl
      _ ≤ q*(55*n) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have h3 := Nat.mul_le_mul_right z h2
  rw [Nat.mul_assoc, Nat.mul_assoc 55] at h3
  rw [Nat.mul_left_comm] at hu
  change 11*(q*z) ≤ 13*u at hu
  omega

private theorem witness {V : Type} {A D : V → Prop} {R : V → V → Prop}
    (hd : ∀ i j, R i j → D i ≠ D j)
    (m : ∃ i, A i ∧ ∃ j, A j ∧ D i ≠ D j)
    (u : V) : ∃ i, A i ∧ ∀ j, ¬ (R u j ∧ R i j) := by
  grind

private theorem agree {V : Type} {A D : V → Prop} (hp : ∃ i, D i)
    (hs : ¬ ∀ i, ¬ A i → D i)
    (ha : ¬ ∃ i, A i ∧ ∃ j, A j ∧ D i ≠ D j)
    (hb : ¬ ∃ i, ¬ A i ∧ ∃ j, ¬ A j ∧ D i ≠ D j) :
    ∀ i, D i ↔ A i := by
  grind

private theorem sameEdges {V : Type} {A : V → Prop} {G H : V → V → Prop}
    (sg : ∀ i j, G i j → G j i) (sh : ∀ i j, H i j → H j i)
    (g : ∀ i j, G i j → A i ≠ A j) (h : ∀ i j, H i j → A i ≠ A j)
    (e : ∀ i, A i → ∀ j, ¬ A j → (G i j ↔ H i j)) :
    G = H := by
  funext i j
  apply propext
  grind

private theorem recover {V : Type} {A : V → Prop} {R : V → V → Prop}
    (e : ∀ i j, R i j → A i ∧ ¬ A j) (i j : V) (h : ¬ A j) :
    (A i ∧ i ≠ j ∧ (R i j ∨ R j i)) ↔ R i j := by
  grind

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev cut (A : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ i j, G.Adj i j → (i ∈ A) ≠ (j ∈ A)

private theorem flipCut {A : Finset V} {G : SimpleGraph V} (h : cut A G) : cut Aᶜ G := by
  intro i j hij
  simp only [mem_compl]
  have := h i j hij
  grind

private abbrev graphs (A : Finset V) := univ.filter (cut A)

private abbrev col (A : Finset V) (G : SimpleGraph V) (j : V) :=
  A.filter (fun i => G.Adj i j)

private abbrev family (A : Finset V) (C : Finset (Finset V)) :=
  (graphs A).filter (fun G => ∀ j : ↥(Aᶜ), col A G j ∈ C)

-- Independently choose an allowed neighborhood for each opposite vertex.
private theorem count (A : Finset V) (C : Finset (Finset V)) (hc : C ⊆ A.powerset) :
    #(family A C) = #C ^ #(Aᶜ) := by
  let f : ↥(family A C) → (↥(Aᶜ) → ↥C) :=
    fun G j => ⟨col A G j, (mem_filter.mp G.property).2 j⟩
  have h : Function.Bijective f := by
    constructor
    · intro G H e
      apply Subtype.ext
      apply SimpleGraph.ext
      refine sameEdges (A := fun i => i ∈ A) (fun _ _ h => SimpleGraph.Adj.symm h) (fun _ _ h => SimpleGraph.Adj.symm h)
        (mem_filter.mp (mem_filter.mp G.property).1).2
        (mem_filter.mp (mem_filter.mp H.property).1).2 ?_
      intro i hi j hj
      have eq : col A G j = col A H j :=
        congrArg Subtype.val (congrFun e ⟨j,mem_compl.mpr hj⟩)
      simpa [col,hi] using (show i ∈ col A G j ↔ i ∈ col A H j by rw [eq])
    · intro p
      let r (i j : V) := ∃ hj : j ∈ Aᶜ, i ∈ (p ⟨j,hj⟩).val
      have hr : ∀ i j, r i j → i ∈ A ∧ j ∉ A := by
        rintro i j ⟨hj,hi⟩
        exact ⟨mem_powerset.mp (hc (p ⟨j,hj⟩).property) hi,mem_compl.mp hj⟩
      let G := SimpleGraph.fromRel r
      have cg : cut A G := by
        rintro i j ⟨_,h⟩
        have := hr i j
        have := hr j i
        grind
      have e (j : ↥(Aᶜ)) : col A G j = (p j).val := by
        ext i
        simp only [col,G,mem_filter,SimpleGraph.fromRel_adj]
        refine (recover (A := fun x => x ∈ A) hr i j (mem_compl.mp j.property)).trans ?_
        exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨j.property,h⟩⟩
      refine ⟨⟨G,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cg⟩,?_⟩⟩,
        funext fun j => Subtype.ext (e j)⟩
      intro j
      rw [e]
      exact (p j).property
  simpa only [Fintype.card_fun,Fintype.card_coe] using
    Fintype.card_congr (Equiv.ofBijective f h)

private theorem total (A : Finset V) : #(graphs A) = 2^(#A * #(Aᶜ)) := by
  have e : family A A.powerset = graphs A := by
    apply filter_true_of_mem
    intro G _ j
    exact mem_powerset.mpr (filter_subset _ _)
  rw [← e, count A A.powerset Subset.rfl,card_powerset,Nat.pow_mul]

private abbrev avoid (A : Finset V) (u x : V) :=
  A.powerset.filter (fun s => ¬ (u ∈ s ∧ x ∈ s))

private theorem avoidBound {A : Finset V} {u x : V} (hu : u ∈ A) (hx : x ∈ A) :
    4 * #(avoid A u x) ≤ 3 * 2^(#A) := by
  let T : Finset V := {u,x}
  have sub : T ⊆ A := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hx)
  have m : #((A \ T).powerset) ≤ #(A.powerset.filter (fun s => u ∈ s ∧ x ∈ s)) := by
    apply card_le_card_of_injOn (· ∪ T)
    · intro s hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        ((mem_powerset.mp hs).trans sdiff_subset) sub), by simp [T]⟩
    · apply (disjoint_injOn_union_left T).mono
      intro s hs
      exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_powerset.mp hs h')).2 h
  have d : #A ≤ #(A \ T)+2 :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_le_two _)
  have e := Nat.pow_le_pow_right Nat.zero_lt_two d
  have c := card_filter_add_card_filter_not (s := A.powerset) (fun s => u ∈ s ∧ x ∈ s)
  rw [Nat.pow_add] at e
  rw [card_powerset] at c m
  unfold avoid
  omega

private abbrev bad (A : Finset V) :=
  (graphs A).filter (fun G => ∃ D, cut D G ∧ ∃ i ∈ A, ∃ j ∈ A, (i ∈ D) ≠ (j ∈ D))

private theorem badBound (A : Finset V) (h : 0 < #A) (ha : #A ≤ #(Aᶜ)+2)
    (hb : 20 ≤ #(Aᶜ)) : 13 * #(bad A) ≤ 2^(#A * #(Aᶜ)) := by
  obtain ⟨u,hu⟩ := card_pos.mp h
  let f := fun i => family A (avoid A u i)
  have sub : bad A ⊆ A.biUnion f := by
    intro G hG
    obtain ⟨hg,D,hd,hm⟩ := mem_filter.mp hG
    obtain ⟨i,hi,h⟩ := witness (A := fun x => x ∈ A) (D := fun x => x ∈ D)
      (R := G.Adj) hd hm u
    refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hg,?_⟩⟩
    intro j
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      fun e => h j ⟨(mem_filter.mp e.1).2,(mem_filter.mp e.2).2⟩⟩
  apply Nat.le_of_mul_le_mul_left (c := #A) _ h
  rw [← Nat.mul_assoc, Nat.mul_comm _ 13]
  calc
    _ ≤ 13 * #A * (∑ i ∈ A, #(f i)) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ A, 13 * #A * #(f i) := mul_sum _ _ _
    _ ≤ _ := by
      apply sum_le_card_nsmul
      intro i hi
      change 13 * #A * #(family A (avoid A u i)) ≤ _
      rw [count A (avoid A u i) (filter_subset _ _)]
      exact price ha hb (avoidBound hu hi)

private abbrev special (A : Finset V) := graphs A \ (bad A ∪ bad Aᶜ)

-- Keep membership elimination generic, so specializing to Fin cannot change
-- how the decidable predicate inside the filter was synthesized.
private theorem memGraphs {A : Finset V} {G : SimpleGraph V} :
    G ∈ graphs A ↔ cut A G :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem specialCut {A : Finset V} {G : SimpleGraph V} (h : G ∈ special A) :
    cut A G := memGraphs.mp (mem_sdiff.mp h).1

private theorem uniqueSide {A D : Finset V} {G : SimpleGraph V}
    (h : G ∈ special A) (d : cut D G) (hp : 0 < #D) (hs : #D < #(Aᶜ)) : D = A := by
  obtain ⟨hg,hb⟩ := mem_sdiff.mp h
  have nc {C : Finset V} (hc : G ∈ graphs C) (ht : G ∉ bad C) :
      ¬ ∃ i ∈ C, ∃ j ∈ C, (i ∈ D) ≠ (j ∈ D) :=
    fun e => ht (mem_filter.mpr ⟨hc,D,d,e⟩)
  have h₁ := nc hg (fun e => hb (mem_union.mpr (.inl e)))
  have hc : G ∈ graphs Aᶜ :=
    mem_filter.mpr ⟨mem_univ _,flipCut (mem_filter.mp hg).2⟩
  have h₂ := nc hc (fun e => hb (mem_union.mpr (.inr e)))
  simp only [mem_compl] at h₂
  apply Finset.ext
  exact agree (A := fun i => i ∈ A) (D := fun i => i ∈ D) (card_pos.mp hp)
    (fun e => Nat.not_le_of_lt hs (card_le_card (fun i hi => e i (mem_compl.mp hi)))) h₁ h₂

private theorem many {n : ℕ} {A : Finset (Fin (2*n))} (hn : 21 ≤ n) (ha : #A = n-1) :
    11 * 2^((n-1)*(n+1)) ≤ 13 * #(special A) := by
  have hc : #(Aᶜ) = n+1 := by rw [card_compl,Fintype.card_fin,ha]; omega
  have a := badBound A (by omega) (by omega) (by omega)
  have b := badBound Aᶜ (by omega) (by rw [compl_compl]; omega) (by rw [compl_compl]; omega)
  have c := card_union_le (bad A) (bad Aᶜ)
  have e : #(graphs A) ≤ #(special A) + #(bad A ∪ bad Aᶜ) := card_le_card_sdiff_add_card
  rw [compl_compl,Nat.mul_comm #(Aᶜ)] at b
  rw [total] at e
  rw [ha,hc] at a b e
  omega

private theorem result (n : ℕ) (hn : 21 ≤ n) :
    9 * #(univ.filter (fun G : SimpleGraph (Fin (2*n)) => HasBalancedBipartition G)) ≤
    5 * #(univ.filter (fun G : SimpleGraph (Fin (2*n)) => IsBipartite G)) := by
  let B := univ.filter (fun G : SimpleGraph (Fin (2*n)) => HasBalancedBipartition G)
  let T := univ.filter (fun G : SimpleGraph (Fin (2*n)) => IsBipartite G)
  let C := (univ : Finset (Fin (2*n))).powersetCard n
  let S := (univ : Finset (Fin (2*n))).powersetCard (n-1)
  have rel : #C * n = #S * (n+1) := by
    have h := Nat.choose_succ_right_eq (2*n) (n-1)
    rw [show n-1+1 = n by omega,show 2*n-(n-1) = n+1 by omega] at h
    simpa only [C,S,card_powersetCard,card_univ,Fintype.card_fin] using h
  have bal : #B * 2 ≤ #C * 2^(n*n) := by
    apply card_mul_le_card_mul (fun (G : SimpleGraph (Fin (2*n))) A => cut A G)
    · intro G hG
      obtain ⟨A,ha,h⟩ := (mem_filter.mp hG).2
      have hc : #(Aᶜ) = n := by rw [card_compl,Fintype.card_fin,ha]; omega
      have ne : A ≠ Aᶜ := by
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #A by omega)
        intro e
        exact mem_compl.mp (show i ∈ Aᶜ by rwa [← e]) hi
      refine one_lt_card.mpr ⟨A,?_,Aᶜ,?_,ne⟩
      · rw [mem_bipartiteAbove]
        exact ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,h⟩
      · rw [mem_bipartiteAbove]
        exact ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,flipCut h⟩
    · intro A hA
      have ha := (mem_powersetCard.mp hA).2
      have hc : #(Aᶜ) = n := by rw [card_compl,Fintype.card_fin,ha]; omega
      calc
        _ ≤ #(graphs A) := by
          apply card_le_card
          intro G hg
          rw [mem_bipartiteBelow] at hg
          exact memGraphs.mpr hg.2
        _ = _ := by rw [total,ha,hc]
  have unbal : #S * (11 * 2^((n-1)*(n+1))) ≤ 13 * #(T \ B) := by
    have uniq {A : Finset (Fin (2*n))} (hA : A ∈ S) {G : SimpleGraph (Fin (2*n))}
        (hG : G ∈ special A) {D} (hd : cut D G) (hp : 0 < #D) (hs : #D ≤ n) : D = A := by
      apply uniqueSide hG hd hp
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hA).2]
      omega
    have pair : (S : Set (Finset (Fin (2*n)))).PairwiseDisjoint special := by
      intro A hA D hD ne
      apply disjoint_left.mpr
      intro G hG h
      have hd := (mem_powersetCard.mp hD).2
      exact ne (uniq hA hG (D := D) (specialCut h)
        (by omega) (by omega)).symm
    have sub : S.biUnion special ⊆ T \ B := by
      intro G hg
      obtain ⟨A,hA,h⟩ := mem_biUnion.mp hg
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,A,specialCut h⟩,?_⟩
      intro hb
      obtain ⟨D,d,hd⟩ := (mem_filter.mp hb).2
      have e := uniq hA h (D := D) hd (by omega) d.le
      rw [e,(mem_powersetCard.mp hA).2] at d
      omega
    calc
      _ ≤ ∑ A ∈ S, 13 * #(special A) :=
        card_nsmul_le_sum _ _ _ fun _ hA => many hn (mem_powersetCard.mp hA).2
      _ = 13 * #(S.biUnion special) := by rw [card_biUnion pair,mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)
  have sub : B ⊆ T := by
    intro G hg
    obtain ⟨A,_,h⟩ := (mem_filter.mp hg).2
    exact mem_filter.mpr ⟨mem_univ _,A,h⟩
  exact compareCounts hn rel bal unbal (by rw [Nat.add_comm,card_sdiff_add_card_eq_card sub])

theorem OMA.solution : type_of% @OMA.S_mo_116884.main := by
  intro n hn
  exact result n (by omega)

end
