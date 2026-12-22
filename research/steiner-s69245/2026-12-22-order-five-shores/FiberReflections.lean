import Std

namespace FiberReflections

abbrev Q := Fin 15
abbrev V := Q × Fin 3
abbrev Mask := V → Bool

def rot (v : V) : V := (v.1, v.2 + 1)
def rho (s x : Q) : Q := ⟨(s.val + 15 - x.val) % 15, Nat.mod_lt _ (by decide)⟩
def rows (B : Mask) : Nat :=
  ((List.finRange 15).map (fun x => ((List.finRange 3).filter (fun j => B (x,j))).length)).sum

def containsPair (B : Mask) (a b : Q) : Prop :=
  ∀ v : V, v.1 = a ∨ v.1 = b → B v = true

def pairCover (P : Mask → Prop) : Prop :=
  ∀ a b : Q, a ≠ b →
    ∃ B, P B ∧ containsPair B a b ∧
      ∀ B', P B' → containsPair B' a b → B' = B

def tripleMask (a b c : Q) : Mask :=
  fun v => decide (v.1 = a ∨ v.1 = b ∨ v.1 = c)

def trip (P : Mask → Prop) (a b c : Q) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P (tripleMask a b c)

theorem rho_inv (s x : Q) : rho s (rho s x) = x := by
  decide +revert

theorem rho_inj (s : Q) {x y : Q} (h : rho s x = rho s y) : x = y := by
  have z := congrArg (rho s) h
  simpa only [rho_inv] using z

theorem rho_iff (s x y : Q) : rho s x = y ↔ x = rho s y := by
  constructor
  · intro h
    have z := congrArg (rho s) h
    simpa only [rho_inv] using z
  · intro h
    have z := congrArg (rho s) h
    simpa only [rho_inv] using z

theorem const_on_fiber {B : Mask} (h : (fun v => B (rot v)) = B)
    (i : Q) (j : Fin 3) : B (i,j) = B (i,0) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by decide +revert
  have h0 := congrFun h (i,0)
  have h1 := congrFun h (i,1)
  change B (i,1) = B (i,0) at h0
  change B (i,2) = B (i,1) at h1
  rcases hj with rfl | rfl | rfl
  · rfl
  · exact h0
  · exact h1.trans h0

theorem row_count {B : Mask} (h : ∀ i j, B (i,j) = B (i,0)) :
    rows B = 3 * ((List.finRange 15).filter (fun i => B (i,0))).length := by
  let f := fun i : Q => B (i,0)
  change ((List.finRange 15).map (fun x => ((List.finRange 3).filter (fun j => B (x,j))).length)).sum
    = 3 * ((List.finRange 15).filter f).length
  generalize List.finRange 15 = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : ((List.finRange 3).filter (fun j => B (a,j))).length =
        if f a then 3 else 0 := by
      rw [List.filter_congr (q := fun _ => f a) (fun j _ => h a j)]
      cases f a <;> decide
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ha, ih]
    cases f a <;> simp <;> omega

theorem shape_of_three_rows {B : Mask} {a b : Q} (hab : a ≠ b)
    (h : ∀ i j, B (i,j) = B (i,0)) (hsize : rows B = 9)
    (hc : containsPair B a b) :
    ∃ c : Q, a ≠ c ∧ b ≠ c ∧ B = tripleMask a b c := by
  classical
  let f := fun i : Q => B (i,0)
  let L := (List.finRange 15).filter f
  have hL : L.length = 3 := by
    have e := row_count h
    change rows B = 3 * L.length at e
    omega
  have hNd : L.Nodup := List.Sublist.nodup List.filter_sublist (List.nodup_finRange 15)
  have memL (x : Q) : x ∈ L ↔ f x = true :=
    ⟨fun e => (List.mem_filter.mp e).2,
     fun e => List.mem_filter.mpr ⟨List.mem_finRange x, e⟩⟩
  have ha : a ∈ L := (memL a).2 (hc (a,0) (Or.inl rfl))
  have hb : b ∈ L := (memL b).2 (hc (b,0) (Or.inr rfl))
  have hex : ∃ c : Q, c ∈ L ∧ a ≠ c ∧ b ≠ c := by
    apply Classical.byContradiction
    intro hn
    have hsub : L ⊆ [a,b] := by
      intro x hx
      by_cases ea : a = x
      · simp [ea]
      by_cases eb : b = x
      · simp [eb]
      exact (hn ⟨x,hx,ea,eb⟩).elim
    have hl := hNd.length_le_of_subset hsub
    simp [hL] at hl
  obtain ⟨c,hc',hac,hbc⟩ := hex
  have excl (x : Q) (hx : x ∈ L) : x = a ∨ x = b ∨ x = c := by
    apply Classical.byContradiction
    intro hn
    have na : x ≠ a := fun e => hn (Or.inl e)
    have nb : x ≠ b := fun e => hn (Or.inr (Or.inl e))
    have nc : x ≠ c := fun e => hn (Or.inr (Or.inr e))
    have hnd : ([x,a,b,c] : List Q).Nodup := by simp [na,nb,nc,hab,hac,hbc]
    have hs : ([x,a,b,c] : List Q) ⊆ L := by
      intro y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx
      · exact ha
      · exact hb
      · exact hc'
    have hl := hnd.length_le_of_subset hs
    simp [hL] at hl
  refine ⟨c,hac,hbc,?_⟩
  funext v
  rw [h v.1 v.2]
  change f v.1 = decide (v.1 = a ∨ v.1 = b ∨ v.1 = c)
  have hf : f v.1 = true ↔ v.1 = a ∨ v.1 = b ∨ v.1 = c := by
    constructor
    · exact fun e => excl _ ((memL _).2 e)
    · intro e
      apply (memL _).1
      rcases e with ea | eb | ec
      · simpa only [ea] using ha
      · simpa only [eb] using hb
      · simpa only [ec] using hc'
  cases g : f v.1
  · have ng : ¬ (v.1 = a ∨ v.1 = b ∨ v.1 = c) := by simp [← hf,g]
    simp [ng]
  · simp [hf.mp g]

theorem shape_pair (a b c : Q) : containsPair (tripleMask a b c) a b := by
  intro v hv
  change decide (v.1 = a ∨ v.1 = b ∨ v.1 = c) = true
  rcases hv with ha | hb
  · simp [ha]
  · simp [hb]

theorem quotient_exists {P : Mask → Prop} (hSize : ∀ B, P B → rows B = 9)
    (hCover : pairCover P) (hRot : ∀ B, P B → P (fun v => B (rot v)))
    (a b : Q) (hab : a ≠ b) : ∃ c, trip P a b c := by
  obtain ⟨B,hB,hpair,hun⟩ := hCover a b hab
  have hEq := hun _ (hRot B hB) (fun v hv => hpair (rot v) hv)
  obtain ⟨c,hac,hbc,hshape⟩ := shape_of_three_rows hab (const_on_fiber hEq)
    (hSize B hB) hpair
  exact ⟨c,hab,hac,hbc,hshape ▸ hB⟩

theorem quotient_unique {P : Mask → Prop} (hCover : pairCover P)
    {a b c d : Q} (hT : trip P a b c) (hU : trip P a b d) : c = d := by
  obtain ⟨hab,hac,hbc,hc⟩ := hT
  obtain ⟨_,_,_,hd⟩ := hU
  obtain ⟨B,_,_,hu⟩ := hCover a b hab
  have eq := (hu _ hc (shape_pair a b c)).trans (hu _ hd (shape_pair a b d)).symm
  have h := congrFun eq (c,0)
  change decide (c = a ∨ c = b ∨ c = c) =
      decide (c = a ∨ c = b ∨ c = d) at h
  simp [Ne.symm hac, Ne.symm hbc] at h
  exact h

theorem quotient_swap01 {P : Mask → Prop} {a b c : Q} (h : trip P a b c) :
    trip P b a c := by
  obtain ⟨hab,hac,hbc,hp⟩ := h
  have he : tripleMask a b c = tripleMask b a c := by
    funext v
    change decide (_ ∨ _ ∨ _) = decide (_ ∨ _ ∨ _)
    simp only [or_left_comm]
  exact ⟨hab.symm,hbc,hac,show P (tripleMask b a c) from he ▸ hp⟩

theorem quotient_swap12 {P : Mask → Prop} {a b c : Q} (h : trip P a b c) :
    trip P a c b := by
  obtain ⟨hab,hac,hbc,hp⟩ := h
  have he : tripleMask a b c = tripleMask a c b := by
    funext v
    change decide (_ ∨ _ ∨ _) = decide (_ ∨ _ ∨ _)
    simp only [or_comm (a := v.1 = b) (b := v.1 = c)]
  exact ⟨hac,hab,hbc.symm,show P (tripleMask a c b) from he ▸ hp⟩

theorem quotient_reflect {P : Mask → Prop} {s a b c : Q} {φ : V → V}
    (hφ : ∀ v, (φ v).1 = rho s v.1) (hP : ∀ B, P B → P (fun v => B (φ v)))
    (h : trip P a b c) : trip P (rho s a) (rho s b) (rho s c) := by
  obtain ⟨hab,hac,hbc,hp⟩ := h
  have he : (fun v => tripleMask a b c (φ v)) = tripleMask (rho s a) (rho s b) (rho s c) := by
    funext v
    change decide ((φ v).1 = a ∨ (φ v).1 = b ∨ (φ v).1 = c) =
      decide (v.1 = rho s a ∨ v.1 = rho s b ∨ v.1 = rho s c)
    simp only [hφ, rho_iff]
  exact ⟨fun e => hab (rho_inj s e), fun e => hac (rho_inj s e),
      fun e => hbc (rho_inj s e), he ▸ hP _ hp⟩

theorem midpoint_one (c : Q) (h : rho 1 c = c) : c = 8 := by
  revert c
  decide

theorem midpoint_eight (c : Q) (h : rho 8 c = c) : c = 4 := by
  revert c
  decide

/-- A 45-point block cover with nine-point blocks and a cyclic three-fiber
automorphism cannot lift all quotient reflections. Only two are needed. -/
theorem no_reflective_pair_cover (P : Mask → Prop)
    (hSize : ∀ B, P B → rows B = 9) (hCover : pairCover P)
    (hRot : ∀ B, P B → P (fun v => B (rot v)))
    (hR : ∀ s : Q, s = 1 ∨ s = 8 → ∃ φ : V → V,
      (∀ v, (φ v).1 = rho s v.1) ∧
      (∀ B, P B → P (fun v => B (φ v)))) : False := by
  obtain ⟨c,hc⟩ := quotient_exists hSize hCover hRot 0 1 (by decide)
  obtain ⟨φ,hφ,h₁⟩ := hR 1 (Or.inl rfl)
  have h' := quotient_reflect hφ h₁ hc
  change trip P 1 0 (rho 1 c) at h'
  have ec := midpoint_one c (quotient_unique hCover (quotient_swap01 h') hc)
  subst c
  have H := quotient_swap12 hc
  obtain ⟨ψ,hψ,h₈⟩ := hR 8 (Or.inr rfl)
  have h'' := quotient_reflect hψ h₈ H
  change trip P 8 0 (rho 8 1) at h''
  have e := midpoint_eight 1 (quotient_unique hCover (quotient_swap01 h'') H)
  exact (by decide : (1 : Q) ≠ 4) e

#print axioms rho_inv
#print axioms rho_inj
#print axioms rho_iff
#print axioms const_on_fiber
#print axioms row_count
#print axioms shape_of_three_rows
#print axioms shape_pair
#print axioms quotient_exists
#print axioms quotient_unique
#print axioms quotient_swap01
#print axioms quotient_swap12
#print axioms quotient_reflect
#print axioms midpoint_one
#print axioms midpoint_eight
#print axioms no_reflective_pair_cover

/-- The arithmetic of a reflected five-point shore; when sh=true the other two
shores are interchanged. -/
def shore (x : Q) : Nat := x.val / 5
def col (x : Q) : Nat := x.val % 5
def srho (sh : Bool) (s : Fin 5) (x : Q) : Q :=
  ⟨((if sh && shore x != 0 then 3 - shore x else shore x) * 5 +
      (s.val + 5 - col x) % 5) % 15, Nat.mod_lt _ (by decide)⟩

theorem srho_inv (sh : Bool) (s : Fin 5) (x : Q) : srho sh s (srho sh s x) = x := by
  decide +revert

theorem lift_general {P : Mask → Prop} {σ : Q → Q} {φ : V → V}
    (hi : ∀ x, σ (σ x) = x) (hf : ∀ v, (φ v).1 = σ v.1)
    (hP : ∀ B, P B → P (fun v => B (φ v))) {a b c : Q}
    (h : trip P a b c) : trip P (σ a) (σ b) (σ c) := by
  obtain ⟨hab,hac,hbc,h⟩ := h
  have inj {x y : Q} (e : σ x = σ y) : x = y := by
    simpa only [hi] using congrArg σ e
  have iff_eq (x y : Q) : σ x = y ↔ x = σ y := by
    constructor
    · intro hxy
      simpa only [hi] using congrArg σ hxy
    · intro hxy
      simpa only [hi] using congrArg σ hxy
  have he : (fun v => tripleMask a b c (φ v)) = tripleMask (σ a) (σ b) (σ c) := by
    funext v
    change decide ((φ v).1 = a ∨ (φ v).1 = b ∨ (φ v).1 = c) =
        decide (v.1 = σ a ∨ v.1 = σ b ∨ v.1 = σ c)
    simp only [hf, iff_eq]
  exact ⟨fun e => hab (inj e), fun e => hac (inj e), fun e => hbc (inj e), he ▸ hP _ h⟩

theorem swaps_force_fixed {P : Mask → Prop} (hCover : pairCover P)
    {σ : Q → Q} {a b c : Q} (hT : trip P a b c)
    (hR : trip P (σ a) (σ b) (σ c))
    (ha : σ a = b) (hb : σ b = a) : σ c = c := by
  rw [ha,hb] at hR
  exact quotient_unique hCover (quotient_swap01 hR) hT

theorem shore_mid_one (c : Q) (h : srho true 1 c = c) : c = 3 := by
  revert c
  decide

theorem shore_mid_three (c : Q) (h : srho true 3 c = c) : c = 4 := by
  revert c
  decide

/-- New stage, independent of the fully reflective cyclic quotient: two
reflections fixing one shore and swapping the other two are impossible. -/
theorem no_unique_shore_pair_cover (P : Mask → Prop)
    (hSize : ∀ B, P B → rows B = 9) (hCover : pairCover P)
    (hRot : ∀ B, P B → P (fun v => B (rot v)))
    (hR : ∀ s : Fin 5, s = 1 ∨ s = 3 → ∃ φ : V → V,
      (∀ v, (φ v).1 = srho true s v.1) ∧
      (∀ B, P B → P (fun v => B (φ v)))) : False := by
  obtain ⟨c,hc⟩ := quotient_exists hSize hCover hRot 0 1 (by decide)
  obtain ⟨φ,hφ,h₁⟩ := hR 1 (Or.inl rfl)
  have hr := lift_general (srho_inv true 1) hφ h₁ hc
  have e := shore_mid_one c (swaps_force_fixed hCover hc hr (by decide) (by decide))
  subst c
  have H := quotient_swap12 hc
  obtain ⟨ψ,hψ,h₃⟩ := hR 3 (Or.inr rfl)
  have ht := lift_general (srho_inv true 3) hψ h₃ H
  have e := shore_mid_three 1 (swaps_force_fixed hCover H ht (by decide) (by decide))
  exact (by decide : (1 : Q) ≠ 4) e

def sumCol (a b : Q) : Fin 5 := ⟨(col a + col b) % 5, Nat.mod_lt _ (by decide)⟩

theorem same_shore_swap (a b : Q) (e : shore a = shore b) :
    srho false (sumCol a b) a = b := by
  revert a b
  decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 1000000 in
theorem same_shore_two_mids (a b c : Q) (hab : a ≠ b)
    (e : shore a = shore b) (f : shore a = shore c)
    (p : srho false (sumCol a b) c = c) (q : srho false (sumCol a c) b = b) : False := by
  revert a b c
  decide

/-- For three preserved shores, every projected block meeting a shore twice
has its remaining point on another shore. This does not forbid the design. -/
theorem no_same_shore_triple {P : Mask → Prop} (hCover : pairCover P)
    (hR : ∀ s : Fin 5, ∃ φ : V → V,
      (∀ v, (φ v).1 = srho false s v.1) ∧
      (∀ B, P B → P (fun v => B (φ v))))
    {a b c : Q} (hT : trip P a b c) (e : shore a = shore b) (f : shore a = shore c) : False := by
  obtain ⟨φ,hφ,hp⟩ := hR (sumCol a b)
  obtain ⟨ψ,hψ,hq⟩ := hR (sumCol a c)
  have eab : sumCol a b = sumCol b a := by simp [sumCol, Nat.add_comm]
  have eac : sumCol a c = sumCol c a := by simp [sumCol, Nat.add_comm]
  have p := swaps_force_fixed hCover hT
    (lift_general (srho_inv false (sumCol a b)) hφ hp hT)
    (same_shore_swap a b e) (by rw [eab]; exact same_shore_swap b a e.symm)
  have S := quotient_swap12 hT
  have q := swaps_force_fixed hCover S
    (lift_general (srho_inv false (sumCol a c)) hψ hq S)
    (same_shore_swap a c f) (by rw [eac]; exact same_shore_swap c a f.symm)
  exact same_shore_two_mids a b c hT.1 e f p q

#print axioms srho_inv
#print axioms lift_general
#print axioms swaps_force_fixed
#print axioms shore_mid_one
#print axioms shore_mid_three
#print axioms no_unique_shore_pair_cover
#print axioms same_shore_swap
#print axioms same_shore_two_mids
#print axioms no_same_shore_triple

end FiberReflections
