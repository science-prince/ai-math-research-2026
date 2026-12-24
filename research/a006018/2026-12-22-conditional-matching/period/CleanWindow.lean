import Mathlib.Data.Nat.Init
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra



namespace TripodBand

/-- A row of the symmetric greedy matching array has period twice the radius
    once all smaller labels fill exactly that diagonal band.
    No eventual periodicity hypothesis is used. -/
theorem saturatedPeriod
    (f : ℕ → ℕ) (h N B : ℕ) (hh : 0 < h)
    (hInv : Function.Involutive f) (hBound : ∀ n, f n ≤ n + B)
    (hBand : ∀ n, N ≤ n → n + h ≤ f n ∨ f n + h ≤ n)
    (hGreedy : ∀ n, N ≤ n → ∀ v, n + h ≤ v → v < f n → f v < n) :
    ∃ A, ∀ n, A ≤ n → f (n + 2*h) = f n + 2*h := by
  have peel (d start : ℕ) (hd : h < d) (hBd : ∀ n, start ≤ n → f n ≤ n + d) :
      ∃ start', ∀ n, start' ≤ n → f n ≤ n + (d - 1) := by
    refine ⟨d + (start + B + N + 1), ?_⟩
    intro n hn
    by_contra hnot
    have heq : f n = n + d := by
      have hnn := hBd n (by omega)
      omega
    have step (m : ℕ) (hm : start + B + N + 1 ≤ m) (hfm : f m = m + d) :
        f (m-1) = m-1+d := by
      let v := m + d - 1
      have hv : f v < m :=
        hGreedy m (by omega) v (by dsimp [v]; omega) (by dsimp [v]; omega)
      have hb := hBound (f v)
      rw [hInv v] at hb
      have hlow : start ≤ f v := by dsimp [v] at hb hv ⊢; omega
      have hu := hBd (f v) hlow
      rw [hInv v] at hu
      have hei : f v = m-1 := by dsimp [v] at hu hv ⊢; omega
      have hp := congrArg f hei
      rw [hInv v] at hp
      dsimp [v] at hp
      omega
    have run : ∀ j ≤ d, f (n-j) = (n-j)+d := by
      intro j
      induction j with
      | zero => simpa using fun _ : 0 ≤ d => heq
      | succ j ih =>
        intro hj
        have hstep := step (n-j) (by omega) (ih (by omega))
        have he : n-j-1 = n-(j+1) := by omega
        rw [he] at hstep
        exact hstep
    have hpre : f (n-d) = n := by have hrd := run d le_rfl; omega
    have hc := congrArg f hpre
    rw [hInv] at hc
    omega
  have descend : ∀ d, (∃ A, ∀ n, A ≤ n → f n ≤ n + d) →
      ∃ A, ∀ n, A ≤ n → f n ≤ n+h := by
    intro d
    induction d with
    | zero =>
      rintro ⟨A, hA⟩
      exact ⟨A, fun n hn => by have := hA n hn; omega⟩
    | succ d ih =>
      rintro ⟨A, hA⟩
      by_cases hd : d.succ ≤ h
      · exact ⟨A, fun n hn => by have := hA n hn; omega⟩
      · exact ih (by simpa using peel d.succ A (by omega) hA)
  obtain ⟨A, hA⟩ := descend B ⟨0, fun n _ => hBound n⟩
  have caseLaw (n : ℕ) (hn : A+B+N ≤ n) : f n = n+h ∨ f n+h = n := by
    have hfn := hBound (f n)
    rw [hInv n] at hfn
    have hi := hA (f n) (by omega)
    rw [hInv n] at hi
    have hj := hA n (by omega)
    have hk := hBand n (by omega)
    omega
  have flip (n : ℕ) : f n = n+h ↔ f (n+h) = n := by
    constructor
    · intro hs
      rw [← hs, hInv n]
    · intro hs
      have he := congrArg f hs
      rw [hInv (n+h)] at he
      exact he.symm
  refine ⟨A+B+N, ?_⟩
  intro n hn
  have h0 := caseLaw n hn
  have h1 := caseLaw (n+h) (by omega)
  have h2 := caseLaw (n+2*h) (by omega)
  have b0 := flip n
  have b1 := flip (n+h)
  have eq : n+h+h = n+2*h := by omega
  rw [eq] at b1
  omega

def edge0 (x : ℕ) : ℕ := if x=0 then 2 else if x=2 then 0 else x

def avail (C : ℕ → ℕ → ℕ) (i j : ℕ) : Set ℕ :=
  {v | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)}

def Complete (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, C 0 i = edge0 i ∧ C i 0 = edge0 i) ∧
  ∀ i j, 0 < i → 0 < j → IsLeast (avail C i j) (C i j)

theorem edge0_inv : Function.Involutive edge0 := by
  intro x
  by_cases h0 : x=0
  · subst x; decide
  by_cases h2 : x=2
  · subst x; decide
  simp [edge0,h0,h2]

/-- Apply the mex rule both below and at the chosen value. -/
theorem moves {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j v : ℕ)
    (hi : 0 < i) (hj : 0 < j) :
    C i j = v ↔ ((∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v) ∧ (∀ c < v, C i j ≠ c)) := by
  have h := hc.2 i j hi hj
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := h.1
    rw [he] at ha hb
    exact ⟨ha,hb,fun c hlt => by omega⟩
  · rintro ⟨ha,hb,hh⟩
    have hv : v ∈ avail C i j := ⟨ha,hb⟩
    have hle := h.2 hv
    by_contra hneq
    exact hh (C i j) (by omega) rfl

theorem zeroEntry {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j : ℕ) :
    C i j = 0 ↔ j = edge0 i := by
  let P := fun s => ∀ i j, i + j = s → (C i j = 0 ↔ j = edge0 i)
  have all (s : ℕ) : P s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j hs
      by_cases hi : i = 0
      · subst i
        rw [(hc.1 j).1]
        change edge0 j = 0 ↔ j=2
        by_cases hz : j=0
        · subst j; decide
        by_cases ht : j=2
        · subst j; decide
        simp [edge0,hz,ht]
      by_cases hj : j = 0
      · subst j
        rw [(hc.1 i).2]
        exact eq_comm
      have h := hc.2 i j (by omega) (by omega)
      have hF : C i j = 0 ↔ 0 ∈ avail C i j := by
        constructor
        · intro he
          rw [← he]
          exact h.1
        · intro hz
          have hl := h.2 hz
          omega
      have hrow : (∀ a < i, C a j ≠ 0) ↔ i ≤ edge0 j := by
        constructor
        · intro hf
          by_contra! hlt
          have hh := ih (edge0 j + j) (by omega) (edge0 j) j rfl
          exact hf _ hlt (hh.mpr (edge0_inv j).symm)
        · intro hf a ha he
          have hh := ih (a+j) (by omega) a j rfl
          have hjj := congrArg edge0 (hh.mp he)
          rw [edge0_inv a] at hjj
          omega
      have hcol : (∀ b < j, C i b ≠ 0) ↔ j ≤ edge0 i := by
        constructor
        · intro hf
          by_contra! hlt
          have hh := ih (i+edge0 i) (by omega) i (edge0 i) rfl
          exact hf _ hlt (hh.mpr rfl)
        · intro hf b hb he
          have hh := ih (i+b) (by omega) i b rfl
          have heq := hh.mp he
          omega
      rw [hF]
      change ((∀ a < i, C a j ≠ 0) ∧ (∀ b < j, C i b ≠ 0)) ↔ _
      rw [hrow,hcol]
      unfold edge0
      split_ifs <;> omega
  exact all (i+j) i j rfl

theorem pairSwap {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j v : ℕ) :
    C i j = v ↔ C i v = j := by
  let P := fun s => ∀ i j v, i + j + v = s → (C i j = v ↔ C i v = j)
  have all (s : ℕ) : P s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j v hs
      by_cases hi : i=0
      · subst i
        rw [(hc.1 j).1, (hc.1 v).1]
        constructor
        · intro h
          have := congrArg edge0 h
          rwa [edge0_inv j,eq_comm] at this
        · intro h
          have := congrArg edge0 h
          rwa [edge0_inv v,eq_comm] at this
      by_cases hj : j=0
      · subst j
        rw [(hc.1 i).2,zeroEntry hc]
        exact eq_comm
      by_cases hv : v=0
      · subst v
        rw [(hc.1 i).2,zeroEntry hc]
        exact eq_comm
      rw [moves hc i j v (by omega) (by omega), moves hc i v j (by omega) (by omega)]
      constructor
      · rintro ⟨ha,hb,hc'⟩
        refine ⟨?_,?_,?_⟩
        · intro a hlt he
          exact ha a hlt ((ih (a+j+v) (by omega) a j v rfl).mpr he)
        · intro b hlt he
          exact hc' b hlt ((ih (i+j+b) (by omega) i j b rfl).mpr he)
        · intro c hlt he
          exact hb c hlt ((ih (i+c+v) (by omega) i c v rfl).mpr he)
      · rintro ⟨ha,hb,hc'⟩
        refine ⟨?_,?_,?_⟩
        · intro a hlt he
          exact ha a hlt ((ih (a+j+v) (by omega) a j v rfl).mp he)
        · intro b hlt he
          exact hc' b hlt ((ih (i+b+v) (by omega) i b v rfl).mp he)
        · intro c hlt he
          exact hb c hlt ((ih (i+j+c) (by omega) i j c rfl).mp he)
  exact all (i+j+v) i j v rfl

theorem rowInvolutive {C : ℕ → ℕ → ℕ} (hc : Complete C) (i : ℕ) :
    Function.Involutive (C i) := fun j => (pairSwap hc i j (C i j)).mp rfl

theorem columnInjective {C : ℕ → ℕ → ℕ} (hc : Complete C) (j : ℕ) :
    Function.Injective (fun i => C i j) := by
  by_cases hj : j = 0
  · subst j
    intro a b hab
    change C a 0 = C b 0 at hab
    rw [(hc.1 a).2, (hc.1 b).2] at hab
    exact edge0_inv.injective hab
  have noeq : ∀ a b, a < b → C a j ≠ C b j := by
    intro a b hlt
    exact (hc.2 b j (by omega) (by omega)).1.1 a hlt
  intro a b he
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (noeq a b h he)
  · exact h
  · exact False.elim (noeq b a h he.symm)

theorem rowBound {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j : ℕ) :
    C i j ≤ j+i+2 := by
  by_cases hi : i=0
  · subst i
    rw [(hc.1 j).1]
    unfold edge0
    split_ifs <;> omega
  by_cases hj : j=0
  · subst j
    rw [(hc.1 i).2]
    unfold edge0
    split_ifs <;> omega
  let A := (Finset.range i).image (fun a => C a j)
  let B := (Finset.range j).image (C i)
  have hcover : Finset.range (C i j) ⊆ A ∪ B := by
    intro v hv
    have hlt := Finset.mem_range.mp hv
    have hl := (hc.2 i j (by omega) (by omega)).2
    by_contra hnone
    have hm : v ∈ avail C i j := by
      refine ⟨?_, ?_⟩
      · intro a ha he
        exact hnone (Finset.mem_union_left B (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,he⟩))
      · intro b hb he
        exact hnone (Finset.mem_union_right A (Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr hb,he⟩))
    have := hl hm
    omega
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_union_le A B
  have h₃ : A.card ≤ i := by simpa [A] using (Finset.card_image_le (s := Finset.range i) (f := fun a => C a j))
  have h₄ : B.card ≤ j := by simpa [B] using (Finset.card_image_le (s := Finset.range j) (f := C i))
  rw [Finset.card_range] at h₁
  omega


/-- The earlier rows fill a centered band once they satisfy the one-sided
    eventual width bound. The two-sided bound follows from involutivity. -/
theorem bandOfEnvelope {C : ℕ → ℕ → ℕ} (hc : Complete C) (h : ℕ) (hh : 0 < h)
    (N : ℕ)
    (hEnv : ∀ a < 2*h-1, ∀ j, N ≤ C a j → C a j < j+h) :
    ∀ n, N+2*h+1 ≤ n →
      (Finset.range (2*h-1)).image (fun a => C a n) = Finset.Ico (n+1-h) (n+h) := by
  intro n hn
  have hsub : (Finset.range (2*h-1)).image (fun a => C a n) ⊆ Finset.Ico (n+1-h) (n+h) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp ha
    have hco := rowBound hc a (C a n)
    rw [rowInvolutive hc a n] at hco
    have hu := hEnv a hlt n (by omega)
    have hl := hEnv a hlt (C a n) (by rw [rowInvolutive hc a n]; omega)
    rw [rowInvolutive hc a n] at hl
    exact Finset.mem_Ico.mpr ⟨by omega,hu⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (columnInjective hc n), Finset.card_range, Nat.card_Ico]
  omega

/-- This proves the exact R1.H1 relation conditional on the precise bound
    stated as R1.H2.R1.H1 on the official registry. -/
theorem h1_of_sharedEnvelope {C : ℕ → ℕ → ℕ} (hc : Complete C) (k : ℕ) (hk : 2 ≤ k)
    (hEnvelope : ∃ N, ∀ a < 8*k-1, ∀ j, N ≤ C a j → C a j < j+4*k) :
    ∃ A, ∀ j, A ≤ j → C (8*k-1) (j+8*k) = C (8*k-1) j + 8*k := by
  obtain ⟨N,hEnv⟩ := hEnvelope
  let h := 4*k
  let d := 8*k-1
  have hh : 0 < h := by dsimp [h]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have heq : 2*h-1 = d := by dsimp [h,d]; omega
  have hband := bandOfEnvelope hc h hh N (by rw [heq]; exact hEnv)
  rw [heq] at hband
  have ex : ∃ A, ∀ j, A ≤ j → C d (j+2*h) = C d j+2*h :=
    saturatedPeriod (C d) h (N+2*h+1) (d+2) hh (rowInvolutive hc d)
        (fun j => by have hB := rowBound hc d j; omega) (by
          intro n hn
          have hC := (hc.2 d n hd (by omega)).1.1
          by_contra! hnot
          have hmem : C d n ∈ Finset.Ico (n+1-h) (n+h) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          rw [← hband n hn] at hmem
          obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hmem
          exact hC a (Finset.mem_range.mp ha) hea) (by
          intro n hn v hv hlt
          by_contra! hnot
          have hmem : v ∈ avail C d n := by
            refine ⟨?_, ?_⟩
            · intro a ha hea
              have hvv : v ∈ (Finset.range d).image (fun a => C a n) :=
                Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,hea⟩
              rw [hband n hn] at hvv
              have := (Finset.mem_Ico.mp hvv).2
              omega
            · intro b hb he
              have hb' := congrArg (C d) he
              rw [rowInvolutive hc d b] at hb'
              omega
          have := (hc.2 d n hd (by omega)).2 hmem
          omega)
  have htwo : 2*h = 8*k := by dsimp [h]; omega
  rwa [htwo] at ex

#print axioms saturatedPeriod
#print axioms rowInvolutive
#print axioms columnInjective
#print axioms rowBound
#print axioms bandOfEnvelope
#print axioms h1_of_sharedEnvelope

/-- For a fixed radius the earlier-row bound and eventual band saturation
    are equivalent, so the shared open hypothesis has no hidden freedom. -/
theorem envelope_iff_eventualBand {C : ℕ → ℕ → ℕ} (hc : Complete C) (h : ℕ) (hh : 0 < h) :
    (∃ N, ∀ a < 2*h-1, ∀ j, N ≤ C a j → C a j < j+h) ↔
    (∃ N, ∀ n, N ≤ n →
       (Finset.range (2*h-1)).image (fun a => C a n) = Finset.Ico (n+1-h) (n+h)) := by
  constructor
  · rintro ⟨N, hEnv⟩
    exact ⟨N+2*h+1, bandOfEnvelope hc h hh N hEnv⟩
  · rintro ⟨N, hBand⟩
    refine ⟨N+2*h+1, ?_⟩
    intro a ha j hj
    have hB := rowBound hc a j
    have hNj : N ≤ j := by omega
    have hv : C a j ∈ (Finset.range (2*h-1)).image (fun b => C b j) :=
      Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,rfl⟩
    rw [hBand j hNj] at hv
    exact (Finset.mem_Ico.mp hv).2

#print axioms envelope_iff_eventualBand







/-- Deleting a greedy matching color consumes at least one endpoint's lower
    rank at each surviving edge. This cardinal version needs no periodicity. -/
theorem removeRankCapacity {t : ℕ} (M N : Finset ℕ)
    (f g : Fin t → ℕ) (hf : Function.Injective f) (hg : Function.Injective g)
    (covered : ∀ i, f i ∈ M ∨ g i ∈ N) :
    (M \ ((Finset.univ : Finset (Fin t)).image f)).card +
    (N \ ((Finset.univ : Finset (Fin t)).image g)).card + t ≤ M.card + N.card := by
  let FM := (Finset.univ : Finset (Fin t)).filter (fun i => f i ∈ M)
  let GN := (Finset.univ : Finset (Fin t)).filter (fun i => g i ∈ N)
  have hcover : (Finset.univ : Finset (Fin t)) ⊆ FM ∪ GN := by
    intro i _
    rcases covered i with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have h0 := (Finset.card_le_card hcover).trans (Finset.card_union_le FM GN)
  simp only [Finset.card_univ, Fintype.card_fin] at h0
  have hsub (P : Finset ℕ) (u : Fin t → ℕ) :
      ((Finset.univ.filter (fun i => u i ∈ P)).image u) ⊆
        P ∩ ((Finset.univ : Finset (Fin t)).image u) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
        Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  have h1 := Finset.card_le_card (hsub M f)
  have h2 := Finset.card_le_card (hsub N g)
  rw [Finset.card_image_of_injective _ hf] at h1
  rw [Finset.card_image_of_injective _ hg] at h2
  change FM.card ≤ _ at h1
  change GN.card ≤ _ at h2
  have h3 := Finset.card_sdiff_add_card_inter M ((Finset.univ : Finset (Fin t)).image f)
  have h4 := Finset.card_sdiff_add_card_inter N ((Finset.univ : Finset (Fin t)).image g)
  omega

#print axioms removeRankCapacity



/-- For each still-available edge in a symmetric strip, the sum of its
    ranks among earlier available neighbors is at most strip degree minus
    the number of already occupied colors minus one. -/
theorem completionResidualRank {C : ℕ → ℕ → ℕ} (hc : Complete C)
    (H t x y : ℕ) (hx : H ≤ x) (hy : H ≤ y) (hx3 : 3 ≤ x) (hy3 : 3 ≤ y)
    (hnearx : x-H ≤ y) (hneary : y-H ≤ x)
    (hbx : ∀ i<t, x-H ≤ C i x) (hby : ∀ i<t, y-H ≤ C i y)
    (hfree : ∀ i<t, C i x ≠ y) :
    ((Finset.Ico (x-H) y) \ ((Finset.range t).image (fun a=>C a x))).card +
    ((Finset.Ico (y-H) x) \ ((Finset.range t).image (fun a=>C a y))).card + t ≤ 2*H := by
  let f : Fin t → ℕ := fun i => C i.val x
  let g : Fin t → ℕ := fun i => C i.val y
  have injx : Function.Injective f := by
    intro a b he
    apply Fin.ext
    exact columnInjective hc x he
  have injy : Function.Injective g := by
    intro a b he
    apply Fin.ext
    exact columnInjective hc y he
  have cov : ∀ i, f i ∈ Finset.Ico (x-H) y ∨ g i ∈ Finset.Ico (y-H) x := by
    intro i
    have cov0 : C i.val x < y ∨ C i.val y < x := by
      by_cases hi : i.val = 0
      · rw [hi,(hc.1 x).1, (hc.1 y).1]
        have he := hfree i.val i.isLt
        rw [hi,(hc.1 x).1] at he
        simp [edge0, show x≠0 by omega, show x≠2 by omega, show y≠0 by omega, show y≠2 by omega] at he ⊢
        omega
      · by_contra! hc0
        have hav : y ∈ avail C i.val x := by
          refine ⟨fun a ha => hfree a (by omega), ?_⟩
          intro b hb he
          have hh := congrArg (C i.val) he
          rw [rowInvolutive hc i.val b] at hh
          omega
        have hl := (hc.2 i.val x (by omega) (by omega)).2 hav
        have hne := hfree i.val i.isLt
        omega
    rcases cov0 with h|h
    · exact Or.inl (Finset.mem_Ico.mpr ⟨hbx _ i.isLt,h⟩)
    · exact Or.inr (Finset.mem_Ico.mpr ⟨hby _ i.isLt,h⟩)
  have hp := removeRankCapacity (Finset.Ico (x-H) y) (Finset.Ico (y-H) x) f g injx injy cov
  have images (z : ℕ) :
      (Finset.univ.image (fun i : Fin t => C i.val z)) = (Finset.range t).image (fun a => C a z) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.val,i.isLt,hi⟩
    · rintro ⟨a,ha,he⟩
      exact ⟨⟨a,ha⟩,he⟩
  dsimp [f,g] at hp
  rw [images x,images y,Nat.card_Ico,Nat.card_Ico] at hp
  omega

#print axioms completionResidualRank

def stripHoles (C : ℕ → ℕ → ℕ) (H t x : ℕ) : Finset ℕ :=
  Finset.Icc (x-H) (x+H) \ ((Finset.range t).image (fun a=>C a x))

/-- No new spill can start after a clean window. The earlier t rows are
    already confined to the strip, and the q next rows fill its q holes. -/
theorem residualCleanStep {C : ℕ → ℕ → ℕ} (hc : Complete C)
    (H t q A x : ℕ) (hnum : t+q = 2*H+1) (ht : 0 < t) (hx : A+H+t+q+3 ≤ x)
    (hfit : ∀ j, A ≤ j → ∀ a<t, j-H ≤ C a j ∧ C a j ≤ j+H)
    (hprev : ∀ j, A ≤ j → j < x → ∀ a, t ≤ a → a < t+q →
      j-H ≤ C a j ∧ C a j ≤ j+H) :
    ∀ a, t ≤ a → a < t+q → x-H ≤ C a x ∧ C a x ≤ x+H := by
  have lower (a : ℕ) (ha : t ≤ a) (haq : a < t+q) : x-H ≤ C a x := by
    by_contra! hh
    have hb := rowBound hc a (C a x)
    rw [rowInvolutive hc a x] at hb
    have hp := (hprev (C a x) (by omega) (by omega) a ha haq).2
    rw [rowInvolutive hc a x] at hp
    omega
  have hwhole : ((Finset.range t).image (fun a=>C a x)) ⊆ Finset.Icc (x-H) (x+H) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hfit x (by omega) a (Finset.mem_range.mp ha))
  have hd : (stripHoles C H t x).card = q := by
    dsimp [stripHoles]
    rw [Finset.card_sdiff_of_subset hwhole, Finset.card_image_of_injective _ (columnInjective hc x),
      Finset.card_range, Nat.card_Icc]
    omega
  let s : Fin q → ℕ := fun i => C (t+i.val) x
  let picks := Finset.univ.image s
  have inh : Function.Injective s := by
    intro i j he
    have hi := columnInjective hc x he
    exact Fin.ext (by omega)
  have fills : stripHoles C H t x ⊆ picks := by
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have near := Finset.mem_Icc.mp hy'.1
    have free : ∀ i<t, C i x ≠ y := fun i hi he =>
      hy'.2 (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩)
    by_contra hn
    have allfree : ∀ i<t+q, C i x ≠ y := by
      intro i hi he
      by_cases h : i < t
      · exact free i h he
      · let r : Fin q := ⟨i-t, by omega⟩
        apply hn
        apply Finset.mem_image.mpr
        refine ⟨r,Finset.mem_univ r, ?_⟩
        dsimp [r,s]
        have he' : t+(i-t)=i := by omega
        simpa [he'] using he
    let M := (Finset.Ico (x-H) y) \ ((Finset.range t).image (fun a=>C a x))
    let N := (Finset.Ico (y-H) x) \ ((Finset.range t).image (fun a=>C a y))
    have hr := completionResidualRank hc H t x y (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun a ha=> (hfit x (by omega) a ha).1)
      (fun a ha=> (hfit y (by omega) a ha).1) free
    change M.card+N.card+t ≤ 2*H at hr
    let w : Fin q → ℕ := fun i => C (t+i.val) y
    have inw : Function.Injective w := by
      intro i j he
      have hi := columnInjective hc y he
      exact Fin.ext (by omega)
    have cov (i : Fin q) : s i ∈ M ∨ w i ∈ N := by
      let a : ℕ := t+i.val
      have ha : t ≤ a := by dsimp [a]; omega
      have haq : a < t+q := by have hi := i.isLt; dsimp [a]; omega
      have not_in (z : ℕ) :
          C a z ∉ ((Finset.range t).image (fun b=>C b z)) := by
        intro hm
        obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hm
        have hb' := Finset.mem_range.mp hb
        have hai := columnInjective hc z he
        omega
      by_cases hs : C a x < y
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨lower a ha haq,hs⟩,not_in x⟩)
      · have hw : C a y < x := by
          by_contra! hb
          have hav : y ∈ avail C a x := by
            refine ⟨fun b hb => allfree b (by omega), ?_⟩
            intro b hb he
            have hi := congrArg (C a) he
            rw [rowInvolutive hc a b] at hi
            omega
          have hle := (hc.2 a x (by omega) (by omega)).2 hav
          have hne := allfree a haq
          omega
        have hB := rowBound hc a (C a y)
        rw [rowInvolutive hc a y] at hB
        have hW := (hprev (C a y) (by omega) hw a ha haq).2
        rw [rowInvolutive hc a y] at hW
        have hl : y-H ≤ C a y := by omega
        exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hl,hw⟩,not_in y⟩)
    have hL := removeRankCapacity M N s w inh inw cov
    omega
  have hP : picks.card = q := by
    dsimp [picks]
    rw [Finset.card_image_of_injective _ inh]
    simp
  have hE : stripHoles C H t x = picks := Finset.eq_of_subset_of_card_le fills (by omega)
  intro a ha haq
  let r : Fin q := ⟨a-t,by omega⟩
  have hz : C a x ∈ picks := by
    refine Finset.mem_image.mpr ⟨r,Finset.mem_univ r,?_⟩
    dsimp [s,r]
    have he : t+(a-t)=a := by omega
    rw [he]
  rw [← hE] at hz
  exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp hz).1

/-- A finite verified clean window gives permanent absence of spill for all
    of these rows. Existence of such a window is not assumed universally. -/
theorem cleanWindowKeepsBand {C : ℕ → ℕ → ℕ} (hc : Complete C)
    (H t q A : ℕ) (hs : t+q = 2*H+1) (ht : 0 < t)
    (hfit : ∀ j, A ≤ j → ∀ a<t, j-H ≤ C a j ∧ C a j ≤ j+H)
    (hwin : ∀ j, A ≤ j → j < A+H+t+q+3 → ∀ a, t ≤ a → a<t+q →
      j-H ≤ C a j ∧ C a j ≤ j+H) :
    ∀ j, A ≤ j → ∀ a<t+q, j-H ≤ C a j ∧ C a j ≤ j+H := by
  have progression (j : ℕ) : A ≤ j → ∀ a, t ≤ a → a<t+q →
      j-H ≤ C a j ∧ C a j ≤ j+H := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hA
      by_cases hj : j < A+H+t+q+3
      · exact hwin j hA hj
      · exact residualCleanStep hc H t q A j hs ht (by omega) hfit
          (fun i hi hij => ih i hij hi)
  intro j hj a ha
  by_cases hlt : a<t
  · exact hfit j hj a hlt
  · exact progression j hj a (by omega) ha

#print axioms residualCleanStep
#print axioms cleanWindowKeepsBand


/-- The permanently confined rows cover every value in the strip, since
    their pointwise values are distinct and their number is its width. -/
theorem cleanWindowCertifiesStrip {C : ℕ → ℕ → ℕ} (hc : Complete C)
    (H t q A : ℕ) (hs : t+q = 2*H+1) (ht : 0 < t)
    (hfit : ∀ j, A ≤ j → ∀ a<t, j-H ≤ C a j ∧ C a j ≤ j+H)
    (hwin : ∀ j, A ≤ j → j < A+H+t+q+3 → ∀ a, t ≤ a → a<t+q →
      j-H ≤ C a j ∧ C a j ≤ j+H) :
    ∀ j, A+H ≤ j →
      (Finset.range (t+q)).image (fun a=>C a j) = Finset.Icc (j-H) (j+H) := by
  intro j hj
  have hclean := cleanWindowKeepsBand hc H t q A hs ht hfit hwin j (by omega)
  have hsub : (Finset.range (t+q)).image (fun a=>C a j) ⊆ Finset.Icc (j-H) (j+H) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr (hclean a (Finset.mem_range.mp ha))
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (columnInjective hc j), Finset.card_range, Nat.card_Icc]
  omega

#print axioms cleanWindowCertifiesStrip

end TripodBand
