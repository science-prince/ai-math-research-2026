import OMAReductions.R_oeis_a109385_R1_H2_R1_H2_R1

/-!
A109385, local stability of symmetric optima.
Every globally prime-face-maximal symmetric profile is a local maximizer in the
unrestricted Boolean cube under every single truth-table bit flip. All face
lists and all counting injections are explicit; this is not the global conjecture.

Main theorem: PrimeFlip.primeCount_symmetric_optimum_one_flip.
Auxiliary attainment: PrimeFlip.symmetric_maximum_attained.
-/

namespace PrimeFlip

abbrev Vertex (n : Nat) := Fin n → Bool
abbrev Face (n : Nat) := Fin n → Option Bool

def Fits {n : Nat} (q : Face n) (x : Vertex n) : Prop :=
  ∀ i b, q i = some b → x i = b

def Relax {n : Nat} (q : Face n) (i : Fin n) : Face n :=
  fun j => if j = i then none else q j

def Facet {n : Nat} (q : Face n) (i : Fin n) (b : Bool) : Face n :=
  fun j => if j = i then some b else q j

def Imp {n : Nat} (f : Vertex n → Prop) (q : Face n) : Prop :=
  ∀ x, Fits q x → f x

def Prime {n : Nat} (f : Vertex n → Prop) (q : Face n) : Prop :=
  Imp f q ∧ ∀ i b, q i = some b → ¬ Imp f (Relax q i)

def Add {n : Nat} (f : Vertex n → Prop) (z : Vertex n) : Vertex n → Prop :=
  fun x => x = z ∨ f x

def Drop {n : Nat} (f : Vertex n → Prop) (z : Vertex n) : Vertex n → Prop :=
  fun x => x ≠ z ∧ f x

theorem fits_relax {n : Nat} {q : Face n} {x : Vertex n} (i : Fin n)
    (h : Fits q x) : Fits (Relax q i) x := by
  intro j b hj
  by_cases e : j = i
  · simp [Relax, e] at hj
  · exact h j b (by simpa [Relax, e] using hj)

theorem fits_relax_of_not_at {n : Nat} {q : Face n} {x : Vertex n}
    (i : Fin n) (h : ∀ j b, j ≠ i → q j = some b → x j = b) :
    Fits (Relax q i) x := by
  intro j b hj
  by_cases e : j = i
  · simp [Relax, e] at hj
  · exact h j b e (by simpa [Relax, e] using hj)

theorem imp_relax {n : Nat} {q : Face n} {f : Vertex n → Prop} (i : Fin n)
    (h : Imp f (Relax q i)) : Imp f q :=
  fun x hx => h x (fits_relax i hx)

theorem relax_comm {n : Nat} (q : Face n) (i j : Fin n) :
    Relax (Relax q i) j = Relax (Relax q j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [Relax, hi, hj]

theorem two_parents_fit {n : Nat} {q : Face n} {x : Vertex n} {i j : Fin n}
    (hij : i ≠ j) (hi : Fits (Relax q i) x) (hj : Fits (Relax q j) x) :
    Fits q x := by
  intro k b h
  by_cases hki : k = i
  · have hkj : k ≠ j := fun e => hij (hki.symm.trans e)
    exact hj k b (by simp [Relax, hkj, h])
  · exact hi k b (by simp [Relax, hki, h])

theorem unique_parent_containing_vertex {n : Nat} {q : Face n} {z : Vertex n} {i j : Fin n}
    (hq : ¬ Fits q z) (hi : Fits (Relax q i) z) (hj : Fits (Relax q j) z) :
    i = j := by
  apply Classical.byContradiction
  intro neq
  exact hq (two_parents_fit neq hi hj)

theorem imp_drop_iff {n : Nat} {q : Face n} {z : Vertex n} {f : Vertex n → Prop} :
    Imp (Drop f z) q ↔ Imp f q ∧ ¬ Fits q z := by
  constructor
  · intro h
    exact ⟨fun x hx => (h x hx).2, fun hz => (h z hz).1 rfl⟩
  · rintro ⟨h, hnot⟩ x hx
    exact ⟨fun e => hnot (e ▸ hx), h x hx⟩

theorem imp_unchanged_of_not_fits_add {n : Nat} {q : Face n} {z : Vertex n}
    {f : Vertex n → Prop} (h : ¬ Fits q z) :
    Imp (Add f z) q ↔ Imp f q := by
  constructor
  · intro hp x hx
    rcases hp x hx with rfl | hf
    · exact False.elim (h hx)
    · exact hf
  · exact fun hp x hx => Or.inr (hp x hx)

theorem add_new_prime_fits {n : Nat} {q : Face n} {z : Vertex n}
    {f : Vertex n → Prop} (h : Prime (Add f z) q) (hold : ¬ Prime f q) :
    Fits q z := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hold
  refine ⟨(imp_unchanged_of_not_fits_add hn).mp h.1, ?_⟩
  intro i b hb hrelax
  exact h.2 i b hb (fun x hx => Or.inr (hrelax x hx))

theorem fixed_bit_opposite {n : Nat} {q : Face n} {z : Vertex n}
    {i : Fin n} {b : Bool} (hb : q i = some b)
    (hfit : Fits (Relax q i) z) (hnot : ¬ Fits q z) : b = !z i := by
  have hm : z i ≠ b := by
    intro he
    apply hnot
    intro j a h
    by_cases e : j = i
    · subst j
      rw [hb] at h
      cases h
      exact he
    · exact hfit j a (by simp [Relax, e, h])
  cases hb' : z i <;> cases b <;> simp_all

theorem refix {n : Nat} {q : Face n} {i : Fin n} {b : Bool} (hb : q i = some b) :
    Facet (Relax q i) i b = q := by
  funext j
  by_cases he : j = i
  · subst j
    simp [Facet, hb]
  · simp [Facet, Relax, he]

/-- A newly maximal face when a vertex is deleted is a facet of a single
old maximal face lost to the deletion. The uniqueness is geometric: a vertex
outside a face cannot lie in two of its distinct immediate expansions. -/
theorem new_prime_on_drop {n : Nat} {q : Face n} {z : Vertex n}
    {f : Vertex n → Prop} (hnew : Prime (Drop f z) q) (hold : ¬ Prime f q) :
    ∃ i : Fin n,
      q i = some (!z i) ∧
      Fits (Relax q i) z ∧ Prime f (Relax q i) ∧
      q = Facet (Relax q i) i (!z i) ∧
      ∀ j b, q j = some b → Imp f (Relax q j) → j = i := by
  classical
  obtain ⟨hiq, hnq⟩ := imp_drop_iff.mp hnew.1
  have contains (i : Fin n) (b : Bool) (hb : q i = some b) (hi : Imp f (Relax q i)) :
      Fits (Relax q i) z := by
    apply Classical.byContradiction
    intro nz
    exact hnew.2 i b hb (imp_drop_iff.mpr ⟨hi, nz⟩)
  have hex : ∃ i b, q i = some b ∧ Imp f (Relax q i) := by
    apply Classical.byContradiction
    intro no
    exact hold ⟨hiq, fun i b hb h => no ⟨i,b,hb,h⟩⟩
  obtain ⟨i,b,hb,hi⟩ := hex
  have hz := contains i b hb hi
  have unique (j : Fin n) (c : Bool) (hc : q j = some c) (hj : Imp f (Relax q j)) :
      j = i := unique_parent_containing_vertex hnq (contains j c hc hj) hz
  have hop : q i = some (!z i) := by rw [hb, fixed_bit_opposite hb hz hnq]
  have hp : Prime f (Relax q i) := by
    refine ⟨hi, ?_⟩
    intro j c hc hbig
    by_cases hij : j = i
    · simp [Relax, hij] at hc
    · apply hij
      have hc0 : q j = some c := by simpa [Relax, hij] using hc
      have hj : Imp f (Relax q j) := by
        rw [relax_comm] at hbig
        exact imp_relax i hbig
      exact unique j c hc0 hj
  exact ⟨i, hop, hz, hp, (refix hop).symm, unique⟩

/-- A lost old prime on insertion is not enlarged in two directions by the
same inserted vertex. -/
theorem old_prime_on_add {n : Nat} {q : Face n} {z : Vertex n}
    {f : Vertex n → Prop} (hfz : ¬ f z) (h : Prime f q)
    (hnow : ¬ Prime (Add f z) q) :
    ∃ i : Fin n, q i = some (!z i) ∧ Fits (Relax q i) z ∧ Imp (Add f z) (Relax q i) ∧
      ∀ j b, q j = some b → Imp (Add f z) (Relax q j) → j = i := by
  classical
  have hn : ¬ Fits q z := fun a => hfz (h.1 z a)
  have hcov : Imp (Add f z) q := fun x hx => Or.inr (h.1 x hx)
  have hex : ∃ i b, q i = some b ∧ Imp (Add f z) (Relax q i) := by
    apply Classical.byContradiction
    intro no
    exact hnow ⟨hcov, fun i b hb hp => no ⟨i,b,hb,hp⟩⟩
  obtain ⟨i,b,hb,hi⟩ := hex
  have fits (j : Fin n) (b : Bool) (hb : q j = some b) (hj : Imp (Add f z) (Relax q j)) :
      Fits (Relax q j) z := by
    apply Classical.byContradiction
    intro hu
    exact h.2 j b hb ((imp_unchanged_of_not_fits_add hu).mp hj)
  have hz := fits i b hb hi
  refine ⟨i, by rw [hb, fixed_bit_opposite hb hz hn], hz, hi, ?_⟩
  exact fun j c hc hj => unique_parent_containing_vertex hn (fits j c hc hj) hz






end PrimeFlip

namespace PrimeFlip

def Bit (b : Bool) : Nat := if b then 1 else 0

def Rank {n : Nat} (v : Vertex n) : Nat := (List.ofFn v).countP id

def Put {n : Nat} (v : Vertex n) (i : Fin n) (b : Bool) : Vertex n :=
  fun j => if j = i then b else v j

def Tail {α : Type} {n : Nat} (v : Fin (n+1) → α) : Fin n → α := fun i => v i.succ

def LoV {n : Nat} (q : Face n) : Vertex n := fun i => q i == some true

def HiV {n : Nat} (q : Face n) : Vertex n := fun i => !(q i == some false)

def Lo {n : Nat} (q : Face n) : Nat := Rank (LoV q)
def Hi {n : Nat} (q : Face n) : Nat := Rank (HiV q)

def Sym {n : Nat} (u : Nat → Prop) : Vertex n → Prop := fun x => u (Rank x)

theorem rank_succ {n : Nat} (v : Vertex (n+1)) :
    Rank v = Rank (Tail v) + Bit (v 0) := by
  simp only [Rank, List.ofFn_succ, List.countP_cons, id_eq, Bit]
  rfl

theorem rank_le_n {n : Nat} (v : Vertex n) : Rank v ≤ n := by
  simpa [Rank] using List.countP_le_length (p := id) (l := List.ofFn v)

theorem rank_mono {n : Nat} {x y : Vertex n} (hm : ∀ i, x i = true → y i = true) :
    Rank x ≤ Rank y := by
  induction n with
  | zero => simp [Rank, List.ofFn_zero]
  | succ n ih =>
    rw [rank_succ x, rank_succ y]
    have h : Rank (Tail x) ≤ Rank (Tail y) := ih (fun i => hm i.succ)
    have hh := hm 0
    cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy, Bit] at hh ⊢ <;> omega

theorem rank_put {n : Nat} (v : Vertex n) (i : Fin n) (b : Bool) :
    Rank (Put v i b) + Bit (v i) = Rank v + Bit b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [rank_succ (Put v 0 b), rank_succ v]
      have ht : Tail (Put v 0 b) = Tail v := by
        funext j
        simp [Tail, Put, Fin.succ_ne_zero]
      simp [ht, Put]
      omega
    · rw [rank_succ (Put v j.succ b), rank_succ v]
      have ht : Tail (Put v j.succ b) = Put (Tail v) j b := by
        funext k
        simp [Tail, Put, Fin.succ_inj]
      have hh := ih (Tail v) j
      simp only [Tail] at hh
      rw [ht]
      have hz : Put v j.succ b 0 = v 0 := by
        simp [Put, Ne.symm (Fin.succ_ne_zero j)]
      rw [hz]
      omega

theorem something_of_rank_pos {n : Nat} (v : Vertex n) (hp : 0 < Rank v) :
    ∃ i, v i = true := by
  induction n with
  | zero => simp [Rank, List.ofFn_zero] at hp
  | succ n ih =>
    rw [rank_succ] at hp
    cases h : v 0
    · have ht : 0 < Rank (Tail v) := by simpa [h, Bit] using hp
      obtain ⟨i,hi⟩ := ih (Tail v) ht
      exact ⟨i.succ, hi⟩
    · exact ⟨0, h⟩

theorem something_of_rank_lt {n : Nat} (v : Vertex n) (hl : Rank v < n) :
    ∃ i, v i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rank_succ] at hl
    cases h : v 0
    · exact ⟨0,h⟩
    · have ht : Rank (Tail v) < n := by simp [h, Bit] at hl; omega
      obtain ⟨i,hi⟩ := ih (Tail v) ht
      exact ⟨i.succ, hi⟩

theorem rank_fits {n : Nat} {q : Face n} {x : Vertex n} (h : Fits q x) :
    Lo q ≤ Rank x ∧ Rank x ≤ Hi q := by
  constructor
  · apply rank_mono
    intro i hi
    have hq : q i = some true := by simpa [LoV] using hi
    exact h i true hq
  · apply rank_mono
    intro i hx
    simp only [HiV, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun hf => Bool.noConfusion ((h i false hf).symm.trans hx)

theorem lo_le_hi {n : Nat} (q : Face n) : Lo q ≤ Hi q := by
  apply rank_mono
  intro i hh
  have hq : q i = some true := by simpa [LoV] using hh
  simp [HiV,hq]

theorem hi_le_n {n : Nat} (q : Face n) : Hi q ≤ n := rank_le_n _

theorem lo_succ {n : Nat} (q : Face (n+1)) :
    Lo q = Lo (Tail q) + (if q 0 = some true then 1 else 0) := by
  rw [Lo, rank_succ]
  have h : Tail (LoV q) = LoV (Tail q) := rfl
  rw [h]
  by_cases e : q 0 = some true <;> simp [LoV, Lo, Bit, e]

theorem hi_succ {n : Nat} (q : Face (n+1)) :
    Hi q = Hi (Tail q) + (if q 0 = some false then 0 else 1) := by
  rw [Hi, rank_succ]
  have h : Tail (HiV q) = HiV (Tail q) := rfl
  rw [h]
  by_cases e : q 0 = some false <;> simp [HiV, Hi, Bit, e]

theorem rank_achieved {n : Nat} (q : Face n) (k : Nat) (hk₁ : Lo q ≤ k) (hk₂ : k ≤ Hi q) :
    ∃ x : Vertex n, Fits q x ∧ Rank x = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by have := hi_le_n q; omega
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [Rank,List.ofFn_zero,this]⟩
  | succ n ih =>
    have mk (b : Bool) (hbit : ∀ c, q 0 = some c → b = c) (t : Nat)
        (hl : Lo (Tail q) ≤ t) (hh : t ≤ Hi (Tail q)) (ht : t + Bit b = k) :
        ∃ x : Vertex (n+1), Fits q x ∧ Rank x = k := by
      obtain ⟨x,hx,hr⟩ := ih (Tail q) t hl hh
      let v : Vertex (n+1) := Fin.cases b x
      refine ⟨v, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [v] using hbit
        · simpa [v, Tail] using hx j
      · rw [rank_succ]
        have eq : Tail v = x := by funext j; simp [Tail, v]
        rw [eq, hr]
        simpa [v] using ht
    rw [lo_succ] at hk₁
    rw [hi_succ] at hk₂
    cases hq : q 0 with
    | none =>
      simp [hq] at hk₁ hk₂
      by_cases hk : k ≤ Hi (Tail q)
      · exact mk false (by simp [hq]) k hk₁ hk (by simp [Bit])
      · exact mk true (by simp [hq]) (k-1)
          (by have := lo_le_hi (Tail q); omega) (by omega) (by simp [Bit]; omega)
    | some b =>
      cases b
      · simp [hq] at hk₁ hk₂
        exact mk false (by simp [hq]) k hk₁ hk₂ (by simp [Bit])
      · simp [hq] at hk₁ hk₂
        exact mk true (by simp [hq]) (k-1) (by omega) (by omega) (by simp [Bit]; omega)

theorem imp_sym_iff {n : Nat} {u : Nat → Prop} {q : Face n} :
    Imp (Sym u) q ↔ ∀ k, Lo q ≤ k → k ≤ Hi q → u k := by
  constructor
  · intro h k h1 h2
    obtain ⟨x,hx,hr⟩ := rank_achieved q k h1 h2
    have hh := h x hx
    simpa [Sym, hr] using hh
  · intro h x hx
    exact h (Rank x) (rank_fits hx).1 (rank_fits hx).2

theorem some_fixed_true {n : Nat} (q : Face n) (h : 0 < Lo q) :
    ∃ i, q i = some true := by
  obtain ⟨i,hi⟩ := something_of_rank_pos (LoV q) h
  exact ⟨i, by simpa [LoV] using hi⟩

theorem some_fixed_false {n : Nat} (q : Face n) (h : Hi q < n) :
    ∃ i, q i = some false := by
  obtain ⟨i,hi⟩ := something_of_rank_lt (HiV q) h
  exact ⟨i, by simpa [HiV] using hi⟩

theorem lo_relax {n : Nat} (q : Face n) (i : Fin n) :
    Lo (Relax q i) + (if q i = some true then 1 else 0) = Lo q := by
  have h : LoV (Relax q i) = Put (LoV q) i false := by
    funext j
    by_cases he : j = i <;> simp [Relax, LoV, Put, he]
  unfold Lo
  rw [h]
  simpa [LoV, Bit] using rank_put (LoV q) i false

theorem hi_relax {n : Nat} (q : Face n) (i : Fin n) :
    Hi (Relax q i) = Hi q + (if q i = some false then 1 else 0) := by
  have h : HiV (Relax q i) = Put (HiV q) i true := by
    funext j
    by_cases he : j = i <;> simp [Relax, HiV, Put, he]
  unfold Hi
  rw [h]
  have hh := rank_put (HiV q) i true
  by_cases he : q i = some false <;> simp [HiV, Bit, he] at hh ⊢ <;> omega

theorem lo_facet {n : Nat} (q : Face n) (i : Fin n) (b : Bool) (e : q i = none) :
    Lo (Facet q i b) = Lo q + Bit b := by
  have h : LoV (Facet q i b) = Put (LoV q) i b := by
    funext j
    by_cases he : j = i
    · cases b <;> simp [Facet, LoV, Put, he]
    · simp [Facet, LoV, Put, he]
  unfold Lo
  rw [h]
  simpa [LoV, Bit, e] using rank_put (LoV q) i b

theorem hi_facet {n : Nat} (q : Face n) (i : Fin n) (b : Bool) (e : q i = none) :
    Hi (Facet q i b) + (if b then 0 else 1) = Hi q := by
  have h : HiV (Facet q i b) = Put (HiV q) i b := by
    funext j
    by_cases he : j = i
    · cases b <;> simp [Facet, HiV, Put, he]
    · simp [Facet, HiV, Put, he]
  unfold Hi
  rw [h]
  have hh := rank_put (HiV q) i b
  cases b <;> simp [HiV, Bit, e] at hh ⊢ <;> omega

theorem prime_sym_iff {n : Nat} {u : Nat → Prop} {q : Face n} :
    Prime (Sym u) q ↔
      (∀ k, Lo q ≤ k → k ≤ Hi q → u k) ∧
      (0 < Lo q → ¬u (Lo q-1)) ∧ (Hi q < n → ¬u (Hi q+1)) := by
  constructor
  · intro h
    have ht := imp_sym_iff.mp h.1
    refine ⟨ht, ?_, ?_⟩
    · intro hp hu
      obtain ⟨i,hi⟩ := some_fixed_true q hp
      have hl := lo_relax q i; have hh := hi_relax q i
      simp [hi] at hl hh
      apply h.2 i true hi
      apply imp_sym_iff.mpr
      intro k h1 h2
      by_cases he : k = Lo q-1
      · simpa [he] using hu
      · exact ht k (by omega) (by omega)
    · intro hp hu
      obtain ⟨i,hi⟩ := some_fixed_false q hp
      have hl := lo_relax q i; have hh := hi_relax q i
      simp [hi] at hl hh
      apply h.2 i false hi
      apply imp_sym_iff.mpr
      intro k h1 h2
      by_cases he : k = Hi q+1
      · simpa [he] using hu
      · exact ht k (by omega) (by omega)
  · rintro ⟨ht,hL,hH⟩
    refine ⟨imp_sym_iff.mpr ht, ?_⟩
    intro i b hb h
    have hl := lo_relax q i; have hh := hi_relax q i
    have hlim := hi_le_n (Relax q i)
    have hhull := lo_le_hi q
    have hi := imp_sym_iff.mp h
    cases b
    · simp [hb] at hl hh
      exact hH (by omega) (hi (Hi q+1) (by omega) (by omega))
    · simp [hb] at hl hh
      exact hL (by omega) (hi (Lo q-1) (by omega) (by omega))




end PrimeFlip

namespace PrimeFlip

theorem nd_subset_length {α : Type} (xs ys : List α) (hn : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hn
    have hm : x ∈ ys := sub (List.mem_cons_self)
    have s : xs ⊆ ys.erase x := by
      intro a ha
      have he : a ≠ x := fun e => h.1 (e ▸ ha)
      exact (List.mem_erase_of_ne he).mpr (sub (List.mem_cons_of_mem _ ha))
    have hl := ih (ys.erase x) h.2 s
    rw [List.length_erase_of_mem hm] at hl
    have hp : 0 < ys.length := by cases ys <;> simp_all
    simp only [List.length_cons]
    omega

noncomputable def PList {n : Nat} (qs : List (Face n)) (f : Vertex n → Prop) : List (Face n) :=
  qs.filter fun q => @decide (Prime f q) (Classical.propDecidable _)

noncomputable def Score {n : Nat} (qs : List (Face n)) (f : Vertex n → Prop) : Nat :=
  (PList qs f).length

theorem mem_plist {n : Nat} {qs : List (Face n)} {f : Vertex n → Prop} {q : Face n} :
    q ∈ PList qs f ↔ q ∈ qs ∧ Prime f q := by simp [PList]

theorem length_le_by_map {α β : Type} (xs : List α) (ys : List β) (hn : xs.Nodup) (g : α → β)
    (hm : ∀ x ∈ xs, g x ∈ ys) (hinj : ∀ x y, g x = g y → x = y) :
    xs.length ≤ ys.length := by
  have nd : (xs.map g).Nodup :=
    List.Pairwise.map g (fun x y h he => h (hinj x y he)) hn
  have hsub : xs.map g ⊆ ys := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hm x hx
  simpa using nd_subset_length (xs.map g) ys nd hsub

theorem length_le_by_map_on {α β : Type} (xs : List α) (ys : List β) (hn : xs.Nodup) (g : α → β)
    (hm : ∀ x ∈ xs, g x ∈ ys) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y) :
    xs.length ≤ ys.length := by
  have nd : (xs.map g).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hn₁,hn₂⟩ := List.nodup_cons.mp hn
      apply List.pairwise_cons.mpr
      constructor
      · intro y hy h
        exact hn₁ (by rw [hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy) h]; exact hy)
      · apply ih hn₂ (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        intro a ha b hb
        exact hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  have hsub : xs.map g ⊆ ys := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hm x hx
  simpa using nd_subset_length (xs.map g) ys nd hsub

theorem length_lt_by_map_on {α β : Type} (xs : List α) (ys : List β) (hn : xs.Nodup) (g : α → β)
    (hm : ∀ x ∈ xs, g x ∈ ys) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y)
    (z : β) (hz : z ∈ ys) (hne : ∀ x ∈ xs, g x ≠ z) :
    xs.length < ys.length := by
  classical
  have hle := length_le_by_map_on xs (ys.erase z) hn g
    (fun x hx => (List.mem_erase_of_ne (hne x hx)).mpr (hm x hx)) hinj
  rw [List.length_erase_of_mem hz] at hle
  have hp : 0 < ys.length := by cases ys <;> simp_all
  omega

theorem score_by_map_le {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) {a b : Vertex n → Prop} (g : Face n → Face n)
    (hm : ∀ x, Prime a x → Prime b (g x))
    (hi : ∀ x, Prime a x → ∀ y, Prime a y → g x = g y → x = y) :
    Score qs a ≤ Score qs b := by
  unfold Score
  have nd : (PList qs a).Nodup :=
    List.Pairwise.filter _ hn
  apply length_le_by_map_on (PList qs a) (PList qs b) nd g
  · intro x hx
    exact mem_plist.mpr ⟨hq _,hm x (mem_plist.mp hx).2⟩
  · intro x hx y hy
    exact hi x (mem_plist.mp hx).2 y (mem_plist.mp hy).2

theorem score_by_map_lt {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) {a b : Vertex n → Prop} (g : Face n → Face n)
    (hm : ∀ x, Prime a x → Prime b (g x))
    (hi : ∀ x, Prime a x → ∀ y, Prime a y → g x = g y → x = y)
    (z : Face n) (hz : Prime b z) (hne : ∀ x, Prime a x → g x ≠ z) :
    Score qs a < Score qs b := by
  unfold Score
  have nd : (PList qs a).Nodup :=
    List.Pairwise.filter _ hn
  refine length_lt_by_map_on (PList qs a) (PList qs b) nd g ?_ ?_ z (mem_plist.mpr ⟨hq z,hz⟩) ?_
  · intro x hx
    exact mem_plist.mpr ⟨hq _,hm x (mem_plist.mp hx).2⟩
  · intro x hx y hy
    exact hi x (mem_plist.mp hx).2 y (mem_plist.mp hy).2
  · intro x hx
    exact hne x (mem_plist.mp hx).2

noncomputable def Blend {n : Nat} (b : Vertex n → Prop) (g : Face n → Face n) (q : Face n) : Face n :=
  if @decide (Prime b q) (Classical.propDecidable _) then q else g q

theorem blend_map {n : Nat} {a b : Vertex n → Prop} (g : Face n → Face n)
    (hm : ∀ x, Prime a x → ¬ Prime b x → Prime b (g x) ∧ ¬ Prime a (g x)) :
    ∀ x, Prime a x → Prime b (Blend b g x) := by
  intro x hx
  classical
  by_cases h : Prime b x
  · simp [Blend, h]
  · simpa [Blend, h] using (hm x hx h).1

theorem blend_inj {n : Nat} {a b : Vertex n → Prop} (g : Face n → Face n)
    (hm : ∀ x, Prime a x → ¬ Prime b x → Prime b (g x) ∧ ¬ Prime a (g x))
    (hi : ∀ x, Prime a x → ¬ Prime b x → ∀ y, Prime a y → ¬ Prime b y → g x = g y → x = y) :
    ∀ x, Prime a x → ∀ y, Prime a y → Blend b g x = Blend b g y → x = y := by
  intro x hx y hy he
  classical
  by_cases hxb : Prime b x <;> by_cases hyb : Prime b y
  · simpa [Blend,hxb,hyb] using he
  · simp [Blend,hxb,hyb] at he
    exact False.elim ((hm y hy hyb).2 (he ▸ hx))
  · simp [Blend,hxb,hyb] at he
    exact False.elim ((hm x hx hxb).2 (he.symm ▸ hy))
  · exact hi x hx hxb y hy hyb (by simpa [Blend,hxb,hyb] using he)





end PrimeFlip

namespace PrimeFlip

theorem fits_of_facet {n : Nat} {q : Face n} {i : Fin n} {b : Bool} {x : Vertex n}
    (hfree : q i = none) (hx : Fits (Facet q i b) x) : Fits q x := by
  intro j c hc
  by_cases he : j = i
  · subst j
    simp [hfree] at hc
  · exact hx j c (by simp [Facet,he,hc])

theorem relax_facet_free {n : Nat} {q : Face n} {i : Fin n} (b : Bool) (hf : q i = none) :
    Relax (Facet q i b) i = q := by
  funext j
  by_cases he : j = i
  · subst j
    simp [Relax,hf]
  · simp [Relax,Facet,he]

theorem put_fits_free {n : Nat} {q : Face n} {x : Vertex n} (i : Fin n) (b : Bool)
    (hr : q i = none) (h : Fits q x) : Fits q (Put x i b) := by
  intro j c hc
  by_cases e : j = i
  · subst j
    simp [hr] at hc
  · simpa [Put,e] using h j c hc

theorem loV_fits {n : Nat} (q : Face n) : Fits q (LoV q) := by
  intro i b hb
  cases b <;> simp [LoV,hb]

theorem hiV_fits {n : Nat} (q : Face n) : Fits q (HiV q) := by
  intro i b hb
  cases b <;> simp [HiV,hb]

theorem width_free_pair {n : Nat} {q : Face n} {i j : Fin n}
    (hi : q i = none) (hj : q j = none) (hne : i ≠ j) : Lo q + 2 ≤ Hi q := by
  let v := Put (LoV q) i true
  let w := Put v j true
  have hi₁ := rank_put (LoV q) i true
  have hi₂ := rank_put v j true
  have hr : Rank v = Lo q + 1 := by simpa [v,Lo,LoV,hi,Bit] using hi₁
  have hj₀ : v j = false := by simp [v, Put, Ne.symm hne, LoV, hj]
  have hw : Rank w = Rank v + 1 := by simpa [w,hj₀,Bit] using hi₂
  have hwq := put_fits_free j true hj (put_fits_free i true hi (loV_fits q))
  have h : Rank w ≤ Hi q := (rank_fits hwq).2
  omega

theorem lower_or_upper_of_new_drop {n : Nat} {u : Nat → Prop} {q : Face n} {z : Vertex n}
    (hnew : Prime (Drop (Sym u) z) q) (hold : ¬ Prime (Sym u) q) :
    ∃ p : Face n, ∃ i : Fin n,
      Prime (Sym u) p ∧ Fits p z ∧ p i = none ∧
      (Lo p = 0 ∨ Hi p = n) ∧ q = Facet p i (!z i) := by
  obtain ⟨i, _, hz, hp, hq, unique⟩ := new_prime_on_drop hnew hold
  let p := Relax q i
  have hf : p i = none := by simp [p,Relax]
  have hp0 : Prime (Sym u) p := hp
  have key : ∀ k, Lo p ≤ k → k ≤ Hi p → u k := imp_sym_iff.mp hp0.1
  refine ⟨p,i,hp,hz,hf,?_,hq⟩
  cases he : z i
  · left
    by_cases h0 : Lo p = 0
    · exact h0
    · obtain ⟨j,hj⟩ := some_fixed_true p (by omega)
      have hji : j ≠ i := by
        intro h
        subst j
        simp [hf] at hj
      have hqj : q j = some true := by
        rw [hq]
        simpa [Facet,hji] using hj
      have hq' : q = Facet p i true := by simpa [he,p] using hq
      have hl1 := lo_facet p i true hf
      have hh1 := hi_facet p i true hf
      have hl2 := lo_relax q j
      have hh2 := hi_relax q j
      simp [← hq', Bit] at hl1 hh1
      simp [hqj] at hl2 hh2
      have hmp : Imp (Sym u) (Relax q j) := by
        apply imp_sym_iff.mpr
        intro k h₁ h₂
        exact key k (by omega) (by omega)
      exact False.elim (hji (unique j true hqj hmp))
  · right
    by_cases h0 : Hi p = n
    · exact h0
    · have hb := hi_le_n p
      obtain ⟨j,hj⟩ := some_fixed_false p (by omega)
      have hji : j ≠ i := by
        intro h
        subst j
        simp [hf] at hj
      have hqj : q j = some false := by
        rw [hq]
        simpa [Facet,hji] using hj
      have hq' : q = Facet p i false := by simpa [he,p] using hq
      have hl1 := lo_facet p i false hf
      have hh1 := hi_facet p i false hf
      have hl2 := lo_relax q j
      have hh2 := hi_relax q j
      simp [← hq', Bit] at hl1 hh1
      simp [hqj] at hl2 hh2
      have hmp : Imp (Sym u) (Relax q j) := by
        apply imp_sym_iff.mpr
        intro k h₁ h₂
        exact key k (by omega) (by omega)
      exact False.elim (hji (unique j false hqj hmp))

/-- If all endpoint runs of a symmetric profile have at most two layers,
deleting one vertex cannot increase the number of prime faces. -/
theorem drop_noninc {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop)
    (hb : ∀ p : Face n, Prime (Sym u) p → Lo p = 0 ∨ Hi p = n → Hi p ≤ Lo p + 1)
    (z : Vertex n) : Score qs (Drop (Sym u) z) ≤ Score qs (Sym u) := by
  classical
  let a : Vertex n → Prop := Drop (Sym u) z
  let b : Vertex n → Prop := Sym u
  let R (q p : Face n) : Prop :=
    ∃ i : Fin n, Prime b p ∧ Fits p z ∧ p i = none ∧
      (Lo p = 0 ∨ Hi p = n) ∧ q = Facet p i (!z i)
  have hx (q : Face n) (ha : Prime a q ∧ ¬ Prime b q) : ∃ p, R q p :=
    lower_or_upper_of_new_drop ha.1 ha.2
  let g (q : Face n) : Face n := if h : Prime a q ∧ ¬ Prime b q then Classical.choose (hx q h) else q
  have hr (q : Face n) (ha : Prime a q) (hb' : ¬ Prime b q) : R q (g q) := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb'⟩
    simpa [g,h] using Classical.choose_spec (hx q h)
  have hmap (q : Face n) (ha : Prime a q) (hb' : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) := by
    obtain ⟨i,hp,hfit,_,_,_⟩ := hr q ha hb'
    exact ⟨hp, fun he => (imp_drop_iff.mp he.1).2 hfit⟩
  have hinj (x : Face n) (ha : Prime a x) (hbx : ¬ Prime b x) (y : Face n)
      (hb₁ : Prime a y) (hby : ¬ Prime b y) (he : g x = g y) : x = y := by
    have hh := hr y hb₁ hby
    rw [← he] at hh
    obtain ⟨j,_,_,hj,_,hy⟩ := hh
    obtain ⟨i,hp,_,hi,hbound,hx'⟩ := hr x ha hbx
    have hsize := hb (g x) hp hbound
    have heq : i = j := by
      apply Classical.byContradiction
      intro hn
      have hw := width_free_pair hi hj hn
      omega
    rw [hx',hy,heq]
  exact score_by_map_le qs hn hq (Blend b g) (blend_map g hmap) (blend_inj g hmap hinj)





end PrimeFlip

namespace PrimeFlip

theorem same_rank_mono {n : Nat} {x y : Vertex n}
    (h : ∀ i, x i = true → y i = true) (he : Rank x = Rank y) : x = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp_all
  let z := Put x i true
  have h₁ : Rank z = Rank x + 1 := by simpa [z, hx, Bit] using rank_put x i true
  have h₂ : Rank z ≤ Rank y := by
    apply rank_mono
    intro j hj
    by_cases e : j = i
    · simpa [e] using hy
    · exact h j (by simpa [z,Put,e] using hj)
  omega

theorem rank_at_low {n : Nat} {q : Face n} {x : Vertex n}
    (h : Fits q x) (hr : Rank x = Lo q) : x = LoV q := by
  symm
  apply same_rank_mono _ hr.symm
  intro i hi
  exact h i true (by simpa [LoV] using hi)

theorem rank_at_high {n : Nat} {q : Face n} {x : Vertex n}
    (h : Fits q x) (hr : Rank x = Hi q) : x = HiV q := by
  apply same_rank_mono _ hr
  intro i hi
  have hh : q i ≠ some false := by
    intro hc
    have hm := h i false hc
    simp [hi] at hm
  simpa [HiV] using hh

theorem free_value_lo {n : Nat} {q : Face n} {z : Vertex n}
    (hz : Fits q z) (h : ∀ i, q i = none → z i = false) : z = LoV q := by
  funext i
  cases e : q i with
  | none => simpa [LoV,e] using h i e
  | some b => cases b <;> simpa [LoV,e] using hz i _ e

theorem free_value_hi {n : Nat} {q : Face n} {z : Vertex n}
    (hz : Fits q z) (h : ∀ i, q i = none → z i = true) : z = HiV q := by
  funext i
  cases e : q i with
  | none => simpa [HiV,e] using h i e
  | some b => cases b <;> simpa [HiV,e] using hz i _ e

theorem new_add_free_bits_equal {n : Nat} {u : Nat → Prop} {q : Face n} {z : Vertex n}
    (hf : ¬u (Rank z)) (hc : Imp (Add (Sym u) z) q) (hz : Fits q z) {i j : Fin n}
    (hi : q i = none) (hj : q j = none) : z i = z j := by
  apply Classical.byContradiction
  intro hneq
  have hn : i ≠ j := fun he => hneq (congrArg z he)
  let v := Put z i (!z i)
  let w := Put v j (!z j)
  have hwq : Fits q w := put_fits_free j (!z j) hj (put_fits_free i (!z i) hi hz)
  have hvj : v j = z j := by simp [v,Put,Ne.symm hn]
  have hwi : w i = !z i := by simp [w,v,Put,hn]
  have hnw : w ≠ z := by
    intro he
    rw [he] at hwi
    cases hx : z i <;> simp [hx] at hwi
  have hr₁ : Rank v + Bit (z i) = Rank z + Bit (!z i) := rank_put z i (!z i)
  have hr₂ : Rank w + Bit (z j) = Rank v + Bit (!z j) := by
    simpa [← hvj,w] using rank_put v j (!z j)
  have same : Rank w = Rank z := by
    cases xi : z i <;> cases xj : z j <;> simp [xi,xj,Bit] at hneq hr₁ hr₂ <;> omega
  rcases hc w hwq with h | h
  · exact hnw h
  · exact hf (by simpa [Sym,same] using h)

theorem inserted_true_off_rank {n : Nat} {u : Nat → Prop} {q : Face n} {z : Vertex n}
    (hh : Imp (Add (Sym u) z) q) (a : Nat) (hl : Lo q ≤ a) (hu : a ≤ Hi q)
    (ne : a ≠ Rank z) : u a := by
  obtain ⟨x,hx,hr⟩ := rank_achieved q a hl hu
  rcases hh x hx with rfl | h
  · exact False.elim (ne hr.symm)
  · simpa [Sym,hr] using h

theorem new_add_old_facet {n : Nat} {u : Nat → Prop} {q : Face n} {z : Vertex n}
    (hf : ¬u (Rank z)) (h : Prime (Add (Sym u) z) q) (hz : Fits q z)
    (i : Fin n) (hi : q i = none) :
    Prime (Sym u) (Facet q i (!z i)) := by
  have hall (j : Fin n) (hj : q j = none) : z j = z i :=
    new_add_free_bits_equal hf h.1 hz hj hi
  cases he : z i
  · have hlow : z = LoV q := free_value_lo hz (fun j hj => (hall j hj).trans he)
    have hr : Rank z = Lo q := congrArg Rank hlow
    let p := Facet q i true
    have hpL : Lo p = Lo q + 1 := by simpa [p,Bit] using lo_facet q i true hi
    have hpH : Hi p = Hi q := by simpa [p] using hi_facet q i true hi
    have goal : Prime (Sym u) p := by
      apply prime_sym_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro k hk₁ hk₂
        exact inserted_true_off_rank h.1 k (by omega) (by omega) (by omega)
      · intro _
        rw [hpL]
        simpa [hr] using hf
      · intro h₁ hu
        have hl : Hi q < n := by omega
        obtain ⟨j,hj⟩ := some_fixed_false q hl
        have hL := lo_relax q j
        have hH := hi_relax q j
        simp [hj] at hL hH
        have hm : LoV (Relax q j) = z := by
          rw [hlow]
          funext k
          by_cases eq : k = j
          · subst k; simp [LoV,Relax,hj]
          · simp [LoV,Relax,eq]
        apply h.2 j false hj
        intro x hx
        have hh := rank_fits hx
        by_cases ee : Rank x = Rank z
        · left
          exact (rank_at_low hx (by omega)).trans hm
        · right
          change u (Rank x)
          by_cases endpt : Rank x = Hi q + 1
          · simpa [hpH,endpt] using hu
          · exact inserted_true_off_rank h.1 (Rank x) (by omega) (by omega) ee
    simpa [he,p] using goal
  · have hhigh : z = HiV q := free_value_hi hz (fun j hj => (hall j hj).trans he)
    have hr : Rank z = Hi q := congrArg Rank hhigh
    let p := Facet q i false
    have hpL : Lo p = Lo q := by simpa [p,Bit] using lo_facet q i false hi
    have hpH : Hi p + 1 = Hi q := by simpa [p] using hi_facet q i false hi
    have goal : Prime (Sym u) p := by
      apply prime_sym_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro k hk₁ hk₂
        exact inserted_true_off_rank h.1 k (by omega) (by omega) (by omega)
      · intro h₁ hu
        have hl : 0 < Lo q := by omega
        obtain ⟨j,hj⟩ := some_fixed_true q hl
        have hL := lo_relax q j
        have hH := hi_relax q j
        simp [hj] at hL hH
        have hm : HiV (Relax q j) = z := by
          rw [hhigh]
          funext k
          by_cases eq : k = j
          · subst k; simp [HiV,Relax,hj]
          · simp [HiV,Relax,eq]
        apply h.2 j true hj
        intro x hx
        have hh := rank_fits hx
        by_cases ee : Rank x = Rank z
        · left
          exact (rank_at_high hx (by omega)).trans hm
        · right
          change u (Rank x)
          by_cases endpt : Rank x = Lo q - 1
          · simpa [hpL,endpt] using hu
          · exact inserted_true_off_rank h.1 (Rank x) (by omega) (by omega) ee
      · intro _
        have hh : Hi p + 1 = Rank z := hpH.trans hr.symm
        simpa [hh] using hf
    simpa [he,p] using goal

theorem singleton_new_add_not_prime {n : Nat} {u : Nat → Prop} {q : Face n} {z : Vertex n}
    (h : Prime (Add (Sym u) z) q) (hz : Fits q z) (hn : ∀ i, q i ≠ none)
    (neighbor : (0 < Rank z ∧ u (Rank z-1)) ∨ (Rank z < n ∧ u (Rank z+1))) : False := by
  have hl : z = LoV q := free_value_lo hz (fun i hi => False.elim (hn i hi))
  have hh : z = HiV q := free_value_hi hz (fun i hi => False.elim (hn i hi))
  have hrl : Rank z = Lo q := congrArg Rank hl
  have hrh : Rank z = Hi q := congrArg Rank hh
  rcases neighbor with ⟨hn, hu⟩ | ⟨hn,hu⟩
  · obtain ⟨i,hi⟩ := some_fixed_true q (by omega)
    apply h.2 i true hi
    have hL := lo_relax q i; have hH := hi_relax q i
    simp [hi] at hL hH
    have hm : HiV (Relax q i) = z := by
      rw [hh]
      funext j
      by_cases e : j = i
      · subst j; simp [HiV,Relax,hi]
      · simp [HiV,Relax,e]
    intro x hx
    have hxr := rank_fits hx
    by_cases he : Rank x = Rank z
    · exact Or.inl ((rank_at_high hx (by omega)).trans hm)
    · right
      have eq : Rank x = Rank z - 1 := by omega
      simpa [Sym,eq] using hu
  · obtain ⟨i,hi⟩ := some_fixed_false q (by omega)
    apply h.2 i false hi
    have hL := lo_relax q i; have hH := hi_relax q i
    simp [hi] at hL hH
    have hm : LoV (Relax q i) = z := by
      rw [hl]
      funext j
      by_cases e : j = i
      · subst j; simp [LoV,Relax,hi]
      · simp [LoV,Relax,e]
    intro x hx
    have hxr := rank_fits hx
    by_cases he : Rank x = Rank z
    · exact Or.inl ((rank_at_low hx (by omega)).trans hm)
    · right
      have eq : Rank x = Rank z + 1 := by omega
      simpa [Sym,eq] using hu

/-- A false vertex in a layer adjacent to a true layer cannot increase the
number of prime faces when inserted into a symmetric truth set. -/
theorem add_noninc {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop) (z : Vertex n)
    (hf : ¬u (Rank z)) (neighbor : (0 < Rank z ∧ u (Rank z-1)) ∨ (Rank z < n ∧ u (Rank z+1))) :
    Score qs (Add (Sym u) z) ≤ Score qs (Sym u) := by
  classical
  let a : Vertex n → Prop := Add (Sym u) z
  let b : Vertex n → Prop := Sym u
  have hf₁ (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) : ∃ i, q i = none := by
    have hz := add_new_prime_fits ha hb
    apply Classical.byContradiction
    intro no
    exact singleton_new_add_not_prime ha hz (fun i h => no ⟨i,h⟩) neighbor
  let g (q : Face n) : Face n :=
    if h : Prime a q ∧ ¬ Prime b q then
      Facet q (Classical.choose (hf₁ q h.1 h.2)) (!z (Classical.choose (hf₁ q h.1 h.2)))
    else q
  have rel (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      ∃ i : Fin n, q i = none ∧ g q = Facet q i (!z i) ∧ q = Relax (g q) i := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb⟩
    let i := Classical.choose (hf₁ q ha hb)
    have hi : q i = none := Classical.choose_spec (hf₁ q ha hb)
    have hr : g q = Facet q i (!z i) := by simp [g,h,i]
    exact ⟨i,hi,hr,by rw [hr,relax_facet_free (!z i) hi]⟩
  have hmap (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) := by
    obtain ⟨i,hi,he,hr⟩ := rel q ha hb
    have hz := add_new_prime_fits ha hb
    refine ⟨by rw [he]; exact new_add_old_facet hf ha hz i hi, ?_⟩
    intro hp
    have hv : g q i = some (!z i) := by simp [he,Facet]
    exact hp.2 i (!z i) hv (hr ▸ ha.1)
  have hinj (x : Face n) (ha : Prime a x) (hbx : ¬ Prime b x) (y : Face n)
      (hb₁ : Prime a y) (hby : ¬ Prime b y) (he : g x = g y) : x = y := by
    obtain ⟨i,_,_,hix⟩ := rel x ha hbx
    obtain ⟨j,_,_,hjy⟩ := rel y hb₁ hby
    rw [← he] at hjy
    have hp := (hmap x ha hbx).1
    have hfit : ¬ Fits (g x) z := fun h => hf (hp.1 z h)
    have hx := add_new_prime_fits ha hbx
    have hy := add_new_prime_fits hb₁ hby
    rw [hix] at hx
    rw [hjy] at hy
    have ee := unique_parent_containing_vertex hfit hx hy
    rw [hix,hjy,ee]
  exact score_by_map_le qs hn hq (Blend b g) (blend_map g hmap) (blend_inj g hmap hinj)





end PrimeFlip

namespace PrimeFlip

def SymOptimal {n : Nat} (qs : List (Face n)) (u : Nat → Prop) : Prop :=
  ∀ v : Nat → Prop, Score qs (Sym v) ≤ Score qs (Sym u)

theorem optimal_neighbor {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop) (opt : SymOptimal qs u)
    (z : Vertex n) (hf : ¬u (Rank z)) :
    (0 < Rank z ∧ u (Rank z-1)) ∨ (Rank z < n ∧ u (Rank z+1)) := by
  classical
  apply Classical.byContradiction
  intro no
  let k := Rank z
  let v : Nat → Prop := fun t => t = k ∨ u t
  have kn : k ≤ n := rank_le_n z
  have left : 0 < k → ¬u (k-1) := fun h hh => no (Or.inl ⟨h,hh⟩)
  have right : k < n → ¬u (k+1) := fun h hh => no (Or.inr ⟨h,hh⟩)
  have old (q : Face n) (hp : Prime (Sym u) q) : Prime (Sym v) q := by
    obtain ⟨all,low,high⟩ := prime_sym_iff.mp hp
    have hbound := lo_le_hi q
    have hlimit := hi_le_n q
    apply prime_sym_iff.mpr
    refine ⟨fun t a b => Or.inr (all t a b), ?_, ?_⟩
    · intro hlo h
      rcases h with he | hh
      · have heq : Lo q = k+1 := by omega
        exact right (by omega) (by rw [← heq]; exact all (Lo q) (by omega) hbound)
      · exact low hlo hh
    · intro hhi h
      rcases h with he | hh
      · have heq : Hi q = k-1 := by omega
        exact left (by omega) (by rw [← heq]; exact all (Hi q) hbound (by omega))
      · exact high hhi hh
  let p : Face n := fun i => some (z i)
  have hpl : Lo p = k := by
    have he : LoV p = z := by funext i; cases h : z i <;> simp [LoV,p,h]
    exact congrArg Rank he
  have hph : Hi p = k := by
    have he : HiV p = z := by funext i; cases h : z i <;> simp [HiV,p,h]
    exact congrArg Rank he
  have hp : Prime (Sym v) p := by
    apply prime_sym_iff.mpr
    refine ⟨fun t a b => Or.inl (by omega), ?_, ?_⟩
    · intro hp hv
      rcases hv with he | hh
      · omega
      · exact left (by omega) (by rwa [hpl] at hh)
    · intro hp hv
      rcases hv with he | hh
      · omega
      · exact right (by omega) (by rwa [hph] at hh)
  have miss : ¬ Prime (Sym u) p := by
    intro h
    have hh := imp_sym_iff.mp h.1 k (by omega) (by omega)
    exact hf hh
  have bigger := score_by_map_lt qs hn hq id old (fun x _ y _ => fun he => he) p hp
    (fun q h eq => miss (eq ▸ h))
  have small := opt v
  omega

theorem rank_all_zero (n : Nat) : Rank (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => simp [Rank, List.ofFn_zero]
  | succ n ih =>
    rw [rank_succ]
    change Rank (fun _ : Fin n => false) + Bit false = 0
    simp [ih, Bit]

theorem rank_all_one (n : Nat) : Rank (fun _ : Fin n => true) = n := by
  induction n with
  | zero => simp [Rank, List.ofFn_zero]
  | succ n ih =>
    rw [rank_succ]
    change Rank (fun _ : Fin n => true) + Bit true = n + 1
    simp [ih, Bit]

theorem lo_zero_fits {n : Nat} (p : Face n) (h : Lo p = 0) :
    Fits p (fun _ => false) := by
  have he : (fun _ : Fin n => false) = LoV p := by
    apply same_rank_mono (fun _ h => Bool.noConfusion h)
    rw [rank_all_zero, ← h]
    rfl
  rw [he]
  exact loV_fits p

theorem free_pair_at_lower_boundary {n : Nat} (p : Face n) (hL : Lo p = 0) (hH : 2 ≤ Hi p) :
    ∃ i j : Fin n, i ≠ j ∧ p i = none ∧ p j = none := by
  have hz := lo_zero_fits p hL
  have no1 (i : Fin n) : p i ≠ some true := fun he => Bool.noConfusion (hz i true he)
  have h (i : Fin n) (hi : HiV p i = true) : p i = none := by
    cases hh : p i with
    | none => rfl
    | some b =>
      cases b
      · simp [HiV,hh] at hi
      · exact False.elim (no1 i hh)
  obtain ⟨i,hi⟩ := something_of_rank_pos (HiV p) (by change 0 < Hi p; omega)
  let v := Put (HiV p) i false
  have hv := rank_put (HiV p) i false
  have hh : Rank v + 1 = Hi p := by simpa [v,hi,Bit,Hi] using hv
  obtain ⟨j,hj⟩ := something_of_rank_pos v (by omega)
  have hne : j ≠ i := by
    intro e
    subst j
    simp [v,Put] at hj
  exact ⟨i,j,Ne.symm hne,h i hi,h j (by simpa [v,Put,hne] using hj)⟩

/-- Turning the all-zero vertex off in a symmetric function with a true
initial run of at least three weights makes a strict improvement. -/
theorem optimal_initial_run {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop) (opt : SymOptimal qs u)
    (p : Face n) (hp : Prime (Sym u) p) (hL : Lo p = 0) : Hi p ≤ 1 := by
  classical
  by_cases pass : Hi p ≤ 1
  · exact pass
  let v : Nat → Prop := fun t => t ≠ 0 ∧ u t
  let a : Vertex n → Prop := Sym u
  let b : Vertex n → Prop := Sym v
  let z : Vertex n := fun _ => false
  have common (q : Face n) (h : Prime a q) (hl : Lo q = 0) : Hi q = Hi p := by
    obtain ⟨pq,_,uq⟩ := prime_sym_iff.mp h
    obtain ⟨pp,_,up⟩ := prime_sym_iff.mp hp
    have r := hi_le_n p; have s := hi_le_n q
    by_cases hlt : Hi q < Hi p
    · exact False.elim (uq (by omega) (pp (Hi q+1) (by omega) (by omega)))
    · by_cases hlt' : Hi p < Hi q
      · exact False.elim (up (by omega) (pq (Hi p+1) (by omega) (by omega)))
      · omega
  have preserve (q : Face n) (h : Prime a q) (hl : Lo q ≠ 0) : Prime b q := by
    obtain ⟨pq,lq,uq⟩ := prime_sym_iff.mp h
    apply prime_sym_iff.mpr
    exact ⟨fun k h₁ h₂ => ⟨by omega,pq k h₁ h₂⟩,
      fun h₁ e => lq h₁ e.2, fun h₁ e => uq h₁ e.2⟩
  have facet (q : Face n) (h : Prime a q) (hl : Lo q = 0) (i : Fin n) (hi : q i = none) :
      Prime b (Facet q i true) ∧ ¬ Prime a (Facet q i true) := by
    obtain ⟨all,_,high⟩ := prime_sym_iff.mp h
    have h1 := lo_facet q i true hi
    have h2 := hi_facet q i true hi
    simp [Bit,hl] at h1 h2
    constructor
    · apply prime_sym_iff.mpr
      exact ⟨fun k h₁ h₂ => ⟨by omega,all k (by omega) (by omega)⟩,
        fun _ e => e.1 (by omega),
        fun h₁ e => high (by omega) (by simpa [h2] using e.2)⟩
    · intro hh
      have hqi : Facet q i true i = some true := by simp [Facet]
      apply hh.2 i true hqi
      rw [relax_facet_free true hi]
      exact h.1
  have picked (q : Face n) (h : Prime a q ∧ ¬ Prime b q) : ∃ i, q i = none := by
    have hl : Lo q = 0 := by
      by_cases hh : Lo q = 0
      · exact hh
      · exact False.elim (h.2 (preserve q h.1 hh))
    have hh := common q h.1 hl
    obtain ⟨i,_,_,hi,_⟩ := free_pair_at_lower_boundary q hl (by omega)
    exact ⟨i,hi⟩
  let g (q : Face n) : Face n :=
    if h : Prime a q ∧ ¬ Prime b q then Facet q (Classical.choose (picked q h)) true else q
  have rel (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      ∃ i : Fin n, q i = none ∧ g q = Facet q i true ∧ q = Relax (g q) i := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb⟩
    let i := Classical.choose (picked q h)
    have hi : q i = none := Classical.choose_spec (picked q h)
    have hr : g q = Facet q i true := by simp [g,h,i]
    exact ⟨i,hi,hr,by rw [hr,relax_facet_free true hi]⟩
  have map (x : Face n) (ha : Prime a x) (hb : ¬ Prime b x) :
      Prime b (g x) ∧ ¬ Prime a (g x) := by
    have hx : Lo x = 0 := by
      by_cases hh : Lo x = 0
      · exact hh
      · exact False.elim (hb (preserve x ha hh))
    obtain ⟨i,hi,he,_⟩ := rel x ha hb
    rw [he]
    exact facet x ha hx i hi
  have xi (q gq : Face n) (i : Fin n) (hi : gq = Facet q i true) : ¬ Fits gq z := by
    intro h
    have e : gq i = some true := by simp [hi,Facet]
    exact Bool.noConfusion (h i true e)
  have inj (x : Face n) (ha : Prime a x) (hbx : ¬ Prime b x) (y : Face n)
      (hb₁ : Prime a y) (hby : ¬ Prime b y) (he : g x = g y) : x = y := by
    obtain ⟨i,_,hx,hix⟩ := rel x ha hbx
    obtain ⟨j,_,_,hjy⟩ := rel y hb₁ hby
    rw [← he] at hjy
    have hxl : Lo x = 0 := by
      by_cases ht : Lo x = 0
      · exact ht
      · exact False.elim (hbx (preserve x ha ht))
    have hyl : Lo y = 0 := by
      by_cases ht : Lo y = 0
      · exact ht
      · exact False.elim (hby (preserve y hb₁ ht))
    have hxf : Fits x z := lo_zero_fits x hxl
    have hyf : Fits y z := lo_zero_fits y hyl
    rw [hix] at hxf
    rw [hjy] at hyf
    have e := unique_parent_containing_vertex (xi x (g x) i hx) hxf hyf
    rw [hix,hjy,e]
  have hpb : ¬ Prime b p := by
    intro hh
    have hh' := imp_sym_iff.mp hh.1 0 (by omega) (by omega)
    exact hh'.1 rfl
  obtain ⟨i,j,hij,hi,hj⟩ := free_pair_at_lower_boundary p hL (by omega)
  obtain ⟨k,hk,kg,kr⟩ := rel p hp hpb
  have extra (j : Fin n) (hj : p j = none) (hne : j ≠ k) :
      ∀ x, Prime a x → Blend b g x ≠ Facet p j true := by
    intro x h
    by_cases e : Prime b x
    · intro he
      have he' : x = Facet p j true := by simpa [Blend,e] using he
      exact (facet p hp hL j hj).2 (he' ▸ h)
    · intro he
      have eq : g x = Facet p j true := by simpa [Blend,e] using he
      obtain ⟨c,hc,_,hx⟩ := rel x h e
      have hl : Lo x = 0 := by
        by_cases ht : Lo x = 0
        · exact ht
        · exact False.elim (e (preserve x h ht))
      have hf : Fits x z := lo_zero_fits x hl
      have hg : Fits p z := lo_zero_fits p hL
      have hr : p = Relax (g x) j := by rw [eq,relax_facet_free true hj]
      rw [hx] at hf
      rw [hr] at hg
      have ec := unique_parent_containing_vertex (xi p (g x) j eq) hf hg
      have ep : x = p := by rw [hx,hr,ec]
      have ee : Facet p k true = Facet p j true := by simpa [ep,kg] using eq
      have ht := congrArg (fun q : Face n => q j) ee
      simp [Facet,hne,hj] at ht
  have doExtra (j : Fin n) (hj : p j = none) (hjk : j ≠ k) : False := by
    have larger := score_by_map_lt qs hn hq (Blend b g) (blend_map g map) (blend_inj g map inj)
      (Facet p j true) (facet p hp hL j hj).1 (extra j hj hjk)
    exact (Nat.not_lt_of_ge (opt v)) larger
  by_cases hik : i = k
  · exact False.elim (doExtra j hj (fun he => hij (hik.trans he.symm)))
  · exact False.elim (doExtra i hi hik)




end PrimeFlip

namespace PrimeFlip

def Neg {n : Nat} (x : Vertex n) : Vertex n := fun i => !x i

def NegFace {n : Nat} (p : Face n) : Face n := fun i => (p i).map Bool.not

theorem neg_neg {n : Nat} (v : Vertex n) : Neg (Neg v) = v := by funext i; simp [Neg]

theorem neg_face_neg_face {n : Nat} (p : Face n) : NegFace (NegFace p) = p := by
  funext i
  cases h : p i <;> simp [NegFace,h]

theorem rank_neg {n : Nat} (x : Vertex n) : Rank (Neg x) + Rank x = n := by
  induction n with
  | zero => simp [Rank, List.ofFn_zero]
  | succ n ih =>
    rw [rank_succ (Neg x),rank_succ x]
    have e : Tail (Neg x) = Neg (Tail x) := rfl
    rw [e]
    have h := ih (Tail x)
    cases h0 : x 0 <;> simp [Neg,h0,Bit] <;> omega

theorem lo_neg_face {n : Nat} (p : Face n) : Lo (NegFace p) = n - Hi p := by
  have e : LoV (NegFace p) = Neg (HiV p) := by
    funext i
    cases h : p i with
    | none => simp [LoV,HiV,NegFace,Neg,h]
    | some b => cases b <;> simp [LoV,HiV,NegFace,Neg,h]
  unfold Lo Hi
  rw [e]
  have h := rank_neg (HiV p)
  omega

theorem hi_neg_face {n : Nat} (p : Face n) : Hi (NegFace p) = n - Lo p := by
  have e : HiV (NegFace p) = Neg (LoV p) := by
    funext i
    cases h : p i with
    | none => simp [LoV,HiV,NegFace,Neg,h]
    | some b => cases b <;> simp [LoV,HiV,NegFace,Neg,h]
  unfold Lo Hi
  rw [e]
  have h := rank_neg (LoV p)
  omega

theorem fits_neg_iff {n : Nat} {p : Face n} {x : Vertex n} :
    Fits (NegFace p) (Neg x) ↔ Fits p x := by
  constructor
  · intro h i b hi
    have hh := h i (!b) (by simp [NegFace,hi])
    cases b <;> cases e : x i <;> simp_all [Neg]
  · intro h i b hi
    have hh : p i = some (!b) := by
      cases e : p i with
      | none => simp [NegFace,e] at hi
      | some c => cases b <;> cases c <;> simp_all [NegFace]
    have hj := h i (!b) hh
    cases b <;> cases e : x i <;> simp_all [Neg]

theorem neg_relax {n : Nat} (p : Face n) (i : Fin n) :
    NegFace (Relax p i) = Relax (NegFace p) i := by
  funext j
  by_cases e : j = i <;> simp [NegFace,Relax,e]

theorem imp_reflect {n : Nat} {f : Vertex n → Prop} {p : Face n} :
    Imp (fun x => f (Neg x)) (NegFace p) ↔ Imp f p := by
  constructor
  · intro h x hx
    simpa [neg_neg] using h (Neg x) (fits_neg_iff.mpr hx)
  · intro h x hx
    have hh : Fits (NegFace p) (Neg (Neg x)) := by simpa [neg_neg] using hx
    exact h (Neg x) (fits_neg_iff.mp hh)

theorem prime_reflect {n : Nat} {f : Vertex n → Prop} {p : Face n} :
    Prime (fun x => f (Neg x)) (NegFace p) ↔ Prime f p := by
  constructor
  · intro h
    refine ⟨imp_reflect.mp h.1, ?_⟩
    intro i b hb hh
    have he : NegFace p i = some (!b) := by simp [NegFace,hb]
    apply h.2 i (!b) he
    rw [← neg_relax]
    exact imp_reflect.mpr hh
  · intro h
    refine ⟨imp_reflect.mpr h.1, ?_⟩
    intro i b hb hh
    have he : p i = some (!b) := by
      cases e : p i with
      | none => simp [NegFace,e] at hb
      | some c => cases b <;> cases c <;> simp_all [NegFace]
    apply h.2 i (!b) he
    rw [← neg_relax] at hh
    exact imp_reflect.mp hh

theorem refl_score {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (f : Vertex n → Prop) :
    Score qs (fun x => f (Neg x)) = Score qs f := by
  have inj (x y : Face n) (h : NegFace x = NegFace y) : x = y := by
    simpa only [neg_face_neg_face] using congrArg NegFace h
  apply Nat.le_antisymm
  · apply score_by_map_le qs hn hq NegFace _ (fun x _ y _ => inj x y)
    intro x hx
    have h : Prime (fun x => f (Neg x)) (NegFace (NegFace x)) := by
      simpa only [neg_face_neg_face] using hx
    exact prime_reflect.mp h
  · exact score_by_map_le qs hn hq NegFace
      (fun x hx => prime_reflect.mpr hx) (fun x _ y _ => inj x y)

theorem refl_sym {n : Nat} (u : Nat → Prop) :
    (fun x : Vertex n => Sym u (Neg x)) = Sym (fun k => u (n-k)) := by
  funext x
  unfold Sym
  have e : Rank (Neg x) = n - Rank x := by have := rank_neg x; omega
  simp [e]

theorem optimal_final_run {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop) (opt : SymOptimal qs u)
    (p : Face n) (hp : Prime (Sym u) p) (hH : Hi p = n) : n ≤ Lo p + 1 := by
  have refOpt : SymOptimal qs (fun k => u (n-k)) := by
    intro v
    rw [← refl_sym u, refl_score qs hn hq (Sym u)]
    exact opt v
  have hp' := (prime_reflect (f := Sym u) (p := p)).mpr hp
  rw [refl_sym u] at hp'
  have e : Lo (NegFace p) = 0 := by simp [lo_neg_face,hH]
  have h := optimal_initial_run qs hn hq _ refOpt (NegFace p) hp' e
  rw [hi_neg_face] at h
  omega

def Flip {n : Nat} (f : Vertex n → Prop) (z : Vertex n) : Vertex n → Prop :=
  fun x => (x = z ∧ ¬ f z) ∨ (x ≠ z ∧ f x)

/-- An all-dimension, unrestricted one-vertex comparison. A symmetric
profile globally maximizing the number of prime faces among symmetric profiles
is a local maximum among arbitrary Boolean functions under toggling one vertex. -/
theorem symmetric_optimum_one_flip {n : Nat} (qs : List (Face n)) (hn : qs.Nodup)
    (hq : ∀ q : Face n, q ∈ qs) (u : Nat → Prop) (opt : SymOptimal qs u)
    (z : Vertex n) : Score qs (Flip (Sym u) z) ≤ Score qs (Sym u) := by
  classical
  by_cases hz : u (Rank z)
  · have eq : Flip (Sym u) z = Drop (Sym u) z := by
      funext x
      simp [Flip,Drop,Sym,hz]
    rw [eq]
    apply drop_noninc qs hn hq
    intro p hp hb
    rcases hb with hl | hh
    · have t := optimal_initial_run qs hn hq u opt p hp hl
      omega
    · have t := optimal_final_run qs hn hq u opt p hp hh
      omega
  · have eq : Flip (Sym u) z = Add (Sym u) z := by
      funext x
      by_cases e : x = z <;> simp [Flip,Add,Sym,hz,e]
    rw [eq]
    exact add_noninc qs hn hq u z hz (optimal_neighbor qs hn hq u opt z hz)






end PrimeFlip

namespace PrimeFlip

def PrependFace {n : Nat} (b : Option Bool) (p : Face n) : Face (n+1) := Fin.cases b p

def AllFaces : (n : Nat) → List (Face n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 =>
    (AllFaces n).map (PrependFace none) ++
    ((AllFaces n).map (PrependFace (some false)) ++
    (AllFaces n).map (PrependFace (some true)))

theorem prepend_tail {n : Nat} (p : Face (n+1)) : PrependFace (p 0) (Tail p) = p := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [PrependFace,Tail]

theorem prepend_inj {n : Nat} (a : Option Bool) {p q : Face n}
    (h : PrependFace a p = PrependFace a q) : p = q := by
  funext j
  simpa [PrependFace] using congrArg (fun r : Face (n+1) => r j.succ) h

theorem different_prepend {n : Nat} {a b : Option Bool} (hn : a ≠ b) (p q : Face n) :
    PrependFace a p ≠ PrependFace b q := by
  intro h
  apply hn
  simpa [PrependFace] using congrArg (fun r : Face (n+1) => r 0) h

theorem all_faces_complete {n : Nat} (p : Face n) : p ∈ AllFaces n := by
  induction n with
  | zero =>
    have he : p = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    simp [AllFaces, he]
  | succ n ih =>
    have hp := ih (Tail p)
    have he := prepend_tail p
    cases e : p 0 with
    | none =>
      rw [AllFaces]
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨Tail p,hp,by simpa only [e] using he⟩
    | some b =>
      cases b
      · rw [AllFaces]
        apply List.mem_append_right
        apply List.mem_append_left
        apply List.mem_map.mpr
        exact ⟨Tail p,hp,by simpa only [e] using he⟩
      · rw [AllFaces]
        apply List.mem_append_right
        apply List.mem_append_right
        apply List.mem_map.mpr
        exact ⟨Tail p,hp,by simpa only [e] using he⟩

theorem all_faces_nodup (n : Nat) : (AllFaces n).Nodup := by
  induction n with
  | zero => simp [AllFaces]
  | succ n ih =>
    have hd (b : Option Bool) : ((AllFaces n).map (PrependFace b)).Nodup :=
      List.Pairwise.map _ (fun _ _ h e => h (prepend_inj b e)) ih
    have diff (a b : Option Bool) (hab : a ≠ b) (x : Face (n+1))
        (hx : x ∈ (AllFaces n).map (PrependFace a))
        (y : Face (n+1)) (hy : y ∈ (AllFaces n).map (PrependFace b)) : x ≠ y := by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
      exact different_prepend hab p q
    rw [AllFaces]
    apply List.nodup_append.mpr
    refine ⟨hd none, List.nodup_append.mpr ⟨hd (some false), hd (some true),
           diff _ _ (by decide)⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact diff _ _ (by decide) x hx y hy
    · exact diff _ _ (by decide) x hx y hy

theorem all_faces_card (n : Nat) : (AllFaces n).length = 3^n := by
  induction n with
  | zero => simp [AllFaces]
  | succ n ih =>
    simp only [AllFaces,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

noncomputable def PrimeCount {n : Nat} (f : Vertex n → Prop) : Nat := Score (AllFaces n) f

theorem primeCount_le_all {n : Nat} (f : Vertex n → Prop) : PrimeCount f ≤ (AllFaces n).length := by
  exact List.length_filter_le _ _

/-- Every attained nonnegative score in a bounded nonempty search space
admits an attained maximum; no computational witness is assumed. -/
theorem attained_max (P : Nat → Prop) (m : Nat) (hm : ∀ k, P k → k ≤ m)
    (he : ∃ k, P k) : ∃ k, P k ∧ ∀ l, P l → l ≤ k := by
  classical
  induction m with
  | zero =>
    obtain ⟨k,hk⟩ := he
    have e : k = 0 := by have := hm k hk; omega
    exact ⟨k,hk,fun k' hk' => by have := hm k' hk'; omega⟩
  | succ m ih =>
    by_cases hb : P (m+1)
    · exact ⟨m+1,hb,hm⟩
    · apply ih
      intro k hk
      have h := hm k hk
      by_cases e : k = m+1
      · exact False.elim (hb (e ▸ hk))
      · omega

theorem symmetric_maximum_attained (n : Nat) : ∃ u, SymOptimal (AllFaces n) u := by
  let P : Nat → Prop := fun k => ∃ u : Nat → Prop, PrimeCount (n := n) (Sym u) = k
  have h : ∀ k, P k → k ≤ (AllFaces n).length := by
    rintro k ⟨u,rfl⟩
    exact primeCount_le_all (Sym u)
  have he : ∃ k, P k := ⟨PrimeCount (n := n) (Sym fun _ => False), fun _ => False, rfl⟩
  obtain ⟨k,⟨u,hu⟩,hm⟩ := attained_max P _ h he
  refine ⟨u, ?_⟩
  intro v
  change PrimeCount (n := n) (Sym v) ≤ PrimeCount (n := n) (Sym u)
  rw [hu]
  exact hm _ ⟨v,rfl⟩

/-- For the full Boolean n-cube, any symmetric optimizer is a local maximum
among all Boolean truth sets for every possible single-vertex edit. -/
theorem primeCount_symmetric_optimum_one_flip {n : Nat} (u : Nat → Prop)
    (opt : ∀ v : Nat → Prop, PrimeCount (n := n) (Sym v) ≤ PrimeCount (n := n) (Sym u))
    (z : Vertex n) : PrimeCount (Flip (Sym u) z) ≤ PrimeCount (n := n) (Sym u) :=
  symmetric_optimum_one_flip (AllFaces n) (all_faces_nodup n) all_faces_complete u opt z







end PrimeFlip

/-!
Exact adapter from the public `Assignment n` and `primeCount` definitions.
The supporting symmetric-run and single-vertex injection lemmas are in
PrimeFlip above. Earlier rank-run counting in personal #278 and bulk diamond
symmetrization in personal #321 are acknowledged as distinct prior stages.
-/
namespace PrimeFlipOMA
open Finset
open OMA.S_oeis_a109385
open PrimeFlip

noncomputable def AsSet {n : Nat} (x : Vertex n) : Assignment n :=
  univ.filter (fun i => x i = true)

def AsVertex {n : Nat} (s : Assignment n) : Vertex n := fun i => decide (i ∈ s)

theorem mem_asSet {n : Nat} (x : Vertex n) (i : Fin n) :
    i ∈ AsSet x ↔ x i = true := by simp [AsSet]

theorem set_vertex {n : Nat} (x : Vertex n) : AsVertex (AsSet x) = x := by
  funext i
  cases he : x i <;> simp [AsVertex, mem_asSet, he]

theorem vertex_set {n : Nat} (s : Assignment n) : AsSet (AsVertex s) = s := by
  ext i
  simp [mem_asSet, AsVertex]

theorem card_asSet {n : Nat} (x : Vertex n) : (AsSet x).card = Rank x := by
  classical
  have h := (List.nodup_finRange n).card_eq_countP (P := fun i : Fin n => x i = true)
  have hb : (fun i : Fin n => decide (x i = true)) = x := by
    funext i
    cases hi : x i <;> simp
  unfold Rank
  rw [List.ofFn_eq_map, List.countP_map]
  change (AsSet x).card = (List.finRange n).countP x
  simpa only [List.toFinset_finRange, AsSet, hb] using h

def Truth {n : Nat} (f : TruthSet n) : Vertex n → Prop := fun x => AsSet x ∈ f

noncomputable def Lower {n : Nat} (p : Face n) : Assignment n := AsSet (LoV p)
noncomputable def Upper {n : Nat} (p : Face n) : Assignment n := AsSet (HiV p)

def FaceOf {n : Nat} (l h : Assignment n) : Face n :=
  fun i => if i ∈ l then some true else if i ∈ h then none else some false

theorem mem_lower {n : Nat} (p : Face n) (i : Fin n) : i ∈ Lower p ↔ p i = some true := by
  simp [Lower,mem_asSet,LoV]

theorem mem_upper {n : Nat} (p : Face n) (i : Fin n) : i ∈ Upper p ↔ p i ≠ some false := by
  simp [Upper,mem_asSet,HiV]

theorem lower_subset {n : Nat} (p : Face n) : Lower p ⊆ Upper p := by
  intro i hi
  have h := (mem_lower p i).mp hi
  apply (mem_upper p i).mpr
  simp [h]

theorem low_FaceOf {n : Nat} (l h : Assignment n) : Lower (FaceOf l h) = l := by
  ext i
  by_cases hl : i ∈ l <;> by_cases hh : i ∈ h <;> simp [FaceOf,mem_lower,hl,hh]

theorem up_FaceOf {n : Nat} {l h : Assignment n} (hs : l ⊆ h) : Upper (FaceOf l h) = h := by
  ext i
  by_cases hl : i ∈ l
  · simp [FaceOf,mem_upper,hl,hs hl]
  · by_cases hh : i ∈ h <;> simp [FaceOf,mem_upper,hl,hh]

theorem face_low_up {n : Nat} (p : Face n) : FaceOf (Lower p) (Upper p) = p := by
  funext i
  cases hp : p i with
  | none => simp [FaceOf,mem_lower,mem_upper,hp]
  | some b => cases b <;> simp [FaceOf,mem_lower,mem_upper,hp]

theorem fit_interval {n : Nat} (p : Face n) (x : Vertex n) :
    Fits p x ↔ Lower p ⊆ AsSet x ∧ AsSet x ⊆ Upper p := by
  constructor
  · intro hp
    refine ⟨?_,?_⟩
    · intro i hi
      exact (mem_asSet x i).mpr (hp i true ((mem_lower p i).mp hi))
    · intro i hi
      apply (mem_upper p i).mpr
      intro h
      have e := hp i false h
      have e' := (mem_asSet x i).mp hi
      rw [e] at e'
      cases e'
  · rintro ⟨hL,hH⟩ i b hp
    cases b
    · cases h : x i
      · rfl
      · have he := hH ((mem_asSet x i).mpr h)
        exact False.elim ((mem_upper p i).mp he hp)
    · exact (mem_asSet x i).mp (hL ((mem_lower p i).mpr hp))

theorem implicant_interval {n : Nat} (f : TruthSet n) (l h : Assignment n) :
    implicant f l h = true ↔ l ⊆ h ∧ ∀ x, l ⊆ x → x ⊆ h → x ∈ f := by
  simp only [implicant, decide_eq_true_eq, Finset.mem_powerset]
  exact ⟨fun ⟨hl,hh⟩ => ⟨hl,fun x xl xh => hh x xh xl⟩,
         fun ⟨hl,hh⟩ => ⟨hl,fun x xh xl => hh x xl xh⟩⟩

theorem imp_iff {n : Nat} (f : TruthSet n) (p : Face n) :
    Imp (Truth f) p ↔ implicant f (Lower p) (Upper p) = true := by
  constructor
  · intro h
    apply (implicant_interval f _ _).mpr
    refine ⟨lower_subset p, ?_⟩
    intro x xl xh
    have hh : Fits p (AsVertex x) := (fit_interval p _).mpr
      ⟨by simpa only [vertex_set] using xl, by simpa only [vertex_set] using xh⟩
    simpa only [Truth,vertex_set] using h (AsVertex x) hh
  · intro h x hx
    obtain ⟨xl,xh⟩ := (fit_interval p x).mp hx
    exact ((implicant_interval f _ _).mp h).2 _ xl xh

theorem lower_relax_true {n : Nat} (p : Face n) (i : Fin n) :
    Lower (Relax p i) = (Lower p).erase i := by
  ext j
  by_cases he : j = i
  · simp [mem_lower, Finset.mem_erase, Relax, he]
  · simp [mem_lower, Finset.mem_erase, Relax, he]

theorem upper_relax_false {n : Nat} (p : Face n) (i : Fin n) :
    Upper (Relax p i) = insert i (Upper p) := by
  ext j
  by_cases he : j = i <;> simp [mem_upper, Finset.mem_insert, Relax,he]

theorem upper_relax_true {n : Nat} (p : Face n) (i : Fin n) (h : p i = some true) :
    Upper (Relax p i) = Upper p := by
  ext j
  by_cases he : j = i
  · subst j; simp [mem_upper, Relax,h]
  · simp [mem_upper,Relax,he]

theorem lower_relax_false {n : Nat} (p : Face n) (i : Fin n) (h : p i = some false) :
    Lower (Relax p i) = Lower p := by
  ext j
  by_cases he : j = i
  · subst j; simp [mem_lower,Relax,h]
  · simp [mem_lower,Relax,he]

def PrimeInterval {n : Nat} (f : TruthSet n) (l h : Assignment n) : Prop :=
  l ⊆ h ∧ implicant f l h = true ∧
    (∀ i ∈ l, implicant f (l.erase i) h = false) ∧
    (∀ i ∈ Finset.univ \ h, implicant f l (insert i h) = false)

theorem prime_face_iff {n : Nat} (f : TruthSet n) (p : Face n) :
    Prime (Truth f) p ↔ PrimeInterval f (Lower p) (Upper p) := by
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨lower_subset p,(imp_iff f p).mp h,?_,?_⟩
    · intro i hi
      have he := (mem_lower p i).mp hi
      apply Bool.eq_false_iff.mpr
      intro hv
      apply ht i true he
      apply (imp_iff f (Relax p i)).mpr
      simpa only [lower_relax_true, upper_relax_true p i he] using hv
    · intro i hi
      have he : p i = some false := by
        apply Classical.byContradiction
        intro e
        exact (Finset.mem_sdiff.mp hi).2 ((mem_upper p i).mpr e)
      apply Bool.eq_false_iff.mpr
      intro hv
      apply ht i false he
      apply (imp_iff f (Relax p i)).mpr
      simpa only [lower_relax_false p i he, upper_relax_false] using hv
  · rintro ⟨_,h,hL,hH⟩
    refine ⟨(imp_iff f p).mpr h,?_⟩
    intro i b hi hv
    have ht := (imp_iff f (Relax p i)).mp hv
    cases b
    · have he := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,fun he => (mem_upper p i).mp he hi⟩
      rw [lower_relax_false p i hi,upper_relax_false,hH i he] at ht
      cases ht
    · have he := (mem_lower p i).mpr hi
      rw [lower_relax_true,upper_relax_true p i hi,hL i he] at ht
      cases ht

theorem official_count_as_pairs {n : Nat} (f : TruthSet n) :
    primeCount f = (by
      classical
      exact ((Finset.univ : Finset (Assignment n × Assignment n)).filter
        (fun z => PrimeInterval f z.1 z.2)).card) := by
  classical
  have all : assignments n = (Finset.univ : Finset (Assignment n)) := by
    ext x
    simp [assignments]
  unfold primeCount
  rw [all]
  have c := OMA.R_oeis_a109385_R1.card_pairs_by_second (Finset.univ : Finset (Assignment n))
    (PrimeInterval f)
  simp only [Finset.mem_univ, true_and] at c
  rw [c]
  apply Finset.sum_congr rfl
  intro hi _
  congr 1
  ext lo
  simp [PrimeInterval]

theorem official_count_eq {n : Nat} (f : TruthSet n) :
    primeCount f = PrimeCount (Truth f) := by
  classical
  rw [official_count_as_pairs]
  let t := PList (AllFaces n) (Truth f)
  have nd : t.Nodup := List.Pairwise.filter _ (all_faces_nodup n)
  have hcard : t.toFinset.card = PrimeCount (Truth f) := List.toFinset_card_of_nodup nd
  rw [← hcard]
  symm
  apply Finset.card_nbij' (fun p => (Lower p, Upper p)) (fun r => FaceOf r.1 r.2)
  · intro p hp
    have hh : Prime (Truth f) p := (mem_plist.mp (List.mem_toFinset.mp hp)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(prime_face_iff f p).mp hh⟩
  · intro r hr
    have he := (Finset.mem_filter.mp hr).2
    apply List.mem_toFinset.mpr
    apply mem_plist.mpr
    refine ⟨all_faces_complete _,(prime_face_iff f (FaceOf r.1 r.2)).mpr ?_⟩
    simpa only [low_FaceOf,up_FaceOf he.1] using he
  · intro p _
    exact face_low_up p
  · intro r hr
    have he := (Finset.mem_filter.mp hr).2
    exact Prod.ext (low_FaceOf _ _) (up_FaceOf he.1)

theorem symmetric_equiv {n : Nat} (f : TruthSet n) :
    symmetric f = true ↔ ∀ (x y : Assignment n), x.card = y.card → (x ∈ f ↔ y ∈ f) := by
  have all : assignments n = (Finset.univ : Finset (Assignment n)) := by
    ext x; simp [assignments]
  simp [symmetric,all]

noncomputable def FromProfile (n : Nat) (u : Nat → Prop) : TruthSet n := by
  classical
  exact Finset.univ.filter (fun s : Assignment n => u s.card)

theorem fromProfile_truth (n : Nat) (u : Nat → Prop) : Truth (FromProfile n u) = Sym u := by
  classical
  funext x
  simp [Truth,PrimeFlip.Sym,FromProfile,card_asSet]

theorem fromProfile_symmetric (n : Nat) (u : Nat → Prop) : symmetric (FromProfile n u) = true := by
  classical
  apply (symmetric_equiv _).mpr
  intro x y he
  simp [FromProfile,he]

theorem symmetric_profile {n : Nat} (f : TruthSet n) (hf : symmetric f = true) :
    ∃ u : Nat → Prop, Truth f = Sym u := by
  refine ⟨fun k => ∃ s : Assignment n, s.card = k ∧ s ∈ f, ?_⟩
  funext x
  apply propext
  constructor
  · exact fun h => ⟨AsSet x, card_asSet x, h⟩
  · rintro ⟨s,hs,hsf⟩
    apply ((symmetric_equiv f).mp hf s (AsSet x) ?_).mp hsf
    exact hs.trans (card_asSet x).symm

theorem official_bound_one_edit {n : Nat} (f g : TruthSet n) (z : Assignment n)
    (hg : symmetric g = true)
    (hop : primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount)
    (he : ∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g)) : primeCount f ≤ primeCount g := by
  classical
  obtain ⟨u,hu⟩ := symmetric_profile g hg
  have hx (v : Nat → Prop) : PrimeCount (n := n) (Sym v) ≤ PrimeCount (n := n) (Sym u) := by
    rw [← fromProfile_truth n v, ← hu, ← official_count_eq (FromProfile n v), ← official_count_eq g, hop]
    apply Finset.le_sup (f := primeCount)
    exact Finset.mem_filter.mpr ⟨OMA.R_oeis_a109385_R1.in_functions (FromProfile n v),
      fromProfile_symmetric n v⟩
  by_cases hz : z ∈ f ↔ z ∈ g
  · have e : f = g := by
      ext s
      by_cases sZ : s = z
      · simpa [sZ] using hz
      · exact he s sZ
    exact Nat.le_of_eq (congrArg primeCount e)
  · have hflip : z ∈ f ↔ z ∉ g := by tauto
    have eq : Truth f = Flip (Sym u) (AsVertex z) := by
      rw [← hu]
      funext x
      apply propext
      by_cases e : AsSet x = z
      · have e' : x = AsVertex z := by rw [← e,set_vertex]
        simpa [Flip,Truth,e',vertex_set] using hflip
      · have e' : x ≠ AsVertex z := by
          intro hh
          exact e (by rw [hh, vertex_set])
        simpa [Truth,Flip,e'] using he (AsSet x) e
    rw [official_count_eq f,official_count_eq g,eq,hu]
    exact primeCount_symmetric_optimum_one_flip u hx (AsVertex z)

end PrimeFlipOMA


theorem OMA.solution : OMA.R_oeis_a109385_R1_H2_R1_H2_R1.H1 := by
  intro n f g z hs hop ht
  rw [← hop]
  exact PrimeFlipOMA.official_bound_one_edit f g z hs hop ht
