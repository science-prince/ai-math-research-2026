import Std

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

#print axioms unique_parent_containing_vertex
#print axioms add_new_prime_fits
#print axioms new_prime_on_drop
#print axioms old_prime_on_add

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

#print axioms rank_put
#print axioms rank_achieved
#print axioms prime_sym_iff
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

#print axioms score_by_map_le
#print axioms score_by_map_lt
#print axioms blend_inj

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

#print axioms width_free_pair
#print axioms lower_or_upper_of_new_drop
#print axioms drop_noninc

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

#print axioms new_add_free_bits_equal
#print axioms new_add_old_facet
#print axioms add_noninc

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

#print axioms optimal_neighbor
#print axioms optimal_initial_run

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

#print axioms rank_neg
#print axioms prime_reflect
#print axioms optimal_final_run
#print axioms symmetric_optimum_one_flip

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

#print axioms all_faces_complete
#print axioms all_faces_nodup
#print axioms all_faces_card
#print axioms symmetric_maximum_attained
#print axioms primeCount_symmetric_optimum_one_flip

end PrimeFlip
namespace PrimeFlip

def DropTwo {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) : Vertex n → Prop :=
  fun z => z ≠ x ∧ z ≠ y ∧ f z

theorem drop_two_fits_none {n : Nat} {f : Vertex n → Prop} {x y : Vertex n} {q : Face n}
    (h : Imp (DropTwo f x y) q) : ¬ Fits q x ∧ ¬ Fits q y ∧ Imp f q := by
  exact ⟨fun hx => (h x hx).1 rfl,fun hy => (h y hy).2.1 rfl,fun z hz => (h z hz).2.2⟩

theorem drop_two_old_parent_lost {n : Nat} {f : Vertex n → Prop} {x y : Vertex n} {q : Face n}
    (h : Prime (DropTwo f x y) q) {i : Fin n} {b : Bool} (hb : q i = some b)
    (hi : Imp f (Relax q i)) : Fits (Relax q i) x ∨ Fits (Relax q i) y := by
  apply Classical.byContradiction
  intro no
  apply h.2 i b hb
  intro z hz
  exact ⟨fun e => no (Or.inl (e ▸ hz)),fun e => no (Or.inr (e ▸ hz)),hi z hz⟩

theorem two_lost_parents_opposite {n : Nat} {f : Vertex n → Prop} {x y : Vertex n} {q : Face n}
    (h : Prime (DropTwo f x y) q) {i j : Fin n} {b c : Bool} (hij : i ≠ j)
    (hb : q i = some b) (hc : q j = some c)
    (hi : Imp f (Relax q i)) (hj : Imp f (Relax q j)) :
    (Fits (Relax q i) x ∧ Fits (Relax q j) y) ∨ (Fits (Relax q i) y ∧ Fits (Relax q j) x) := by
  obtain ⟨hx,hy,_⟩ := drop_two_fits_none h.1
  rcases drop_two_old_parent_lost h hb hi with ha | ha
  · rcases drop_two_old_parent_lost h hc hj with hh | hh
    · exact False.elim (hij (unique_parent_containing_vertex hx ha hh))
    · exact Or.inl ⟨ha,hh⟩
  · rcases drop_two_old_parent_lost h hc hj with hh | hh
    · exact Or.inr ⟨ha,hh⟩
    · exact False.elim (hij (unique_parent_containing_vertex hy ha hh))

theorem drop_two_no_three_parents {n : Nat} {f : Vertex n → Prop} {x y : Vertex n} {q : Face n}
    (h : Prime (DropTwo f x y) q) {i j k : Fin n} {a b c : Bool}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : q i = some a) (hb : q j = some b) (hc : q k = some c)
    (hi : Imp f (Relax q i)) (hj : Imp f (Relax q j)) (hk : Imp f (Relax q k)) : False := by
  obtain ⟨hx,hy,_⟩ := drop_two_fits_none h.1
  rcases two_lost_parents_opposite h hij ha hb hi hj with ⟨hix,hjy⟩ | ⟨hiy,hjx⟩
  · rcases drop_two_old_parent_lost h hc hk with h1 | h2
    · exact hik (unique_parent_containing_vertex hx hix h1)
    · exact hjk (unique_parent_containing_vertex hy hjy h2)
  · rcases drop_two_old_parent_lost h hc hk with h1 | h2
    · exact hjk (unique_parent_containing_vertex hx hjx h1)
    · exact hik (unique_parent_containing_vertex hy hiy h2)

/-- Recover a jointly generated face from one selected parent if the
released positive coordinate is forced by a singleton difference of the
two deleted vertices. The other side is recovered by the parent itself. -/
theorem singleton_release_injection {n : Nat} {x y : Vertex n} {q r : Face n}
    {i j : Fin n}
    (hids : ∀ a b, x a = true → y a = false → x b = true → y b = false → a = b)
    (hix : x i = true) (hiy : y i = false) (hjx : x j = true) (hjy : y j = false)
    (hq : q i = some true) (hr : r j = some true)
    (h : Relax q i = Relax r j) : q = r := by
  have e := hids i j hix hiy hjx hjy
  subst j
  calc
    q = Facet (Relax q i) i true := (refix hq).symm
    _ = Facet (Relax r i) i true := congrArg (fun f => Facet f i true) h
    _ = r := refix hr

#print axioms two_lost_parents_opposite
#print axioms drop_two_no_three_parents
#print axioms singleton_release_injection

end PrimeFlip

namespace PrimeFlipTwoArithmetic

def Loss (d c : Nat) : Nat := c * (d-1)

/-- On the equal-rank pair of insertions, the bound from (at most) one
joint square and duplicated losses is covered by the two single-loss
margins, accounting for any canceled single-edit edges. -/
theorem equal_rank_payback (l u a b da db : Nat)
    (hactive : 0 < l+u) (hnosingle : l+u ≠ 1)
    (ha : 0 < l → 1 ≤ a) (hb : 0 < u → 1 ≤ b)
    (hla : da ≤ a) (hub : db ≤ b)
    (hzl : l = 0 → da = 0) (hzu : u = 0 → db = 0)
    (h1l : l = 1 → da = 1) (h1u : u = 1 → db = 1) :
    da + db + (if 0 < l ∧ 0 < u then 1 else 0) ≤
      2*(Loss l a + Loss u b) +
      (if l = 1 ∧ 0 < u then 2 else 0) + (if u = 1 ∧ 0 < l then 2 else 0) := by
  have mono (d c : Nat) (hd : 2 ≤ d) : c ≤ Loss d c := by
    simpa [Loss] using Nat.mul_le_mul_left c (show 1 ≤ d-1 by omega)
  by_cases hlz : l = 0
  · subst l
    have hu2 : 2 ≤ u := by omega
    have huz : u ≠ 0 := by omega
    have h1 : u ≠ 1 := by omega
    have hm := mono u b hu2
    simp [Loss, hzl rfl, h1] at hm ⊢
    omega
  · by_cases huz : u = 0
    · subst u
      have hl2 : 2 ≤ l := by omega
      have h1 : l ≠ 1 := by omega
      have hm := mono l a hl2
      simp [Loss, hzu rfl, h1] at hm ⊢
      omega
    · have hl : 0 < l := by omega
      have hu : 0 < u := by omega
      have hda := ha hl
      have hdb := hb hu
      by_cases he : l = 1 <;> by_cases hf : u = 1
      · simp [he,hf,h1l he,h1u hf,Loss]
      · have hm := mono u b (by omega)
        simp [he,hf,h1l he,Loss,hu] at hm ⊢
        omega
      · have hm := mono l a (by omega)
        simp [he,hf,h1u hf,Loss,hl] at hm ⊢
        omega
      · have hm := mono l a (by omega)
        have hn := mono u b (by omega)
        simp [he,hf,hl,hu]
        omega

/-- The unique internally unlocked D-face for two nested distinct-rank
insertions adds one cube and duplicates D(D-1) losses. Subsumed directional
primes and the two inward single losses pay for it. -/
theorem distinct_rank_payback (d a b : Nat) (h : 2 ≤ d) (ha : d ≤ a) (hb : d ≤ b) :
    1 + d*(d-1) ≤ 2*d + a*(d-2) + b*(d-2) := by
  have h1 := Nat.mul_le_mul_right (d-2) ha
  have h2 := Nat.mul_le_mul_right (d-2) hb
  have h3 := Nat.mul_le_mul_left d (show 1 ≤ d-1 by omega)
  have e : d*(d-1) = d*(d-2) + d := by
    calc
      d*(d-1) = d*((d-2)+1) := congrArg (fun x => d*x) (by omega)
      _ = d*(d-2)+d := by simp [Nat.mul_add]
  simp only [Nat.mul_one] at h3
  omega

theorem sparse_lower_pair_charges (i j m : Nat) (h : i+j ≤ m) (m3 : m ≤ 3) : i*j ≤ m := by
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i = 1
    · simpa [h1] using (show j ≤ m by omega)
    · have j1 : j ≤ 1 := by omega
      have hh := Nat.mul_le_mul_left i j1
      simp only [Nat.mul_one] at hh
      omega

theorem mixed_payback (d m c gain : Nat) (hm : m ≤ c) (hg : gain ≤ m*(d-1)) :
    gain ≤ c*(d-1) := Nat.le_trans hg (Nat.mul_le_mul_right _ hm)

#print axioms equal_rank_payback
#print axioms distinct_rank_payback
#print axioms sparse_lower_pair_charges
#print axioms mixed_payback

end PrimeFlipTwoArithmetic
namespace PrimeFlip

def AddTwo {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) : Vertex n → Prop :=
  fun z => z = x ∨ z = y ∨ f z

def Twist {n : Nat} (x : Vertex n) (i j : Fin n) : Vertex n :=
  Put (Put x i (x j)) j (x i)

theorem twist_left {n : Nat} (x : Vertex n) {i j : Fin n} (h : i ≠ j) :
    Twist x i j i = x j := by simp [Twist,Put,h]

theorem twist_right {n : Nat} (x : Vertex n) (i j : Fin n) :
    Twist x i j j = x i := by simp [Twist,Put]

theorem twist_else {n : Nat} (x : Vertex n) {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    Twist x i j k = x k := by simp [Twist,Put,hi,hj]

theorem twist_rank {n : Nat} (x : Vertex n) {i j : Fin n} (hne : i ≠ j) :
    Rank (Twist x i j) = Rank x := by
  have h1 := rank_put x i (x j)
  have h2 := rank_put (Put x i (x j)) j (x i)
  have hj : Put x i (x j) j = x j := by simp [Put,Ne.symm hne]
  rw [hj] at h2
  unfold Twist
  omega

theorem twist_fits {n : Nat} {p : Face n} {x : Vertex n} {i j : Fin n}
    (hi : p i = none) (hj : p j = none) (h : Fits p x) : Fits p (Twist x i j) :=
  put_fits_free j (x i) hj (put_fits_free i (x j) hi h)

theorem twist_ne {n : Nat} {x : Vertex n} {i j : Fin n} (h : x i ≠ x j) :
    Twist x i j ≠ x := by
  intro he
  have hij : i ≠ j := fun e => h (congrArg x e)
  exact h ((congrArg (fun v => v i) he).symm.trans (twist_left x hij))

theorem different_fit_needs_free {n : Nat} {p : Face n} {x y : Vertex n}
    (hx : Fits p x) (hy : Fits p y) (hne : x ≠ y) : ∃ i, p i = none ∧ x i ≠ y i := by
  classical
  apply Classical.byContradiction
  intro hh
  apply hne
  funext i
  cases h : p i with
  | none =>
    apply Classical.byContradiction
    exact fun he => hh ⟨i,h,he⟩
  | some b =>
    exact (hx i b h).trans (hy i b h).symm

theorem determined_by_endpoints {n : Nat} {p q : Face n} (hL : LoV p = LoV q) (hH : HiV p = HiV q) :
    p = q := by
  funext i
  have hl := congrArg (fun f : Vertex n => f i) hL
  have hh := congrArg (fun f : Vertex n => f i) hH
  cases hp : p i with
  | none =>
    cases hq : q i with
    | none => rfl
    | some b => cases b <;> simp [LoV,HiV,hp,hq] at hl hh ⊢
  | some b =>
    cases hq : q i with
    | none => cases b <;> simp [LoV,HiV,hp,hq] at hl hh ⊢
    | some c => cases b <;> cases c <;> simp [LoV,HiV,hp,hq] at hl hh ⊢

theorem joint_add_distinct_ranks {n : Nat} {u : Nat → Prop} {p : Face n} {x y : Vertex n}
    (nx : ¬ u (Rank x)) (ny : ¬ u (Rank y)) (rxy : Rank x < Rank y)
    (hx : Fits p x) (hy : Fits p y) (hp : Imp (AddTwo (Sym u) x y) p) :
    LoV p = x ∧ HiV p = y := by
  have freeX (i j : Fin n) (hi : p i = none) (hj : p j = none) : x i = x j := by
    apply Classical.byContradiction
    intro he
    have hn : i ≠ j := fun hh => he (congrArg x hh)
    have hR := twist_rank x hn
    rcases hp _ (twist_fits hi hj hx) with h | h | h
    · exact twist_ne he h
    · rw [h] at hR; omega
    · apply nx; simpa [Sym,hR] using h
  have freeY (i j : Fin n) (hi : p i = none) (hj : p j = none) : y i = y j := by
    apply Classical.byContradiction
    intro he
    have hn : i ≠ j := fun hh => he (congrArg y hh)
    have hR := twist_rank y hn
    rcases hp _ (twist_fits hi hj hy) with h | h | h
    · rw [h] at hR; omega
    · exact twist_ne he h
    · apply ny; simpa [Sym,hR] using h
  have neq : x ≠ y := by intro e; rw [e] at rxy; omega
  obtain ⟨i,hi,hd⟩ := different_fit_needs_free hx hy neq
  cases ex : x i <;> cases ey : y i
  · exact False.elim (hd (ex.trans ey.symm))
  · exact ⟨(free_value_lo hx (fun j hj => (freeX j i hj hi).trans ex)).symm,
           (free_value_hi hy (fun j hj => (freeY j i hj hi).trans ey)).symm⟩
  · have hrx : Rank x = Hi p := congrArg Rank (free_value_hi hx (fun j hj => (freeX j i hj hi).trans ex))
    have hry : Rank y = Lo p := congrArg Rank (free_value_lo hy (fun j hj => (freeY j i hj hi).trans ey))
    have h := lo_le_hi p
    omega
  · exact False.elim (hd (ex.trans ey.symm))

theorem joint_add_distinct_ranks_unique {n : Nat} {u : Nat → Prop} {p q : Face n} {x y : Vertex n}
    (nx : ¬ u (Rank x)) (ny : ¬ u (Rank y)) (rxy : Rank x < Rank y)
    (hx : Fits p x) (hy : Fits p y) (hp : Imp (AddTwo (Sym u) x y) p)
    (hx' : Fits q x) (hy' : Fits q y) (hq : Imp (AddTwo (Sym u) x y) q) : p = q := by
  obtain ⟨hpl,hph⟩ := joint_add_distinct_ranks nx ny rxy hx hy hp
  obtain ⟨hql,hqh⟩ := joint_add_distinct_ranks nx ny rxy hx' hy' hq
  exact determined_by_endpoints (hpl.trans hql.symm) (hph.trans hqh.symm)

theorem joint_add_same_rank_square {n : Nat} {u : Nat → Prop} {p : Face n} {x y : Vertex n}
    (nx : ¬ u (Rank x)) (rne : x ≠ y) (rxy : Rank x = Rank y)
    (hx : Fits p x) (hy : Fits p y) (hp : Imp (AddTwo (Sym u) x y) p) :
    ∃ i j, i ≠ j ∧ p i = none ∧ p j = none ∧ x i ≠ x j ∧ y = Twist x i j ∧
      ∀ k, p k = none → k = i ∨ k = j := by
  obtain ⟨i,hi,_⟩ := different_fit_needs_free hx hy rne
  have opp : ∃ j : Fin n, p j = none ∧ x i ≠ x j := by
    apply Classical.byContradiction
    intro no
    have hall (j : Fin n) (hj : p j = none) : x j = x i := by
      apply Classical.byContradiction
      intro hh
      exact no ⟨j,hj,Ne.symm hh⟩
    cases e : x i
    · have ex : x = LoV p := free_value_lo hx (fun j hj => (hall j hj).trans e)
      have ey : y = LoV p := rank_at_low hy (rxy.symm.trans (congrArg Rank ex))
      exact rne (ex.trans ey.symm)
    · have ex : x = HiV p := free_value_hi hx (fun j hj => (hall j hj).trans e)
      have ey : y = HiV p := rank_at_high hy (rxy.symm.trans (congrArg Rank ex))
      exact rne (ex.trans ey.symm)
  obtain ⟨j,hj,ho⟩ := opp
  have paired (a b : Fin n) (ha : p a = none) (hb : p b = none) (he : x a ≠ x b) :
      Twist x a b = y := by
    have hn : a ≠ b := fun nh => he (congrArg x nh)
    rcases hp _ (twist_fits ha hb hx) with h | h | h
    · exact False.elim (twist_ne he h)
    · exact h
    · exact False.elim (nx (by simpa [Sym,twist_rank x hn] using h))
  have eq := paired i j hi hj ho
  have hne : i ≠ j := fun e => ho (congrArg x e)
  refine ⟨i,j,hne,hi,hj,ho,eq.symm,?_⟩
  intro k hk
  by_cases ei : k = i
  · exact Or.inl ei
  · by_cases ej : k = j
    · exact Or.inr ej
    · by_cases ef : x k = x i
      · have hkj : x k ≠ x j := fun ee => ho (ef.symm.trans ee)
        have h2 := paired k j hk hj hkj
        have hR := congrArg (fun v : Vertex n => v i) (h2.trans eq.symm)
        rw [twist_else x (Ne.symm ei) hne,twist_left x hne] at hR
        exact False.elim (ho hR)
      · have h2 := paired i k hi hk (Ne.symm ef)
        have hR := congrArg (fun v : Vertex n => v j) (h2.trans eq.symm)
        rw [twist_else x (Ne.symm hne) (Ne.symm ej),twist_right x i j] at hR
        exact False.elim (ho hR.symm)

theorem joint_add_same_rank_free_iff {n : Nat} {u : Nat → Prop} {p : Face n} {x y : Vertex n}
    (nx : ¬u (Rank x)) (rne : x ≠ y) (rxy : Rank x = Rank y)
    (hx : Fits p x) (hy : Fits p y) (hp : Imp (AddTwo (Sym u) x y) p) (i : Fin n) :
    p i = none ↔ x i ≠ y i := by
  constructor
  · intro he
    obtain ⟨a,b,hn,_,_,hnx,hyx,hs⟩ := joint_add_same_rank_square nx rne rxy hx hy hp
    rcases hs i he with rfl | rfl
    · simpa [hyx,twist_left x hn] using hnx
    · simpa [hyx,twist_right] using Ne.symm hnx
  · intro he
    cases hh : p i with
    | none => rfl
    | some b => exact False.elim (he ((hx i b hh).trans (hy i b hh).symm))

theorem joint_add_same_rank_unique {n : Nat} {u : Nat → Prop} {p q : Face n} {x y : Vertex n}
    (nx : ¬u (Rank x)) (rne : x ≠ y) (rxy : Rank x = Rank y)
    (hx : Fits p x) (hy : Fits p y) (hp : Imp (AddTwo (Sym u) x y) p)
    (hx' : Fits q x) (hy' : Fits q y) (hq : Imp (AddTwo (Sym u) x y) q) : p = q := by
  funext i
  have f1 := joint_add_same_rank_free_iff nx rne rxy hx hy hp i
  have f2 := joint_add_same_rank_free_iff nx rne rxy hx' hy' hq i
  cases e1 : p i with
  | none => exact (f2.mpr (f1.mp e1)).symm
  | some b =>
    cases e2 : q i with
    | none =>
      have hc : p i = none := f1.mpr (f2.mp e2)
      simp [e1] at hc
    | some c => exact congrArg some ((hx i b e1).symm.trans (hx' i c e2))

#print axioms twist_rank
#print axioms joint_add_distinct_ranks_unique
#print axioms joint_add_same_rank_square
#print axioms joint_add_same_rank_unique

end PrimeFlip
namespace PrimeFlip

theorem rank_two_true {n : Nat} {v : Vertex n} {i j : Fin n} (hne : i ≠ j)
    (hi : v i = true) (hj : v j = true)
    (hother : ∀ k, v k = true → k = i ∨ k = j) : Rank v = 2 := by
  let z : Vertex n := fun _ => false
  let a := Put z i true
  let b := Put a j true
  have h0 : Rank z = 0 := rank_all_zero n
  have ha : Rank a = 1 := by
    have h := rank_put z i true
    simpa [a,z,Bit,h0] using h
  have hh : a j = false := by simp [a,Put,Ne.symm hne,z]
  have hb : Rank b = 2 := by
    simpa [b,hh,Bit,ha] using rank_put a j true
  have e : v = b := by
    funext k
    by_cases hki : k = i
    · subst k; simp [hi,b,a,Put,hne]
    · by_cases hkj : k = j
      · subst k; simp [hj,b,Put]
      · have h : v k = false := Bool.eq_false_iff.mpr fun h =>
          Or.elim (hother k h) hki hkj
        simp [h,b,a,Put,hki,hkj,z]
  rw [e,hb]

theorem same_fixed_relax_sym {n : Nat} {u : Nat → Prop} {q : Face n} {i j : Fin n} {b : Bool}
    (hi : q i = some b) (hj : q j = some b) :
    Imp (Sym u) (Relax q i) ↔ Imp (Sym u) (Relax q j) := by
  have li := lo_relax q i; have lj := lo_relax q j
  have ui := hi_relax q i; have uj := hi_relax q j
  have hlo : Lo (Relax q i) = Lo (Relax q j) := by
    rw [hi] at li; rw [hj] at lj; omega
  have hhi : Hi (Relax q i) = Hi (Relax q j) := by
    rw [hi] at ui; rw [hj] at uj; omega
  simp only [imp_sym_iff,hlo,hhi]

/-- A two-parent gain via two released fixed ones comes from an interior
low run with left endpoint 1 and right endpoint at most 3. This is the
small protected range used for charging in the radius-two argument. -/
theorem drop_two_lower_rank_case {n : Nat} {u : Nat → Prop} {q : Face n} {x y : Vertex n}
    (h : Prime (DropTwo (Sym u) x y) q) {i j : Fin n} (hij : i ≠ j)
    (hqI : q i = some true) (hqJ : q j = some true)
    (hi : Imp (Sym u) (Relax q i)) (hj : Imp (Sym u) (Relax q j))
    (cap : ∀ p : Face n, Prime (Sym u) p → Hi p ≤ 2*Lo p+1) :
    Lo q = 2 ∧ Hi q ≤ 3 ∧ Prime (Sym u) (Relax q i) ∧ Prime (Sym u) (Relax q j) := by
  have lo2 : Lo q = 2 := by
    apply rank_two_true hij (by simp [LoV,hqI]) (by simp [LoV,hqJ])
    intro k hk
    by_cases eki : k = i
    · exact Or.inl eki
    · by_cases ekj : k = j
      · exact Or.inr ekj
      · have hqk : q k = some true := by simpa [LoV] using hk
        have hki : Imp (Sym u) (Relax q k) := (same_fixed_relax_sym hqI hqk).mp hi
        exact False.elim (drop_two_no_three_parents h hij (Ne.symm eki) (Ne.symm ekj)
          hqI hqJ hqk hi hj hki)
  have hlI := lo_relax q i; have hHI := hi_relax q i
  have hlJ := lo_relax q j; have hHJ := hi_relax q j
  simp [hqI,lo2] at hlI hHI
  simp [hqJ,lo2] at hlJ hHJ
  have hue : ∀ k, 1 ≤ k → k ≤ Hi q → u k := by
    intro k h1 h2
    exact imp_sym_iff.mp hi k (by omega) (by omega)
  have hqHi := lo_le_hi q
  have Upper : Hi q < n → ¬ u (Hi q+1) := by
    intro hn he
    obtain ⟨k,hk⟩ := some_fixed_false q hn
    have hki : i ≠ k := by intro e; subst k; rw [hqI] at hk; cases hk
    have hkj : j ≠ k := by intro e; subst k; rw [hqJ] at hk; cases hk
    have hLo := lo_relax q k; have hHi := hi_relax q k
    simp [hk] at hLo hHi
    have hImp : Imp (Sym u) (Relax q k) := by
      apply imp_sym_iff.mpr
      intro r rLo rHi
      by_cases er : r = Hi q + 1
      · simpa [er] using he
      · exact hue r (by omega) (by omega)
    exact drop_two_no_three_parents h hij hki hkj hqI hqJ hk hi hj hImp
  have Zero : ¬ u 0 := by
    intro h0
    let p := Relax (Relax q i) j
    have hjj : Relax q i j = some true := by simpa [Relax,Ne.symm hij] using hqJ
    have hl := lo_relax (Relax q i) j
    have hh := hi_relax (Relax q i) j
    simp [hjj] at hl hh
    have lp : Lo p = 0 := by
      change Lo (Relax (Relax q i) j) = 0
      omega
    have hp : Hi p = Hi q := hh.trans hHI
    have prime : Prime (Sym u) p := by
      apply prime_sym_iff.mpr
      refine ⟨?_, ?_, ?_⟩
      · intro k a b
        by_cases e : k = 0
        · simpa [e] using h0
        · exact hue k (by omega) (by omega)
      · intro hpos
        omega
      · simpa [hp] using Upper
    have hm := cap p prime
    omega
  have pp (k : Fin n) (hk : q k = some true) : Prime (Sym u) (Relax q k) := by
    have hlo := lo_relax q k
    have hhi := hi_relax q k
    simp [hk,lo2] at hlo hhi
    apply prime_sym_iff.mpr
    refine ⟨fun r a b => hue r (by omega) (by omega), ?_, ?_⟩
    · intro _ hh
      apply Zero
      have e : Lo (Relax q k)-1 = 0 := by omega
      simpa only [e] using hh
    · rw [hhi]
      exact Upper
  have hcap := cap (Relax q i) (pp i hqI)
  exact ⟨lo2, by omega, pp i hqI, pp j hqJ⟩

#print axioms rank_two_true
#print axioms same_fixed_relax_sym
#print axioms drop_two_lower_rank_case

end PrimeFlip
namespace PrimeFlip

theorem neg_neq_iff {n : Nat} (a b : Vertex n) : Neg a ≠ b ↔ a ≠ Neg b := by
  constructor
  · intro h e
    apply h
    rw [e,neg_neg]
  · intro h e
    apply h
    exact (neg_neg a).symm.trans (congrArg Neg e)

theorem drop_two_reflect {n : Nat} (u : Nat → Prop) (x y : Vertex n) :
    (fun z => DropTwo (Sym u) x y (Neg z)) =
      DropTwo (Sym (fun k => u (n-k))) (Neg x) (Neg y) := by
  funext z
  have e := congrFun (refl_sym (n := n) u) z
  simp only [DropTwo,neg_neq_iff,e]

theorem drop_two_upper_rank_case {n : Nat} {u : Nat → Prop} {q : Face n} {x y : Vertex n}
    (h : Prime (DropTwo (Sym u) x y) q) {i j : Fin n} (hij : i ≠ j)
    (hqI : q i = some false) (hqJ : q j = some false)
    (hi : Imp (Sym u) (Relax q i)) (hj : Imp (Sym u) (Relax q j))
    (cap : ∀ p : Face n, Prime (Sym u) p → n-Lo p ≤ 2*(n-Hi p)+1) :
    n-Hi q = 2 ∧ n-Lo q ≤ 3 ∧ Prime (Sym u) (Relax q i) ∧ Prime (Sym u) (Relax q j) := by
  let v : Nat → Prop := fun k => u (n-k)
  have hq : Prime (DropTwo (Sym v) (Neg x) (Neg y)) (NegFace q) := by
    have e := (prime_reflect (p := q)).mpr h
    rwa [drop_two_reflect] at e
  have hI : Imp (Sym v) (Relax (NegFace q) i) := by
    rw [← neg_relax,← refl_sym u]
    exact imp_reflect.mpr hi
  have hJ : Imp (Sym v) (Relax (NegFace q) j) := by
    rw [← neg_relax,← refl_sym u]
    exact imp_reflect.mpr hj
  have hc (p : Face n) (hp : Prime (Sym v) p) : Hi p ≤ 2*Lo p+1 := by
    have h : Prime (Sym u) (NegFace p) := by
      apply prime_reflect.mp
      rw [refl_sym u, neg_face_neg_face]
      exact hp
    have hh := cap _ h
    rw [lo_neg_face,hi_neg_face] at hh
    have hb := hi_le_n p
    have hb' := lo_le_hi p
    omega
  have e := drop_two_lower_rank_case hq hij (by simp [NegFace,hqI]) (by simp [NegFace,hqJ]) hI hJ hc
  obtain ⟨ha,hb,hp1,hp2⟩ := e
  rw [lo_neg_face] at ha
  rw [hi_neg_face] at hb
  refine ⟨ha,hb, ?_, ?_⟩
  · apply prime_reflect.mp
    rwa [neg_relax,refl_sym u]
  · apply prime_reflect.mp
    rwa [neg_relax,refl_sym u]

theorem rank_one_true {n : Nat} {v : Vertex n} {i : Fin n}
    (hi : v i = true) (hother : ∀ k, v k = true → k = i) : Rank v = 1 := by
  let z : Vertex n := fun _ => false
  let a := Put z i true
  have hz : Rank z = 0 := rank_all_zero n
  have ha : Rank a = 1 := by simpa [a,z,Bit,hz] using rank_put z i true
  have e : v = a := by
    funext k
    by_cases hki : k = i
    · subst k; simp [hi,a,Put]
    · have h : v k = false := Bool.eq_false_iff.mpr fun h => hki (hother k h)
      simp [h,a,Put,hki,z]
  rw [e,ha]

/-- Under the lower optimum-run width cap, two lost immediate parents of
opposite signs cannot give a new prime in dimension at least two. -/
theorem drop_two_mixed_parents_impossible {n : Nat} {u : Nat → Prop} {q : Face n} {x y : Vertex n}
    (hn : 2 ≤ n) (h : Prime (DropTwo (Sym u) x y) q) {i j : Fin n} (hij : i ≠ j)
    (hqI : q i = some true) (hqJ : q j = some false)
    (hi : Imp (Sym u) (Relax q i)) (hj : Imp (Sym u) (Relax q j))
    (cap : ∀ p : Face n, Prime (Sym u) p → Hi p ≤ 2*Lo p+1) : False := by
  have lo1 : Lo q = 1 := by
    apply rank_one_true (i := i) (by simp [LoV,hqI])
    intro k hk
    by_cases eq : k = i
    · exact eq
    · have hk' : q k = some true := by simpa [LoV] using hk
      have ekj : j ≠ k := by
        intro e
        subst k
        rw [hqJ] at hk'
        cases hk'
      have hki : Imp (Sym u) (Relax q k) := (same_fixed_relax_sym hqI hk').mp hi
      exact False.elim (drop_two_no_three_parents h hij (Ne.symm eq) ekj hqI hqJ hk' hi hj hki)
  have hi1 : Hi q + 1 = n := by
    have hn1 : Rank (Neg (HiV q)) = 1 := by
      apply rank_one_true (i := j) (by simp [Neg,HiV,hqJ])
      intro k hk
      by_cases eq : k = j
      · exact eq
      · have hk' : q k = some false := by simpa [Neg,HiV] using hk
        have eki : i ≠ k := by
          intro e
          subst k
          rw [hqI] at hk'
          cases hk'
        have hkj : Imp (Sym u) (Relax q k) := (same_fixed_relax_sym hqJ hk').mp hj
        exact False.elim (drop_two_no_three_parents h hij eki (Ne.symm eq) hqI hqJ hk' hi hj hkj)
    have hneg : Rank (Neg (HiV q)) + Hi q = n := rank_neg (HiV q)
    omega
  have loI := lo_relax q i; have hiI := hi_relax q i
  have loJ := lo_relax q j; have hiJ := hi_relax q j
  simp [hqI,lo1] at loI hiI
  simp [hqJ,lo1] at loJ hiJ
  have allRank (k : Nat) (hk : k ≤ n) : u k := by
    by_cases he : k = n
    · exact imp_sym_iff.mp hj k (by omega) (by omega)
    · exact imp_sym_iff.mp hi k (by omega) (by omega)
  let p := Relax (Relax q i) j
  have hjj : Relax q i j = some false := by simpa [Relax,Ne.symm hij] using hqJ
  have hl := lo_relax (Relax q i) j
  have hh := hi_relax (Relax q i) j
  simp [hjj] at hl hh
  have lp : Lo p = 0 := by change Lo (Relax (Relax q i) j) = 0; omega
  have hp : Hi p = n := by change Hi (Relax (Relax q i) j) = n; omega
  have prime : Prime (Sym u) p := by
    apply prime_sym_iff.mpr
    exact ⟨fun k _ h2 => allRank k (by omega), by simp [lp], by simp [hp]⟩
  have bad := cap p prime
  omega

#print axioms drop_two_upper_rank_case
#print axioms drop_two_mixed_parents_impossible

end PrimeFlip
namespace PrimeFlip

def Joins {n : Nat} (x y : Vertex n) : Vertex n := fun i => x i || y i

def XDiff {n : Nat} (x y : Vertex n) (i : Fin n) : Prop := x i = true ∧ y i = false

def OneDiff {n : Nat} (x y : Vertex n) : Prop :=
  ∀ a b, XDiff x y a → XDiff x y b → a = b

def PickDiff {n : Nat} (x y : Vertex n) (i : Fin n) : Prop :=
  (OneDiff x y ∧ XDiff x y i) ∨ (¬ OneDiff x y ∧ OneDiff y x ∧ XDiff y x i)

theorem pick_diff_unique {n : Nat} {x y : Vertex n} {i j : Fin n}
    (hi : PickDiff x y i) (hj : PickDiff x y j) : i = j := by
  rcases hi with ⟨h,hi⟩ | ⟨hn,h,hi⟩ <;> rcases hj with ⟨h',hj⟩ | ⟨hn',h',hj⟩
  · exact h i j hi hj
  · exact False.elim (hn' h)
  · exact False.elim (hn h')
  · exact h i j hi hj

theorem choose_pick_diff {n : Nat} {x y : Vertex n} {i j : Fin n}
    (hi : XDiff x y i) (hj : XDiff y x j) (hs : OneDiff x y ∨ OneDiff y x) :
    PickDiff x y i ∨ PickDiff x y j := by
  classical
  by_cases h : OneDiff x y
  · exact Or.inl (Or.inl ⟨h,hi⟩)
  · exact Or.inr (Or.inr ⟨h,hs.resolve_left h,hj⟩)

theorem rank_dominates_distinct_list {n : Nat} (v : Vertex n) (xs : List (Fin n))
    (hd : xs.Nodup) (ht : ∀ i ∈ xs, v i = true) : xs.length ≤ Rank v := by
  have e : List.ofFn v = (List.finRange n).map v := by
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  have h := nd_subset_length xs ((List.finRange n).filter v) hd
    (fun i hi => List.mem_filter.mpr ⟨List.mem_finRange i,ht i hi⟩)
  unfold Rank
  rw [e, List.countP_map]
  change xs.length ≤ (List.finRange n).countP v
  rwa [List.countP_eq_length_filter]

theorem small_union_one_diff {n : Nat} (x y : Vertex n) (h : Rank (Joins x y) ≤ 3) :
    OneDiff x y ∨ OneDiff y x := by
  classical
  apply Classical.byContradiction
  intro no
  have hx : ¬ OneDiff x y := fun q => no (Or.inl q)
  have hy : ¬ OneDiff y x := fun q => no (Or.inr q)
  have d (x y : Vertex n) (hs : ¬ OneDiff x y) :
      ∃ i j, i ≠ j ∧ XDiff x y i ∧ XDiff x y j := by
    apply Classical.byContradiction
    intro k
    apply hs
    intro i j hi hj
    apply Classical.byContradiction
    exact fun hne => k ⟨i,j,hne,hi,hj⟩
  obtain ⟨a,b,hab,ha,hb⟩ := d x y hx
  obtain ⟨c,d,hcd,hc,hd⟩ := d y x hy
  have disj {i j : Fin n} (ha : XDiff x y i) (hb : XDiff y x j) : i ≠ j := by
    intro e
    subst j
    have z := ha.1.symm.trans hb.2
    cases z
  let l := [a,b,c,d]
  have nd : l.Nodup := by
    simp [l,hab,hcd,disj ha hc,disj ha hd,disj hb hc,disj hb hd]
  have ht : ∀ i ∈ l, Joins x y i = true := by
    intro i hi
    simp [l] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [Joins,ha.1]
    · simp [Joins,hb.1]
    · simp [Joins,hc.1]
    · simp [Joins,hd.1]
  have r := rank_dominates_distinct_list (Joins x y) l nd ht
  have e : l.length = 4 := rfl
  omega

theorem deletion_parent_bits {n : Nat} {q : Face n} {x y : Vertex n} {i j : Fin n} {b c : Bool}
    (hij : i ≠ j) (hi : q i = some b) (hj : q j = some c)
    (hx : Fits (Relax q i) x) (hy : Fits (Relax q j) y)
    (hnx : ¬ Fits q x) (hny : ¬ Fits q y) :
    x i = !b ∧ y i = b ∧ x j = c ∧ y j = !c := by
  have a := congrArg Bool.not (fixed_bit_opposite hi hx hnx)
  have d := congrArg Bool.not (fixed_bit_opposite hj hy hny)
  refine ⟨by simpa using a.symm, ?_, ?_, by simpa using d.symm⟩
  · exact hy i b (by simp [Relax,hij,hi])
  · exact hx j c (by simp [Relax,Ne.symm hij,hj])

theorem union_fits_hi_pair_lower {n : Nat} {q : Face n} {x y : Vertex n} {i j : Fin n}
    (hi : q i = some true) (hj : q j = some true)
    (hx : Fits (Relax q i) x) (hy : Fits (Relax q j) y) : Rank (Joins x y) ≤ Hi q := by
  apply rank_mono
  intro k hk
  rcases (Bool.or_eq_true_iff).mp hk with h | h
  · have h' : q k ≠ some false := by
      intro e
      have hkI : k ≠ i := by intro r; subst k; rw [hi] at e; cases e
      have t := hx k false (by simp [Relax,hkI,e])
      rw [h] at t
      cases t
    simpa [HiV] using h'
  · have h' : q k ≠ some false := by
      intro e
      have hkJ : k ≠ j := by intro r; subst k; rw [hj] at e; cases e
      have t := hy k false (by simp [Relax,hkJ,e])
      rw [h] at t
      cases t
    simpa [HiV] using h'

theorem reflected_diff_singleton {n : Nat} {x y : Vertex n} :
    OneDiff (Neg x) (Neg y) ↔ OneDiff y x := by
  have e (i : Fin n) : XDiff (Neg x) (Neg y) i ↔ XDiff y x i := by
    cases hx : x i <;> cases hy : y i <;> simp [XDiff,Neg,hx,hy]
  simp only [OneDiff,e]

theorem union_reflected_hi_pair_upper {n : Nat} {q : Face n} {x y : Vertex n} {i j : Fin n}
    (hi : q i = some false) (hj : q j = some false)
    (hx : Fits (Relax q i) x) (hy : Fits (Relax q j) y) : Rank (Joins (Neg x) (Neg y)) ≤ n-Lo q := by
  have x' : Fits (Relax (NegFace q) i) (Neg x) := by
    rw [← neg_relax]
    exact fits_neg_iff.mpr hx
  have y' : Fits (Relax (NegFace q) j) (Neg y) := by
    rw [← neg_relax]
    exact fits_neg_iff.mpr hy
  have h := union_fits_hi_pair_lower (q := NegFace q) (by simp [NegFace,hi]) (by simp [NegFace,hj]) x' y'
  rwa [hi_neg_face] at h

theorem fits_agree_outside_sole_free {n : Nat} {p : Face n} {x y : Vertex n} {i : Fin n}
    (hf : p i = none) (hb : Hi p ≤ Lo p + 1) (hx : Fits p x) (hy : Fits p y)
    (hne : x ≠ y) : Fits (Facet p i (!x i)) y := by
  have hu (j : Fin n) (h : p j = none) : j = i := by
    apply Classical.byContradiction
    intro hj
    have hwidth := width_free_pair h hf hj
    omega
  obtain ⟨k,hk,hxy⟩ := different_fit_needs_free hx hy hne
  have e := hu k hk
  subst k
  have hb' : y i = !x i := by
    cases h1 : x i <;> cases h2 : y i <;> simp_all
  intro j b h
  by_cases e : j = i
  · subst j
    have s : some (!x i) = some b := by
      change (if i = i then some (!x i) else p i) = some b at h
      rw [if_pos rfl] at h
      exact h
    exact hb'.trans (Option.some.inj s)
  · exact hy j b (by simpa [Facet,e] using h)

theorem new_to_single_drop_of_unique {n : Nat} {f : Vertex n → Prop} {x y : Vertex n}
    {q : Face n} {i : Fin n} (hx : Fits (Relax q i) x)
    (h : Prime (DropTwo f x y) q)
    (hu : ∀ j b, q j = some b → Imp f (Relax q j) → j = i) :
    Prime (Drop f x) q := by
  have out := drop_two_fits_none h.1
  refine ⟨imp_drop_iff.mpr ⟨out.2.2,out.1⟩,?_⟩
  intro j b hj hp
  have t := imp_drop_iff.mp hp
  have e := hu j b hj t.1
  rw [e] at t
  exact t.2 hx

theorem drop_two_swap {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) :
    DropTwo f x y = DropTwo f y x := by
  funext i
  apply propext
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨b,a,c⟩

#print axioms small_union_one_diff
#print axioms deletion_parent_bits
#print axioms union_reflected_hi_pair_upper
#print axioms fits_agree_outside_sole_free
#print axioms new_to_single_drop_of_unique

end PrimeFlip
namespace PrimeFlip

inductive DropCharge {n : Nat} (x y : Vertex n) (q p : Face n) : Prop where
  | boundary (hb : Lo p = 0 ∨ Hi p = n) (a : Vertex n) (ha : a = x ∨ a = y)
      (haq : Fits p a) (i : Fin n) (hi : p i = none) (he : q = Facet p i (!a i))
  | lower (hl : Lo p = 1) (hh : Hi p ≤ 3)
      (i : Fin n) (hi : PickDiff x y i) (bi : q i = some true) (e : p = Relax q i)
  | upper (hl : n-Lo p ≤ 3) (hh : Hi p+1 = n)
      (i : Fin n) (hi : PickDiff x y i) (bi : q i = some false) (e : p = Relax q i)

def RunCap {n : Nat} (u : Nat → Prop) : Prop :=
  ∀ p : Face n, Prime (Sym u) p → Hi p ≤ 2*Lo p+1 ∧ n-Lo p ≤ 2*(n-Hi p)+1

theorem cap_boundary_width {n : Nat} {u : Nat → Prop} (cap : RunCap (n := n) u)
    {p : Face n} (hp : Prime (Sym u) p) (hb : Lo p = 0 ∨ Hi p = n) :
    Hi p ≤ Lo p+1 := by
  have r := cap p hp
  have h := lo_le_hi p
  rcases hb with h | h <;> omega

theorem drop_two_charge_exists {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (hn : 2 ≤ n) (cap : RunCap (n := n) u)
    (h : Prime (DropTwo (Sym u) x y) q) (hold : ¬ Prime (Sym u) q) :
    ∃ p, Prime (Sym u) p ∧ ¬ Prime (DropTwo (Sym u) x y) p ∧ DropCharge x y q p := by
  classical
  have out := drop_two_fits_none h.1
  let orig := Sym (n := n) u
  let new := DropTwo orig x y
  have gone {p : Face n} (ha : Fits p x ∨ Fits p y) : ¬ Prime new p := by
    intro h
    have o := drop_two_fits_none h.1
    exact ha.elim o.1 o.2.1
  have ex : ∃ i b, q i = some b ∧ Imp orig (Relax q i) := by
    apply Classical.byContradiction
    intro no
    exact hold ⟨out.2.2, fun i b hb he => no ⟨i,b,hb,he⟩⟩
  obtain ⟨i,b,bi,hi⟩ := ex
  by_cases other : ∃ j c, i ≠ j ∧ q j = some c ∧ Imp orig (Relax q j)
  · obtain ⟨j,c,hij,bj,hj⟩ := other
    have lower (i j : Fin n) (hij : i ≠ j) (bi : q i = some true) (bj : q j = some true)
        (hi : Imp orig (Relax q i)) (hj : Imp orig (Relax q j))
        (hxi : Fits (Relax q i) x) (hyj : Fits (Relax q j) y) :
        ∃ p, Prime orig p ∧ ¬ Prime new p ∧ DropCharge x y q p := by
      obtain ⟨lo2,hh,pi,pj⟩ := drop_two_lower_rank_case h hij bi bj hi hj (fun p hp => (cap p hp).1)
      have bs := deletion_parent_bits hij bi bj hxi hyj out.1 out.2.1
      have di : XDiff y x i := by exact ⟨bs.2.1, by simpa using bs.1⟩
      have dj : XDiff x y j := by exact ⟨bs.2.2.1,by simpa using bs.2.2.2⟩
      have hs := small_union_one_diff x y (Nat.le_trans (union_fits_hi_pair_lower bi bj hxi hyj) hh)
      have choose := choose_pick_diff dj di hs
      have enter (k : Fin n) (hk : q k = some true) (pk : Prime orig (Relax q k))
          (lost : ¬ Prime new (Relax q k)) (sel : PickDiff x y k) :
          ∃ p, Prime orig p ∧ ¬ Prime new p ∧ DropCharge x y q p := by
        refine ⟨Relax q k,pk,lost, DropCharge.lower ?_ ?_ k sel hk rfl⟩
        · have rr := lo_relax q k
          simp [hk,lo2] at rr
          omega
        · have rr := hi_relax q k
          simp [hk] at rr
          omega
      exact choose.elim (enter j bj pj (gone (Or.inr hyj))) (enter i bi pi (gone (Or.inl hxi)))
    have upper (i j : Fin n) (hij : i ≠ j) (bi : q i = some false) (bj : q j = some false)
        (hi : Imp orig (Relax q i)) (hj : Imp orig (Relax q j))
        (hxi : Fits (Relax q i) x) (hyj : Fits (Relax q j) y) :
        ∃ p, Prime orig p ∧ ¬ Prime new p ∧ DropCharge x y q p := by
      obtain ⟨hi2,hh,pi,pj⟩ := drop_two_upper_rank_case h hij bi bj hi hj (fun p hp => (cap p hp).2)
      have bs := deletion_parent_bits hij bi bj hxi hyj out.1 out.2.1
      have di : XDiff x y i := by exact ⟨by simpa using bs.1,bs.2.1⟩
      have dj : XDiff y x j := by exact ⟨by simpa using bs.2.2.2,bs.2.2.1⟩
      have hs0 := small_union_one_diff (Neg x) (Neg y)
        (Nat.le_trans (union_reflected_hi_pair_upper bi bj hxi hyj) hh)
      have hs : OneDiff x y ∨ OneDiff y x := hs0.elim
        (fun h => Or.inr (reflected_diff_singleton.mp h))
        (fun h => Or.inl (reflected_diff_singleton.mp h))
      have choose := choose_pick_diff di dj hs
      have enter (k : Fin n) (hk : q k = some false) (pk : Prime orig (Relax q k))
          (lost : ¬ Prime new (Relax q k)) (sel : PickDiff x y k) :
          ∃ p, Prime orig p ∧ ¬ Prime new p ∧ DropCharge x y q p := by
        refine ⟨Relax q k,pk,lost, DropCharge.upper ?_ ?_ k sel hk rfl⟩
        · have rr := lo_relax q k
          simp [hk] at rr
          omega
        · have rr := hi_relax q k
          simp [hk] at rr
          omega
      exact choose.elim (enter i bi pi (gone (Or.inl hxi))) (enter j bj pj (gone (Or.inr hyj)))
    have picked := two_lost_parents_opposite h hij bi bj hi hj
    cases b <;> cases c
    · exact picked.elim (fun ⟨ix,jy⟩ => upper i j hij bi bj hi hj ix jy)
        (fun ⟨iy,jx⟩ => upper j i (Ne.symm hij) bj bi hj hi jx iy)
    · exact False.elim (drop_two_mixed_parents_impossible hn h (Ne.symm hij) bj bi hj hi (fun p hp => (cap p hp).1))
    · exact False.elim (drop_two_mixed_parents_impossible hn h hij bi bj hi hj (fun p hp => (cap p hp).1))
    · exact picked.elim (fun ⟨ix,jy⟩ => lower i j hij bi bj hi hj ix jy)
        (fun ⟨iy,jx⟩ => lower j i (Ne.symm hij) bj bi hj hi jx iy)
  · have hu (j : Fin n) (c : Bool) (bj : q j = some c) (hj : Imp orig (Relax q j)) : j = i := by
      apply Classical.byContradiction
      intro e
      exact other ⟨j,c,Ne.symm e,bj,hj⟩
    have once (a : Vertex n) (ha : a = x ∨ a = y) (hg : Prime (Drop orig a) q) :
        ∃ p, Prime orig p ∧ ¬ Prime new p ∧ DropCharge x y q p := by
      obtain ⟨p,k,hp,hf,hk,hb,hq⟩ := lower_or_upper_of_new_drop hg hold
      have l := ha.elim (fun e => Or.inl (e ▸ hf)) (fun e => Or.inr (e ▸ hf))
      exact ⟨p,hp,gone l,DropCharge.boundary hb a ha hf k hk hq⟩
    rcases drop_two_old_parent_lost h bi hi with xl | yl
    · exact once x (Or.inl rfl) (new_to_single_drop_of_unique xl h hu)
    · have h' : Prime (DropTwo orig y x) q := by rwa [drop_two_swap orig y x]
      exact once y (Or.inr rfl) (new_to_single_drop_of_unique yl h' hu)

theorem face_release_recover {n : Nat} {q r : Face n} {i : Fin n} {b : Bool}
    (hq : q i = some b) (hr : r i = some b) (he : Relax q i = Relax r i) : q = r := by
  calc
    q = Facet (Relax q i) i b := (refix hq).symm
    _ = Facet (Relax r i) i b := congrArg (fun p => Facet p i b) he
    _ = r := refix hr

theorem drop_two_charge_unique {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q r p : Face n}
    (hn : 5 ≤ n) (cap : RunCap (n := n) u) (hp : Prime (Sym u) p)
    (hnew : Prime (DropTwo (Sym u) x y) q) (c1 : DropCharge x y q p) (c2 : DropCharge x y r p) :
    q = r := by
  have oldHi := hi_le_n p
  cases c1 with
  | boundary hb a ha hfit i hi he =>
    cases c2 with
    | boundary hb' b hB hfit' j hj he' =>
      have hsize := cap_boundary_width cap hp hb
      have ea : a = b := by
        apply Classical.byContradiction
        intro ef
        have fb := fits_agree_outside_sole_free hi hsize hfit hfit' ef
        rw [← he] at fb
        have out := drop_two_fits_none hnew.1
        exact hB.elim (fun e => out.1 (e ▸ fb)) (fun e => out.2.1 (e ▸ fb))
      have ei : i = j := by
        apply Classical.byContradiction
        intro e
        have hw := width_free_pair hi hj e
        omega
      rw [he,he',ea,ei]
    | lower hl hh _ _ _ _ => omega
    | upper hl hh _ _ _ _ => omega
  | lower hl hh i hi bi he =>
    cases c2 with
    | boundary hb _ _ _ _ _ _ => omega
    | lower hl' hh' j hj bj he' =>
      have ei := pick_diff_unique hi hj
      subst j
      exact face_release_recover bi bj (he.symm.trans he')
    | upper hl' hh' _ _ _ _ => omega
  | upper hl hh i hi bi he =>
    cases c2 with
    | boundary hb _ _ _ _ _ _ => omega
    | lower hl' hh' _ _ _ _ => omega
    | upper hl' hh' j hj bj he' =>
      have ei := pick_diff_unique hi hj
      subst j
      exact face_release_recover bi bj (he.symm.trans he')

/-- Full two-deletion comparison for every symmetric profile satisfying the
two endpoint rank-width caps. No numerical enumeration or cardinal estimate
is used in the charge map. -/
theorem two_drop_noninc_of_cap {n : Nat} (hn : 5 ≤ n) (u : Nat → Prop)
    (cap : RunCap (n := n) u) (x y : Vertex n) :
    PrimeCount (DropTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  let a := DropTwo (Sym u) x y
  let b := Sym (n := n) u
  have ex (q : Face n) (hc : Prime a q ∧ ¬ Prime b q) :=
    drop_two_charge_exists (by omega : 2 ≤ n) cap hc.1 hc.2
  let g (q : Face n) : Face n := if h : Prime a q ∧ ¬ Prime b q then Classical.choose (ex q h) else q
  have mapped (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) ∧ DropCharge x y q (g q) := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb⟩
    simpa [g,h] using Classical.choose_spec (ex q h)
  have map (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) :=
    ⟨(mapped q ha hb).1,(mapped q ha hb).2.1⟩
  have inject (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q)
      (r : Face n) (ha' : Prime a r) (hb' : ¬ Prime b r) (he : g q = g r) : q = r := by
    have h := (mapped r ha' hb').2.2
    rw [← he] at h
    exact drop_two_charge_unique hn cap (map q ha hb).1 ha (mapped q ha hb).2.2 h
  exact score_by_map_le (AllFaces n) (all_faces_nodup n) all_faces_complete (Blend b g)
    (blend_map g map) (blend_inj g map inject)

#print axioms drop_two_charge_exists
#print axioms drop_two_charge_unique
#print axioms two_drop_noninc_of_cap

end PrimeFlip
namespace PrimeFlip

def ShapeFaces (n a b : Nat) : List (Face n) :=
  (AllFaces n).filter (fun q => decide (Lo q = a ∧ Hi q = b))

theorem mem_shape {n a b : Nat} {q : Face n} :
    q ∈ ShapeFaces n a b ↔ Lo q = a ∧ Hi q = b := by
  simp [ShapeFaces, all_faces_complete]

theorem shape_nodup (n a b : Nat) : (ShapeFaces n a b).Nodup :=
  List.Pairwise.filter _ (all_faces_nodup n)

def Indices {n : Nat} (q : Face n) (b : Option Bool) : List (Fin n) :=
  (List.finRange n).filter fun i => q i == b

def FreeV {n : Nat} (q : Face n) : Vertex n := fun i => q i == none

theorem rank_count_finRange {n : Nat} (v : Vertex n) :
    Rank v = ((List.finRange n).filter v).length := by
  have e : List.ofFn v = (List.finRange n).map v := by
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  unfold Rank
  rw [e,List.countP_map]
  change (List.finRange n).countP v = _
  rw [List.countP_eq_length_filter]

theorem free_rank_plus_lo {n : Nat} (q : Face n) : Rank (FreeV q) + Lo q = Hi q := by
  induction n with
  | zero => simp [Rank,Lo,Hi,List.ofFn_zero]
  | succ n ih =>
    rw [rank_succ,lo_succ,hi_succ]
    have e : Tail (FreeV q) = FreeV (Tail q) := rfl
    rw [e]
    have h := ih (Tail q)
    cases he : q 0 with
    | none => simp [FreeV,he,Bit]; omega
    | some x => cases x <;> simp [FreeV,he,Bit] <;> omega

theorem indices_true_len {n : Nat} (q : Face n) : (Indices q (some true)).length = Lo q := by
  exact (rank_count_finRange (LoV q)).symm

theorem indices_free_len {n : Nat} (q : Face n) : (Indices q none).length = Hi q-Lo q := by
  have e : (Indices q none).length = Rank (FreeV q) := (rank_count_finRange _).symm
  have h := free_rank_plus_lo q
  omega

def MarkedFaces {n : Nat} (qs : List (Face n)) (b : Option Bool) : List (Face n × Fin n) :=
  qs.flatMap (fun q => (Indices q b).map (fun i => (q,i)))

theorem mem_marked {n : Nat} {qs : List (Face n)} {b : Option Bool} {q : Face n} {i : Fin n} :
    (q,i) ∈ MarkedFaces qs b ↔ q ∈ qs ∧ q i = b := by
  simp [MarkedFaces,Indices,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange]

theorem marked_nodup {n : Nat} (qs : List (Face n)) (b : Option Bool) (hh : qs.Nodup) :
    (MarkedFaces qs b).Nodup := by
  induction qs with
  | nil => simp [MarkedFaces]
  | cons q qs ih =>
    have h := List.nodup_cons.mp hh
    simp only [MarkedFaces, List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_, ih h.2, ?_⟩
    · exact List.Pairwise.map (fun i : Fin n => (q,i))
        (fun a b (h : a ≠ b) eq => h (congrArg Prod.snd eq))
        (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro a ha c hc he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      subst c
      exact h.1 (mem_marked.mp hc).1

theorem marked_length {n : Nat} (qs : List (Face n)) (b : Option Bool) (c : Nat)
    (h : ∀ q ∈ qs, (Indices q b).length = c) :
    (MarkedFaces qs b).length = qs.length * c := by
  induction qs with
  | nil => simp [MarkedFaces]
  | cons q qs ih =>
    simp only [MarkedFaces,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    have e := h q List.mem_cons_self
    have ee := ih (fun q hp => h q (List.mem_cons_of_mem _ hp))
    change (Indices q b).length + (MarkedFaces qs b).length = (qs.length+1)*c
    rw [e,ee,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- Each old face is marked at one free coordinate and each shifted face at
one fixed positive coordinate. Fixing/freeing that marker is a bijection. -/
theorem shift_shape_count (n a b : Nat) :
    (ShapeFaces n a b).length * (b-a) = (ShapeFaces n (a+1) b).length * (a+1) := by
  classical
  let xs := ShapeFaces n a b
  let ys := ShapeFaces n (a+1) b
  let l := MarkedFaces xs none
  let r := MarkedFaces ys (some true)
  have lx : l.length = xs.length * (b-a) := by
    apply marked_length
    intro p hp
    obtain ⟨hl,hh⟩ := mem_shape.mp hp
    simp [indices_free_len,hl,hh]
  have ry : r.length = ys.length * (a+1) := by
    apply marked_length
    intro p hp
    obtain ⟨hl,_⟩ := mem_shape.mp hp
    rw [indices_true_len,hl]
  let to : Face n × Fin n → Face n × Fin n := fun z => (Facet z.1 z.2 true,z.2)
  let back : Face n × Fin n → Face n × Fin n := fun z => (Relax z.1 z.2,z.2)
  have into (z : Face n × Fin n) (hz : z ∈ l) : to z ∈ r := by
    rcases z with ⟨p,i⟩
    obtain ⟨h1,h2⟩ := mem_marked.mp hz
    obtain ⟨hl,hh⟩ := mem_shape.mp h1
    apply mem_marked.mpr
    refine ⟨mem_shape.mpr ⟨?_,?_⟩, by simp [Facet]⟩
    · simpa [hl,Bit] using lo_facet p i true h2
    · simpa [hh] using hi_facet p i true h2
  have onto (z : Face n × Fin n) (hz : z ∈ r) : back z ∈ l := by
    rcases z with ⟨p,i⟩
    obtain ⟨h1,h2⟩ := mem_marked.mp hz
    obtain ⟨hl,hh⟩ := mem_shape.mp h1
    apply mem_marked.mpr
    refine ⟨mem_shape.mpr ⟨?_,?_⟩, by simp [Relax]⟩
    · have e := lo_relax p i
      simp [h2,hl] at e
      omega
    · simpa [h2,hh] using hi_relax p i
  have rt (z : Face n × Fin n) (hz : z ∈ l) : back (to z) = z := by
    rcases z with ⟨p,i⟩
    exact Prod.ext (relax_facet_free true (mem_marked.mp hz).2) rfl
  have tr (z : Face n × Fin n) (hz : z ∈ r) : to (back z) = z := by
    rcases z with ⟨p,i⟩
    exact Prod.ext (refix (mem_marked.mp hz).2) rfl
  have h1 : l.length ≤ r.length :=
    length_le_by_map_on l r (marked_nodup _ _ (shape_nodup _ _ _)) to into
      (fun x hx y hy e => (rt x hx).symm.trans ((congrArg back e).trans (rt y hy)))
  have h2 : r.length ≤ l.length :=
    length_le_by_map_on r l (marked_nodup _ _ (shape_nodup _ _ _)) back onto
      (fun x hx y hy e => (tr x hx).symm.trans ((congrArg to e).trans (tr y hy)))
  exact lx.symm.trans ((Nat.le_antisymm h1 h2).trans ry)

theorem prime_same_run_on_overlap {n : Nat} {u : Nat → Prop} {p q : Face n} {k : Nat}
    (hp : Prime (Sym u) p) (hq : Prime (Sym u) q)
    (pl : Lo p ≤ k) (ph : k ≤ Hi p) (ql : Lo q ≤ k) (qh : k ≤ Hi q) :
    Lo p = Lo q ∧ Hi p = Hi q := by
  obtain ⟨pv,prev,next⟩ := prime_sym_iff.mp hp
  obtain ⟨qv,qprev,qnext⟩ := prime_sym_iff.mp hq
  have pn := hi_le_n p; have qn := hi_le_n q
  constructor
  · by_cases e : Lo p < Lo q
    · exact False.elim (qprev (by omega) (pv (Lo q-1) (by omega) (by omega)))
    · by_cases e' : Lo q < Lo p
      · exact False.elim (prev (by omega) (qv (Lo p-1) (by omega) (by omega)))
      · omega
  · by_cases e : Hi p < Hi q
    · exact False.elim (next (by omega) (qv (Hi p+1) (by omega) (by omega)))
    · by_cases e' : Hi q < Hi p
      · exact False.elim (qnext (by omega) (pv (Hi q+1) (by omega) (by omega)))
      · omega

theorem filter_length_partition {α : Type} (s : List α) (h : α → Bool) :
    (s.filter h).length + (s.filter (fun a => !h a)).length = s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases ha : h a <;> simp [ha] <;> omega

#print axioms shift_shape_count
#print axioms prime_same_run_on_overlap

end PrimeFlip

namespace PrimeFlip

/-- Shortening the bottom end of an oversized symmetric run preserves every
other run and strictly increases the multiplicity of the shortened interval. -/
theorem optimal_lower_run_cap {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (p : Face n) (hp : Prime (Sym u) p) :
    Hi p ≤ 2 * Lo p + 1 := by
  classical
  apply Classical.byContradiction
  intro contra
  have no := Nat.lt_of_not_ge contra
  let a := Lo p
  let b := Hi p
  have width : a+1 < b-a := by change 2*a+1 < b at no; omega
  let v : Nat → Prop := fun k => u k ∧ k ≠ a
  obtain ⟨active,prev,next⟩ := prime_sym_iff.mp hp
  change ∀ k, a ≤ k → k ≤ b → u k at active
  change 0 < a → ¬u (a-1) at prev
  change b < n → ¬u (b+1) at next
  let old := PList (AllFaces n) (Sym u)
  let g : Face n → Bool := fun q => decide (Lo q = a ∧ Hi q = b)
  let base := old.filter (fun q => !g q)
  let xs := ShapeFaces n a b
  let ys := ShapeFaces n (a+1) b
  have same (q : Face n) (h : Lo q = a ∧ Hi q = b) : Prime (Sym u) q := by
    apply prime_sym_iff.mpr
    rw [h.1,h.2]
    exact ⟨active,prev,next⟩
  have eold : old.filter g = xs := by
    change (PList (AllFaces n) (Sym u)).filter g = ShapeFaces n a b
    unfold PList ShapeFaces
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    by_cases h : Lo q = a ∧ Hi q = b
    · simp [g,h,same q h]
    · simp [g,h]
  have sumold : xs.length + base.length = old.length := by
    rw [← eold]
    exact filter_length_partition old g
  have stays (q : Face n) (h : q ∈ base) : Prime (Sym v) q := by
    have hh := List.mem_filter.mp h
    have oldp := (mem_plist.mp hh.1).2
    have neq : ¬(Lo q = a ∧ Hi q = b) := by
      intro ee
      have bfalse := hh.2
      simp [g,ee] at bfalse
    have avoid : ¬(Lo q ≤ a ∧ a ≤ Hi q) := by
      rintro ⟨h1,h2⟩
      exact neq (prime_same_run_on_overlap oldp hp h1 h2 (Nat.le_refl _) (lo_le_hi p))
    obtain ⟨body,left,right⟩ := prime_sym_iff.mp oldp
    apply prime_sym_iff.mpr
    refine ⟨?_,?_,?_⟩
    · intro k kl kh
      exact ⟨body k kl kh,fun ek => avoid ⟨ek ▸ kl, ek ▸ kh⟩⟩
    · exact fun k hk => left k hk.1
    · exact fun k hk => right k hk.1
  have fresh (q : Face n) (h : q ∈ ys) : Prime (Sym v) q := by
    obtain ⟨l,r⟩ := mem_shape.mp h
    apply prime_sym_iff.mpr
    rw [l,r]
    refine ⟨?_,?_,?_⟩
    · intro k kl kh
      exact ⟨active k (by omega) kh,by omega⟩
    · intro _ bad
      exact bad.2 (by omega)
    · exact fun k hk => next k hk.1
  have ndBase : base.Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (all_faces_nodup n))
  have nd : (base ++ ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ndBase,shape_nodup n (a+1) b,?_⟩
    intro q h r k he
    subst r
    have hq := (mem_plist.mp (List.mem_filter.mp h).1).2
    obtain ⟨l,r⟩ := mem_shape.mp k
    have eq := prime_same_run_on_overlap hq hp (k := a+1) (by omega) (by omega)
      (by change a ≤ a+1; omega) (by change a+1 ≤ b; omega)
    change Lo q = a ∧ Hi q = b at eq
    omega
  have incl : base ++ ys ⊆ PList (AllFaces n) (Sym v) := by
    intro q h
    apply mem_plist.mpr
    refine ⟨all_faces_complete q,?_⟩
    rcases List.mem_append.mp h with h | h
    · exact stays q h
    · exact fresh q h
  have news : (base ++ ys).length ≤ Score (AllFaces n) (Sym v) :=
    List.Nodup.length_le_of_subset nd incl
  have pos : 0 < xs.length := List.length_pos_of_mem (mem_shape.mpr ⟨rfl,rfl⟩ : p ∈ xs)
  have ratio : xs.length * (b-a) = ys.length * (a+1) := shift_shape_count n a b
  have gain : xs.length < ys.length := by
    apply Nat.lt_of_mul_lt_mul_right (a := a+1)
    rw [← ratio]
    exact Nat.mul_lt_mul_of_pos_left width pos
  have e : old.length = Score (AllFaces n) (Sym u) := rfl
  have contradiction := opt v
  rw [List.length_append] at news
  omega

theorem optimal_upper_run_cap {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (p : Face n) (hp : Prime (Sym u) p) :
    n - Lo p ≤ 2 * (n - Hi p) + 1 := by
  have refOpt : SymOptimal (AllFaces n) (fun k => u (n-k)) := by
    intro v
    rw [← refl_sym, refl_score _ (all_faces_nodup n) all_faces_complete]
    exact opt v
  have rp : Prime (Sym (fun k => u (n-k))) (NegFace p) := by
    rw [← refl_sym]
    exact prime_reflect.mpr hp
  simpa only [hi_neg_face,lo_neg_face] using optimal_lower_run_cap _ refOpt _ rp

theorem symOptimal_runCap {n : Nat} {u : Nat → Prop} (opt : SymOptimal (AllFaces n) u) : RunCap (n := n) u := by
  intro p hp
  exact ⟨optimal_lower_run_cap u opt p hp,optimal_upper_run_cap u opt p hp⟩

/-- Every symmetric optimum is stable under two arbitrary deletions. -/
theorem symmetric_optimum_two_drop {n : Nat} (hn : 5 ≤ n) (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (x y : Vertex n) :
    PrimeCount (DropTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) :=
  two_drop_noninc_of_cap hn u (symOptimal_runCap opt) x y

#print axioms symmetric_optimum_two_drop
#print axioms symOptimal_runCap
#print axioms optimal_lower_run_cap
#print axioms optimal_upper_run_cap

end PrimeFlip

namespace PrimeFlip

theorem fits_facet_iff {n : Nat} {p : Face n} {z : Vertex n} {i : Fin n} {b : Bool}
    (hf : p i = none) : Fits (Facet p i b) z ↔ Fits p z ∧ z i = b := by
  constructor
  · intro h
    refine ⟨?_,h i b (by simp [Facet])⟩
    intro j c hj
    have ne : j ≠ i := by intro e; subst j; simp [hf] at hj
    exact h j c (by simpa [Facet,ne] using hj)
  · rintro ⟨h,e⟩ j c hj
    by_cases ne : j = i
    · subst j
      simpa [Facet] using e.trans (Option.some.inj (by simpa [Facet] using hj))
    · exact h j c (by simpa [Facet,ne] using hj)

inductive MixedCharge {n : Nat} (u : Nat → Prop) (x y : Vertex n) (q r : Face n) : Prop
  | boundary (i : Fin n) (hf : r i = none)
      (hp : Prime (Add (Sym u) x) r) (hb : Lo r = 0 ∨ Hi r = n)
      (dy : Fits r y) (he : q = Facet r i (!y i))
  | inserted (p : Face n) (i : Fin n) (hf : p i = none)
      (hp : Prime (Add (Sym u) x) p) (hx : Fits p x)
      (hr : r = Facet p i (!x i))
      (kind : (q = p ∧ ¬Fits p y) ∨ (q = Facet p i (!y i) ∧ Fits p y))

theorem mixed_charge_exists {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (fx : ¬u (Rank x))
    (neighbor : (0 < Rank x ∧ u (Rank x-1)) ∨ (Rank x < n ∧ u (Rank x+1)))
    (hnew : Prime (Drop (Add (Sym u) x) y) q) (hold : ¬ Prime (Sym u) q) :
    ∃ r, Prime (Sym u) r ∧ ¬ Prime (Drop (Add (Sym u) x) y) r ∧ MixedCharge u x y q r := by
  classical
  obtain ⟨hin,exy⟩ := imp_drop_iff.mp hnew.1
  by_cases hx : Fits q x
  · by_cases hq : Prime (Add (Sym u) x) q
    · have free : ∃ i, q i = none := by
        apply Classical.byContradiction
        intro no
        exact singleton_new_add_not_prime hq hx (fun i hi => no ⟨i,hi⟩) neighbor
      obtain ⟨i,hi⟩ := free
      let r := Facet q i (!x i)
      refine ⟨r,new_add_old_facet fx hq hx i hi,?_,MixedCharge.inserted q i hi hq hx rfl
        (Or.inl ⟨rfl,exy⟩)⟩
      intro hr
      have he : r i = some (!x i) := by simp [r,Facet]
      apply hr.2 i (!x i) he
      simpa [r,relax_facet_free _ hi] using hnew.1
    · obtain ⟨i,_,hy,hp,eq,_⟩ := new_prime_on_drop hnew hq
      let p := Relax q i
      have hi : p i = none := by simp [p,Relax]
      have hpx : Fits p x := fits_relax i hx
      have eq' : q = Facet p i (!y i) := eq
      have opp : y i = !x i := by
        have t := (fits_facet_iff hi).mp (eq' ▸ hx)
        have td := t.2
        rw [td, Bool.not_not]
      let r := Facet p i (!x i)
      refine ⟨r,new_add_old_facet fx hp hpx i hi,?_,MixedCharge.inserted p i hi hp hpx rfl
        (Or.inr ⟨eq',hy⟩)⟩
      exact fun h => (imp_drop_iff.mp h.1).2 ((fits_facet_iff hi).mpr ⟨hy,opp⟩)
  · have cov : Imp (Sym u) q := (imp_unchanged_of_not_fits_add hx).mp hin
    have oldDrop : Prime (Drop (Sym u) y) q := by
      refine ⟨imp_drop_iff.mpr ⟨cov,exy⟩,?_⟩
      intro i b hb h
      apply hnew.2 i b hb
      exact fun z hz => ⟨(h z hz).1,Or.inr (h z hz).2⟩
    have notAdded : ¬ Prime (Add (Sym u) x) q := by
      intro h
      exact hold ⟨cov,fun i b hb ho => h.2 i b hb (fun z hz => Or.inr (ho z hz))⟩
    obtain ⟨p,i,hp,hy,hi,hb,he⟩ := lower_or_upper_of_new_drop oldDrop hold
    obtain ⟨j,_,_,hej,_,unique⟩ := new_prime_on_drop hnew notAdded
    have e : Relax q i = p := by rw [he,relax_facet_free _ hi]
    have eqi : q i = some (!y i) := by simp [he,Facet]
    have same : i = j := by
      apply unique i (!y i) eqi
      rw [e]
      exact fun z hz => Or.inr (hp.1 z hz)
    have hpa : Prime (Add (Sym u) x) p := by simpa [← e,same] using hej
    refine ⟨p,hp,fun h => (imp_drop_iff.mp h.1).2 hy,?_⟩
    exact MixedCharge.boundary i hi hpa hb hy he

theorem inserted_facet_not_prime {n : Nat} {u : Nat → Prop} {x : Vertex n}
    {p : Face n} {i : Fin n} (hf : p i = none) (hq : Imp (Add (Sym u) x) p) :
    ¬ Prime (Add (Sym u) x) (Facet p i (!x i)) := by
  intro hp
  apply hp.2 i (!x i) (by simp [Facet])
  rwa [relax_facet_free _ hf]

theorem mixed_charge_unique {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q a r : Face n}
    (fx : ¬u (Rank x)) (cap : RunCap (n := n) u)
    (hr : Prime (Sym u) r) (c : MixedCharge u x y q r) (d : MixedCharge u x y a r) :
    q = a := by
  cases c with
  | boundary i hi hp hb _ hq =>
    cases d with
    | boundary j hj _ _ _ ha =>
      have ej : i = j := by
        apply Classical.byContradiction
        intro nej
        have lower := width_free_pair hi hj nej
        have upper := cap_boundary_width cap hr hb
        omega
      simpa [ej,ha] using hq
    | inserted p j hj hp' _ hpr _ =>
      rw [hpr] at hp
      exact False.elim (inserted_facet_not_prime hj hp'.1 hp)
  | inserted p i hi hp hx hpr hq =>
    cases d with
    | boundary j hj hp' hb' hy ha =>
      rw [hpr] at hp'
      exact False.elim (inserted_facet_not_prime hi hp.1 hp')
    | inserted t j hj ht hxt htr ha =>
      have epi : Relax r i = p := by rw [hpr,relax_facet_free _ hi]
      have etj : Relax r j = t := by rw [htr,relax_facet_free _ hj]
      have eqij : i = j :=
        unique_parent_containing_vertex (fun h => fx (hr.1 x h))
          (epi.symm ▸ hx) (etj.symm ▸ hxt)
      have ept : p = t := epi.symm.trans (eqij ▸ etj)
      subst j
      subst t
      rcases hq with ⟨eq, h0⟩ | ⟨eq,h0⟩
      · rcases ha with ⟨ea,h1⟩ | ⟨ea,h1⟩
        · exact eq.trans ea.symm
        · exact False.elim (h0 h1)
      · rcases ha with ⟨ea,h1⟩ | ⟨ea,h1⟩
        · exact False.elim (h1 h0)
        · exact eq.trans ea.symm

/-- At any symmetric optimum, inserting a false vertex and deleting an
arbitrary vertex cannot improve the number of primes. -/
theorem symmetric_optimum_mixed_edit {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (x y : Vertex n) (fx : ¬u (Rank x)) :
    PrimeCount (Drop (Add (Sym u) x) y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  let a := Drop (Add (Sym u) x) y
  let b := Sym (n := n) u
  have neighbor := optimal_neighbor (AllFaces n) (all_faces_nodup n) all_faces_complete u opt x fx
  have cap := symOptimal_runCap opt
  have ex (q : Face n) (hc : Prime a q ∧ ¬ Prime b q) :=
    mixed_charge_exists fx neighbor hc.1 hc.2
  let g (q : Face n) : Face n := if h : Prime a q ∧ ¬ Prime b q then Classical.choose (ex q h) else q
  have mapped (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) ∧ MixedCharge u x y q (g q) := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb⟩
    simpa [g,h] using Classical.choose_spec (ex q h)
  have map (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) :=
    ⟨(mapped q ha hb).1,(mapped q ha hb).2.1⟩
  have inject (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q)
      (r : Face n) (ha' : Prime a r) (hb' : ¬ Prime b r) (he : g q = g r) : q = r := by
    have h := (mapped r ha' hb').2.2
    rw [← he] at h
    exact mixed_charge_unique fx cap (map q ha hb).1 (mapped q ha hb).2.2 h
  exact score_by_map_le (AllFaces n) (all_faces_nodup n) all_faces_complete (Blend b g)
    (blend_map g map) (blend_inj g map inject)

#print axioms mixed_charge_exists
#print axioms mixed_charge_unique
#print axioms symmetric_optimum_mixed_edit

end PrimeFlip

namespace PrimeFlip

theorem optimum_forbids_shape_gain {n : Nat} (u v : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (a b c d : Nat)
    (oldGood : ∀ q ∈ ShapeFaces n a b, Prime (Sym u) q)
    (keep : ∀ q, Prime (Sym u) q → q ∉ ShapeFaces n a b → Prime (Sym v) q)
    (newGood : ∀ q ∈ ShapeFaces n c d, Prime (Sym v) q)
    (disjoint : ∀ q ∈ ShapeFaces n c d, ¬ Prime (Sym u) q)
    (gain : (ShapeFaces n a b).length < (ShapeFaces n c d).length) : False := by
  classical
  let old := PList (AllFaces n) (Sym u)
  let g : Face n → Bool := fun q => decide (Lo q = a ∧ Hi q = b)
  let base := old.filter (fun q => !g q)
  let xs := ShapeFaces n a b
  let ys := ShapeFaces n c d
  have eold : old.filter g = xs := by
    change (PList (AllFaces n) (Sym u)).filter g = ShapeFaces n a b
    unfold PList ShapeFaces
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    by_cases h : Lo q = a ∧ Hi q = b
    · have good := oldGood q (mem_shape.mpr h)
      simp [g,h,good]
    · simp [g,h]
  have sumold : xs.length + base.length = old.length := by
    rw [← eold]
    exact filter_length_partition old g
  have ndBase : base.Nodup :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (all_faces_nodup n))
  have nd : (base ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨ndBase,shape_nodup n c d,?_⟩
    intro q h r k e
    subst r
    exact disjoint q k (mem_plist.mp (List.mem_filter.mp h).1).2
  have incl : base ++ ys ⊆ PList (AllFaces n) (Sym v) := by
    intro q h
    apply mem_plist.mpr
    refine ⟨all_faces_complete q,?_⟩
    rcases List.mem_append.mp h with h | h
    · have both := List.mem_filter.mp h
      apply keep q (mem_plist.mp both.1).2
      intro hMem
      have bad := both.2
      simp [g, (mem_shape.mp hMem).1,(mem_shape.mp hMem).2] at bad
    · exact newGood q h
  have newBound : (base ++ ys).length ≤ Score (AllFaces n) (Sym v) :=
    List.Nodup.length_le_of_subset nd incl
  have e : old.length = Score (AllFaces n) (Sym u) := rfl
  have order := opt v
  rw [List.length_append] at newBound
  change xs.length < ys.length at gain
  omega

/-- A singleton true run immediately above an interior false rank must be
matched by a true rank below that rank in a symmetric optimum. -/
theorem singleton_upper_requires_lower {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (p : Face n) (hp : Prime (Sym u) p)
    (k : Nat) (hk : 0 < k) (lo : Lo p = k+1) (hi : Hi p = k+1) :
    u (k-1) := by
  classical
  apply Classical.byContradiction
  intro low
  obtain ⟨body,prev,next⟩ := prime_sym_iff.mp hp
  rw [lo,hi] at body
  rw [lo] at prev
  rw [hi] at next
  have f : ¬u k := by simpa using prev (by omega)
  let v : Nat → Prop := fun j => u j ∨ j = k
  refine optimum_forbids_shape_gain u v opt (k+1) (k+1) k (k+1) ?_ ?_ ?_ ?_ ?_
  · intro q h
    obtain ⟨l,r⟩ := mem_shape.mp h
    apply prime_sym_iff.mpr
    rw [l,r]
    exact ⟨body,prev,next⟩
  · intro q h hne
    obtain ⟨qt,ql,qr⟩ := prime_sym_iff.mp h
    apply prime_sym_iff.mpr
    refine ⟨fun j jl jr => Or.inl (qt j jl jr),?_,?_⟩
    · intro jl w
      rcases w with w | w
      · exact ql jl w
      · have eql : Lo q = k+1 := by omega
        have e := prime_same_run_on_overlap h hp (k:=k+1)
          (by omega) (by have xx := lo_le_hi q; omega) (by omega) (by omega)
        exact hne (mem_shape.mpr ⟨by omega,by omega⟩)
    · intro jr w
      rcases w with w | w
      · exact qr jr w
      · exact low (qt (k-1) (by have l := lo_le_hi q; omega) (by omega))
  · intro q h
    obtain ⟨l,r⟩ := mem_shape.mp h
    apply prime_sym_iff.mpr
    rw [l,r]
    refine ⟨?_,?_,?_⟩
    · intro j jl jr
      by_cases e : j = k
      · exact Or.inr e
      · exact Or.inl (body j (by omega) jr)
    · intro _ w
      rcases w with w | w
      · exact low w
      · omega
    · intro jr w
      rcases w with w | w
      · exact next jr w
      · omega
  · intro q h h0
    obtain ⟨l,r⟩ := mem_shape.mp h
    exact f ((prime_sym_iff.mp h0).1 k (by omega) (by omega))
  · have pos : 0 < (ShapeFaces n (k+1) (k+1)).length :=
      List.length_pos_of_mem (mem_shape.mpr ⟨lo,hi⟩ : p ∈ ShapeFaces n (k+1) (k+1))
    have h := shift_shape_count n k (k+1)
    rw [show k+1-k=1 by omega,Nat.mul_one] at h
    rw [h]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < k+1) pos

theorem singleton_lower_requires_upper {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (p : Face n) (hp : Prime (Sym u) p)
    (k : Nat) (hp0 : 0 < k) (hn : k < n) (lo : Lo p = k-1) (hi : Hi p = k-1) :
    u (k+1) := by
  have refOpt : SymOptimal (AllFaces n) (fun j => u (n-j)) := by
    intro v
    rw [← refl_sym, refl_score _ (all_faces_nodup n) all_faces_complete]
    exact opt v
  have rp : Prime (Sym (fun j => u (n-j))) (NegFace p) := by
    rw [← refl_sym]
    exact prime_reflect.mpr hp
  have t := singleton_upper_requires_lower _ refOpt _ rp (n-k) (by omega)
    (by rw [lo_neg_face,hi]; omega) (by rw [hi_neg_face,lo]; omega)
  have e : n-(n-k-1)=k+1 := by omega
  change u (n-(n-k-1)) at t
  rwa [e] at t

#print axioms optimum_forbids_shape_gain
#print axioms singleton_upper_requires_lower
#print axioms singleton_lower_requires_upper

end PrimeFlip

namespace PrimeFlip

theorem bool_not_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem fits_restore_bit {n : Nat} {r : Face n} {z : Vertex n} {i : Fin n} {b : Bool}
    (f : r i = some b) (h : Fits (Relax r i) z) (hb : z i = b) : Fits r z := by
  intro j c hj
  by_cases e : j = i
  · subst j
    exact hb.trans (Option.some.inj (f.symm.trans hj))
  · exact h j c (by simp [Relax,e,hj])

theorem addTwo_comm {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) :
    AddTwo f x y = AddTwo f y x := by
  funext z
  apply propext
  change (z = x ∨ z = y ∨ f z) ↔ (z = y ∨ z = x ∨ f z)
  constructor <;> rintro (a | b | c)
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  · exact Or.inr (Or.inr c)
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  · exact Or.inr (Or.inr c)

theorem single_of_double_prime_avoids {n : Nat} {f : Vertex n → Prop} {x y : Vertex n} {q : Face n}
    (h : Prime (AddTwo f x y) q) (hy : ¬Fits q y) : Prime (Add f x) q := by
  constructor
  · intro z hz
    rcases h.1 z hz with h0 | h0 | h0
    · exact Or.inl h0
    · exact False.elim (hy (h0 ▸ hz))
    · exact Or.inr h0
  · intro i b hb hi
    apply h.2 i b hb
    intro z hz
    rcases hi z hz with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inr h0)

def Unlocked {n : Nat} (u : Nat → Prop) (z : Vertex n) (r : Face n) : Prop :=
  ∃ i b, r i = some b ∧ Imp (Add (Sym u) z) (Relax r i)

theorem unlocked_parent_fits {n : Nat} {u : Nat → Prop} {z : Vertex n} {r : Face n}
    (h : Prime (Sym u) r) {i : Fin n} {b : Bool} (hb : r i = some b)
    (hi : Imp (Add (Sym u) z) (Relax r i)) : Fits (Relax r i) z := by
  apply Classical.byContradiction
  intro no
  exact h.2 i b hb ((imp_unchanged_of_not_fits_add no).mp hi)

theorem add_facet_unlocked {n : Nat} {u : Nat → Prop} {x : Vertex n} {q : Face n}
    (h : Imp (Add (Sym u) x) q) {i : Fin n} (hi : q i = none) :
    Unlocked u x (Facet q i (!x i)) := by
  refine ⟨i,!x i,by simp [Facet],?_⟩
  rwa [relax_facet_free _ hi]

theorem overlap_for_single_survivor {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (nx : ¬u (Rank x)) (ny : ¬u (Rank y))
    (h : Prime (AddTwo (Sym u) x y) q) (hx : Fits q x) (hy : ¬Fits q y)
    {i : Fin n} (hi : q i = none) (un : Unlocked u y (Facet q i (!x i))) :
    ∃ j : Fin n, i ≠ j ∧ q j = some (!y j) ∧ x i = y j ∧
      Imp (Add (Sym u) y) (Relax (Facet q i (!x i)) j) ∧
      (∀ k, x k ≠ y k ↔ k = i ∨ k = j) ∧ Rank x = Rank y := by
  classical
  let r := Facet q i (!x i)
  have eqi : Relax r i = q := relax_facet_free _ hi
  have ri : r i = some (!x i) := by simp [r,Facet]
  have qx := single_of_double_prime_avoids h hy
  have oldr := new_add_old_facet nx qx hx i hi
  obtain ⟨j,b,rj,hj⟩ := un
  have fy := unlocked_parent_fits oldr rj hj
  have ji : j ≠ i := by
    intro e
    subst j
    exact hy (eqi ▸ fy)
  have ij := Ne.symm ji
  have qj : q j = some b := by simpa [r,Facet,ji] using rj
  have xj := hx j b qj
  have hef : (Relax r j) i = some (!x i) := by
    unfold Relax
    rw [if_neg ij]
    exact ri
  have yi : y i = !x i := fy i _ hef
  have yj : y j = !b := by
    apply bool_not_of_ne
    intro e
    exact ny (oldr.1 y (fits_restore_bit rj fy e))
  have same : b = !x i := by
    apply Classical.byContradiction
    intro dif
    apply h.2 j b qj
    intro w hw
    by_cases ej : w j = b
    · have fit := fits_restore_bit qj hw ej
      rcases qx.1 w fit with ex | ez
      · exact Or.inl ex
      · exact Or.inr (Or.inr ez)
    · have er : Relax q j = Relax (Relax r j) i := by rw [← eqi,relax_comm]
      have hrw : Fits (Relax (Relax r j) i) w := er ▸ hw
      have fi : (Relax r j) i = some (!x i) := by simp [Relax,ij,ri]
      by_cases ei : w i = !x i
      · rcases hj w (fits_restore_bit fi hrw ei) with ey | ez
        · exact Or.inr (Or.inl ey)
        · exact Or.inr (Or.inr ez)
      · have hv : Fits r (Twist w i j) := by
          intro k c hk
          by_cases ki : k = i
          · subst k
            have ec : (!x i) = c := Option.some.inj (ri.symm.trans hk)
            rw [twist_left _ ij,← ec]
            have a := bool_not_of_ne ej
            have d := bool_not_of_ne dif
            rwa [d,Bool.not_not] at a
          · by_cases kj : k = j
            · subst k
              have ec : b = c := Option.some.inj (rj.symm.trans hk)
              rw [twist_right,← ec]
              have e := bool_not_of_ne ei
              rw [Bool.not_not] at e
              have b' := bool_not_of_ne dif
              rw [Bool.not_not] at b'
              exact e.trans b'.symm
            · rw [twist_else _ ki kj]
              exact hrw k c (by simp [Relax,ki,kj,hk])
        have t := oldr.1 _ hv
        exact Or.inr (Or.inr (by simpa [Sym,twist_rank w ij] using t))
  have xy : x i = y j := by rw [yj,same,Bool.not_not]
  have dz (k : Fin n) (ki : k ≠ i) (kj : k ≠ j) : x k = y k := by
    cases e : r k with
    | none =>
      have fq : q k = none := by simpa [r,Facet,ki] using e
      have fR : (Relax r j) k = none := by simp [Relax,kj,e]
      have aux := new_add_free_bits_equal nx qx.1 hx fq hi
      have auy := new_add_free_bits_equal ny hj fy fR (by simp [Relax] : (Relax r j) j = none)
      exact aux.trans (xy.trans auy.symm)
    | some c =>
      have a := hx k c (by simpa [r,Facet,ki] using e)
      have fe : (Relax r j) k = some c := by
        unfold Relax
        rw [if_neg kj]
        exact e
      have b := fy k c fe
      exact a.trans b.symm
  have yr : y = Twist x i j := by
    funext k
    by_cases ki : k = i
    · subst k
      rw [twist_left _ ij,yi,xj,same]
    · by_cases kj : k = j
      · subst k
        rw [twist_right,xy]
      · rw [twist_else _ ki kj]
        exact (dz k ki kj).symm
  have diffi : x i ≠ y i := by rw [yi]; cases x i <;> decide
  have diffj : x j ≠ y j := by rw [xj,yj]; cases b <;> decide
  refine ⟨j,ij,?_,xy,hj,?_,?_⟩
  · simpa [yj] using qj
  · intro k
    constructor
    · intro hne
      by_cases ki : k = i
      · exact Or.inl ki
      · by_cases kj : k = j
        · exact Or.inr kj
        · exact False.elim (hne (dz k ki kj))
    · rintro (rfl | rfl)
      · exact diffi
      · exact diffj
  · rw [yr,twist_rank _ ij]

#print axioms overlap_for_single_survivor

end PrimeFlip

namespace PrimeFlip

theorem width_sole_free {n : Nat} {q : Face n} {i : Fin n} (hf : q i = none)
    (only : ∀ j, q j = none → j = i) : Hi q = Lo q+1 := by
  have eq : HiV q = Put (LoV q) i true := by
    funext j
    by_cases jI : j = i
    · subst j
      simp [HiV,Put,hf]
    · cases e : q j with
      | none => exact False.elim (jI (only j e))
      | some b => cases b <;> simp [HiV,LoV,Put,e,jI]
  have h := rank_put (LoV q) i true
  rw [← eq] at h
  simpa [Hi,Lo,LoV,hf,Bit] using h

theorem sole_free_overlap_impossible {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x))
    (h : Prime (AddTwo (Sym u) x y) q) (hx : Fits q x) (hy : ¬Fits q y)
    {i j : Fin n} (hi : q i = none) (only : ∀ z, q z = none → z = i)
    (ij : i ≠ j) (qj : q j = some (!y j)) (xy : x i = y j)
    (hj : Imp (Add (Sym u) y) (Relax (Facet q i (!x i)) j)) : False := by
  let r := Facet q i (!x i)
  have eqi : Relax r i = q := relax_facet_free _ hi
  have ri : r i = some (!x i) := by simp [r,Facet]
  have qx := single_of_double_prime_avoids h hy
  have oldr := new_add_old_facet nx qx hx i hi
  have xj : x j = !(x i) := by rw [xy]; exact hx j _ qj
  have narrow := width_sole_free hi only
  have low_after (xi : x i = false) : u (Rank (Put x j (x i))) := by
    have xlow : x = LoV q :=
      free_value_lo hx (fun z hz => by rw [only z hz, xi])
    have low : Rank x = Lo q := congrArg Rank xlow
    have rl := lo_facet q i (!x i) hi
    have rh := hi_facet q i (!x i) hi
    simp [xi,Bit] at rl rh
    have jtrue : x j = true := by simp [xj,xi]
    have rp := rank_put x j (x i)
    simp [xi,jtrue,Bit] at rp
    have e : Rank (Put x j (x i)) = Rank x-1 := by rw [xi]; omega
    rw [e]
    refine singleton_upper_requires_lower u opt r oldr (Rank x) (by omega) ?_ ?_
    · change Lo (Facet q i (!x i)) = Rank x + 1
      rw [xi,Bool.not_false]
      omega
    · change Hi (Facet q i (!x i)) = Rank x + 1
      rw [xi,Bool.not_false]
      omega
  have high_after (xi : x i = true) : u (Rank (Put x j (x i))) := by
    have xhi : x = HiV q :=
      free_value_hi hx (fun z hz => by rw [only z hz, xi])
    have high : Rank x = Hi q := congrArg Rank xhi
    have rl := lo_facet q i (!x i) hi
    have rh := hi_facet q i (!x i) hi
    simp [xi,Bit] at rl rh
    have jfalse : x j = false := by simp [xj,xi]
    have rp := rank_put x j (x i)
    simp [xi,jfalse,Bit] at rp
    have rn := rank_le_n (Put x j true)
    have e : Rank (Put x j (x i)) = Rank x+1 := by rw [xi]; omega
    rw [e]
    refine singleton_lower_requires_upper u opt r oldr (Rank x) (by omega) (by omega) ?_ ?_
    · change Lo (Facet q i (!x i)) = Rank x - 1
      rw [xi,Bool.not_true]
      omega
    · change Hi (Facet q i (!x i)) = Rank x - 1
      rw [xi,Bool.not_true]
      omega
  apply h.2 j (!y j) qj
  intro w hw
  by_cases wj : w j = !y j
  · rcases qx.1 w (fits_restore_bit qj hw wj) with a | b
    · exact Or.inl a
    · exact Or.inr (Or.inr b)
  · have eqr : Relax q j = Relax (Relax r j) i := by rw [← eqi,relax_comm]
    have rwf : Fits (Relax (Relax r j) i) w := eqr ▸ hw
    by_cases wi : w i = !x i
    · have rif : (Relax r j) i = some (!x i) := by
        unfold Relax
        rw [if_neg ij]
        exact ri
      rcases hj w (fits_restore_bit rif rwf wi) with a | b
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr b)
    · have ewj := bool_not_of_ne wj
      have ewi := bool_not_of_ne wi
      rw [Bool.not_not,← xy] at ewj
      rw [Bool.not_not] at ewi
      have ew : w = Put x j (x i) := by
        funext k
        by_cases kj : k = j
        · subst k
          simpa [Put] using ewj
        · by_cases ki : k = i
          · subst k
            simpa [Put,kj] using ewi
          · cases e : q k with
            | none => exact False.elim (ki (only k e))
            | some b =>
              have b0 := hw k b (by simp [Relax,kj,e])
              have b1 := hx k b e
              simpa [Put,kj] using b0.trans b1.symm
      apply Or.inr
      apply Or.inr
      rw [ew]
      change u (Rank (Put x j (x i)))
      cases xi : x i
      · simpa [xi] using low_after xi
      · simpa [xi] using high_after xi

/-- A surviving one-insertion face always has an old opposite facet that
is not simultaneously unlocked by the other insertion. -/
theorem private_charge_coord {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x)) (ny : ¬u (Rank y))
    (h : Prime (AddTwo (Sym u) x y) q) (hx : Fits q x) (hy : ¬Fits q y) :
    ∃ i : Fin n, q i = none ∧ ¬ Unlocked u y (Facet q i (!x i)) := by
  classical
  have free : ∃ i : Fin n, q i = none := by
    apply Classical.byContradiction
    intro hh
    have t := optimal_neighbor (AllFaces n) (all_faces_nodup n) all_faces_complete u opt x nx
    exact singleton_new_add_not_prime (single_of_double_prime_avoids h hy) hx
      (fun i hi => hh ⟨i,hi⟩) t
  apply Classical.byContradiction
  intro no
  have shared (i : Fin n) (hi : q i = none) : Unlocked u y (Facet q i (!x i)) := by
    apply Classical.byContradiction
    intro hn
    exact no ⟨i,hi,hn⟩
  obtain ⟨i,hi⟩ := free
  obtain ⟨j,ij,qj,xy,hj,zip,_⟩ := overlap_for_single_survivor nx ny h hx hy hi (shared i hi)
  have only (k : Fin n) (fk : q k = none) : k = i := by
    obtain ⟨a,_,_,_,_,like,_⟩ := overlap_for_single_survivor nx ny h hx hy fk (shared k fk)
    rcases (zip k).mp ((like k).mpr (Or.inl rfl)) with eq | eq
    · exact eq
    · rw [eq,qj] at fk
      contradiction
  exact sole_free_overlap_impossible opt nx h hx hy hi only ij qj xy hj

#print axioms width_sole_free
#print axioms sole_free_overlap_impossible
#print axioms private_charge_coord

end PrimeFlip

namespace PrimeFlip

def FaceIn {n : Nat} (r p : Face n) : Prop := ∀ i b, p i = some b → r i = some b

theorem face_in_fits {n : Nat} {r p : Face n} {z : Vertex n}
    (h : FaceIn r p) (hz : Fits r z) : Fits p z := by
  exact fun i b e => hz i b (h i b e)

theorem extend_prime {n : Nat} (f : Vertex n → Prop) (q : Face n) (hq : Imp f q) :
    ∃ p, FaceIn q p ∧ Prime f p := by
  let P : Nat → Prop := fun k => ∃ p : Face n, FaceIn q p ∧ Imp f p ∧ Hi p-Lo p = k
  have cap (k : Nat) (h : P k) : k ≤ n := by
    obtain ⟨p,_,_,e⟩ := h
    have b := hi_le_n p
    omega
  have has : ∃ k, P k := ⟨Hi q - Lo q,q,fun _ _ e=>e,hq,rfl⟩
  obtain ⟨k,⟨p,hp,pi,eq⟩,max⟩ := attained_max P n cap has
  refine ⟨p,hp,⟨pi,?_⟩⟩
  intro i b hi alt
  have c : FaceIn q (Relax p i) := by
    intro j d hd
    by_cases hj : j = i
    · subst j
      simp [Relax] at hd
    · exact hp j d (by simpa [Relax,hj] using hd)
  have e1 := lo_relax p i
  have e2 := hi_relax p i
  have w := lo_le_hi p
  have bound := max (Hi (Relax p i) - Lo (Relax p i)) ⟨Relax p i,c,alt,rfl⟩
  cases b <;> simp [hi] at e1 e2 <;> omega

theorem facet_faceIn {n : Nat} (p : Face n) {i : Fin n} (hf : p i = none) (b : Bool) :
    FaceIn (Facet p i b) p := by
  intro j d e
  have ne : j ≠ i := by intro h; subst j; simp [hf] at e
  simp [Facet,ne,e]

theorem faceIn_free {n : Nat} {r p : Face n} (h : FaceIn r p) {i : Fin n} (hf : r i = none) :
    p i = none := by
  cases e : p i with
  | none => rfl
  | some b => have t := h i b e; simp [hf] at t

theorem facet_comm_other {n : Nat} (p : Face n) {i j : Fin n} (hne : i ≠ j) (b c : Bool) :
    Facet (Facet p i b) j c = Facet (Facet p j c) i b := by
  funext k
  by_cases ki : k = i
  · subst k
    simp [Facet,hne]
  · by_cases kj : k = j
    · subst k
      simp [Facet,ki]
    · simp [Facet,ki,kj]

theorem twist_twice {n : Nat} (w : Vertex n) {i j : Fin n} (ij : i ≠ j) :
    Twist (Twist w i j) i j = w := by
  funext k
  by_cases ki : k = i
  · subst k
    rw [twist_left _ ij,twist_right]
  · by_cases kj : k = j
    · subst k
      rw [twist_right,twist_left _ ij]
    · rw [twist_else _ ki kj,twist_else _ ki kj]

theorem twist_relax_to_other {n : Nat} {r : Face n} {w : Vertex n} {i j : Fin n} {b : Bool}
    (ij : i ≠ j) (hi : r i = some b) (hj : r j = some b) (h : Fits (Relax r j) w) :
    Fits (Relax r i) (Twist w i j) := by
  intro k c hk
  by_cases ki : k = i
  · subst k
    simp [Relax] at hk
  · by_cases kj : k = j
    · subst k
      have e : r j = some c := by simpa [Relax,ki] using hk
      have ec := Option.some.inj (hj.symm.trans e)
      rw [twist_right,← ec]
      exact h i b (by simp [Relax,ij,hi])
    · rw [twist_else _ ki kj]
      exact h k c (by simpa [Relax,ki,kj] using hk)

theorem unlocked_lost_from_double {n : Nat} {u : Nat → Prop} {x y : Vertex n} {r : Face n}
    (h : Unlocked u x r) : ¬Prime (AddTwo (Sym u) x y) r := by
  obtain ⟨i,b,hb,hi⟩ := h
  intro hr
  apply hr.2 i b hb
  intro z hz
  rcases hi z hz with ex | e
  · exact Or.inl ex
  · exact Or.inr (Or.inr e)

theorem same_rank_joint_reserve {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (nx : ¬u (Rank x)) (ne : x ≠ y) (rk : Rank x = Rank y)
    (hx : Fits q x) (hy : Fits q y) (hq : Imp (AddTwo (Sym u) x y) q) :
    ∃ r, Prime (Sym u) r ∧ Unlocked u x r ∧ Unlocked u y r := by
  obtain ⟨i,j,ij,hi,hj,op,tw,_⟩ := joint_add_same_rank_square nx ne rk hx hy hq
  let s := Facet q j (x j)
  have xs : Fits s x := (fits_facet_iff hj).mpr ⟨hx,rfl⟩
  have noY : ¬Fits s y := by
    intro h
    have bad := ((fits_facet_iff hj).mp h).2
    rw [tw,twist_right] at bad
    exact op bad
  have sI : s i = none := by simp [s,Facet,ij,hi]
  have addS : Imp (Add (Sym u) x) s := by
    intro z hz
    rcases hq z (fits_of_facet hj hz) with ex | ey | et
    · exact Or.inl ex
    · exact False.elim (noY (ey ▸ hz))
    · exact Or.inr et
  obtain ⟨p,inc,pp⟩ := extend_prime _ _ addS
  have px := face_in_fits inc xs
  have pi := faceIn_free inc sI
  have pj : p j = some (x j) := by
    cases e : p j with
    | none => exact False.elim (op (new_add_free_bits_equal nx pp.1 px pi e))
    | some b => rw [px j b e]
  have eb := bool_not_of_ne (Ne.symm op)
  let r := Facet p i (!x i)
  have ir : r i = some (!x i) := by simp [r,Facet]
  have jr : r j = some (!x i) := by simp [r,Facet,Ne.symm ij,pj,eb]
  have eq : Relax r i = p := relax_facet_free _ pi
  refine ⟨r,new_add_old_facet nx pp px i pi,add_facet_unlocked pp.1 pi,?_⟩
  refine ⟨j,!x i,jr,?_⟩
  intro w hw
  have twist := twist_relax_to_other ij ir jr hw
  rw [eq] at twist
  rcases pp.1 _ twist with e | e
  · exact Or.inl (by rw [tw,← e,twist_twice _ ij])
  · exact Or.inr (by simpa [Sym,twist_rank w ij] using e)

theorem wide_joint_reserve {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q : Face n}
    (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (rk : Rank x + 2 ≤ Rank y)
    (hx : Fits q x) (hy : Fits q y) (hq : Imp (AddTwo (Sym u) x y) q) :
    ∃ r, Prime (Sym u) r ∧ Unlocked u x r ∧ Unlocked u y r := by
  classical
  obtain ⟨lx,hy'⟩ := joint_add_distinct_ranks nx ny (by omega : Rank x < Rank y) hx hy hq
  have lr : Lo q = Rank x := congrArg Rank lx
  have hr : Hi q = Rank y := congrArg Rank hy'
  have ne : x ≠ y := by intro e; rw [e] at rk; omega
  obtain ⟨i,hi,_⟩ := different_fit_needs_free hx hy ne
  have ex : ∃ j : Fin n, j ≠ i ∧ q j = none := by
    apply Classical.byContradiction
    intro no
    have h := width_sole_free hi (fun j hj => Classical.byContradiction fun nn => no ⟨j,nn,hj⟩)
    omega
  obtain ⟨j,ji,hj⟩ := ex
  have ij := Ne.symm ji
  let s := Facet q i true
  let t := Facet q j false
  let r := Facet s j false
  have sj : s j = none := by simp [s,Facet,ji,hj]
  have ti : t i = none := by simp [t,Facet,ij,hi]
  have rE : r = Facet t i true := facet_comm_other q ij _ _
  have ir : r i = some true := by rw [rE]; simp [Facet]
  have jr : r j = some false := by simp [r,Facet]
  have lx0 : x i = false := by simp [← lx,LoV,hi]
  have hy1 : y j = true := by simp [← hy',HiV,hj]
  have oldTrue : Imp (Sym u) r := by
    intro w hw
    have wh := face_in_fits (facet_faceIn q hi true)
      (face_in_fits (facet_faceIn s sj false) hw)
    rcases hq w wh with ex | ey | e
    · subst w
      exact False.elim (Bool.noConfusion (lx0.symm.trans (hw i true ir)))
    · subst w
      exact False.elim (Bool.noConfusion (hy1.symm.trans (hw j false jr)))
    · exact e
  have lr' : Lo r = Rank x+1 := by
    have a := lo_facet q i true hi
    have b := lo_facet s j false sj
    simp [Bit] at a b
    change Lo (Facet s j false) = Rank x + 1
    change Lo s = Lo q + 1 at a
    omega
  have hr' : Hi r = Rank y-1 := by
    have a := hi_facet q i true hi
    have b := hi_facet s j false sj
    simp at a b
    change Hi (Facet s j false) = Rank y-1
    change Hi s = Hi q at a
    omega
  have ar : Prime (Sym u) r := by
    apply prime_sym_iff.mpr
    refine ⟨imp_sym_iff.mp oldTrue,?_ ,?_⟩
    · intro _ h
      have e : Lo r-1=Rank x := by omega
      exact nx (e ▸ h)
    · intro _ h
      have e : Hi r+1=Rank y := by omega
      exact ny (e ▸ h)
  refine ⟨r,ar,⟨i,true,ir,?_⟩,⟨j,false,jr,?_⟩⟩
  · rw [rE,relax_facet_free _ ti]
    intro w hw
    rcases hq w (fits_of_facet hj hw) with e | e | e
    · exact Or.inl e
    · subst w
      exact False.elim (Bool.noConfusion (hy1.symm.trans (hw j false (by simp [t,Facet]))))
    · exact Or.inr e
  · change Imp (Add (Sym u) y) (Relax (Facet s j false) j)
    rw [relax_facet_free _ sj]
    intro w hw
    rcases hq w (fits_of_facet hi hw) with e | e | e
    · subst w
      exact False.elim (Bool.noConfusion (lx0.symm.trans (hw i true (by simp [s,Facet]))))
    · exact Or.inl e
    · exact Or.inr e

#print axioms extend_prime
#print axioms same_rank_joint_reserve
#print axioms wide_joint_reserve

end PrimeFlip

namespace PrimeFlip

def PrivateFacet {n : Nat} (u : Nat → Prop) (x y : Vertex n)
    (keep : Face n → Prop) (q : Face n) : Prop :=
  ∃ i, q i = none ∧ ¬Unlocked u y (Facet q i (!x i)) ∧ keep (Facet q i (!x i))

theorem adjacent_outward_prime {n : Nat} {u : Nat → Prop} {x y : Vertex n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x)) (ny : ¬u (Rank y))
    (rk : Rank y = Rank x+1) :
    ∃ p : Face n, ∃ i j : Fin n, i ≠ j ∧ p i = none ∧ p j = none ∧
      Prime (Add (Sym u) x) p ∧ Fits p x ∧ Hi p = Rank x := by
  classical
  have near := optimal_neighbor (AllFaces n) (all_faces_nodup n) all_faces_complete u opt x nx
  have left : 0 < Rank x ∧ u (Rank x-1) := by
    rcases near with h | h
    · exact h
    · rw [← rk] at h
      exact False.elim (ny h.2)
  obtain ⟨i,xi⟩ := something_of_rank_pos x left.1
  let s := Relax (fun j => some (x j)) i
  have si : s i = none := by simp [s,Relax]
  have sx : Fits s x := fits_relax i (fun _ _ h => Option.some.inj h)
  have sole (j : Fin n) (h : s j = none) : j = i := by
    apply Classical.byContradiction
    intro ne
    simp [s,Relax,ne] at h
  have narrow := width_sole_free si sole
  have src : Imp (Add (Sym u) x) s := by
    intro z hz
    by_cases eq : z = x
    · exact Or.inl eq
    · right
      have mod := fits_agree_outside_sole_free si (by omega : Hi s ≤ Lo s+1) sx hz (Ne.symm eq)
      have ze : z = Put x i false := by
        funext j
        by_cases e : j = i
        · subst j
          have w := mod i (!x i) (by simp [Facet])
          simpa [Put,xi] using w
        · have w : z j = x j := hz j (x j) (by simp [s,Relax,e])
          simpa [Put,e] using w
      have rt := rank_put x i false
      simp [xi,Bit] at rt
      have eq' : Rank (Put x i false) = Rank x-1 := by omega
      simpa [Sym,ze,eq'] using left.2
  obtain ⟨p,inc,hp⟩ := extend_prime _ _ src
  have pi := faceIn_free inc si
  have hx := face_in_fits inc sx
  have hh : Hi p = Rank x := by
    have e : x = HiV p := free_value_hi hx (fun j h =>
      (new_add_free_bits_equal nx hp.1 hx h pi).trans xi)
    exact (congrArg Rank e).symm
  have more : ∃ j, j ≠ i ∧ p j = none := by
    apply Classical.byContradiction
    intro no
    have width := width_sole_free pi
      (fun j h => Classical.byContradiction (fun ne => no ⟨j,ne,h⟩))
    let r := Facet p i (!x i)
    have rPrime := new_add_old_facet nx hp hx i pi
    have l : Lo r = Rank x-1 := by
      have eq := lo_facet p i (!x i) pi
      simp [xi,Bit] at eq
      change Lo (Facet p i (!x i)) = Rank x-1
      rw [xi,Bool.not_true]
      omega
    have h : Hi r = Rank x-1 := by
      have eq := hi_facet p i (!x i) pi
      simp [xi] at eq
      change Hi (Facet p i (!x i)) = Rank x-1
      rw [xi,Bool.not_true]
      omega
    have hn := rank_le_n y
    have gain := singleton_lower_requires_upper u opt r rPrime (Rank x) left.1 (by omega) l h
    exact ny (rk.symm ▸ gain)
  obtain ⟨j,ji,hj⟩ := more
  exact ⟨p,i,j,Ne.symm ji,pi,hj,hp,hx,hh⟩

theorem outward_facet_not_unlocked_above {n : Nat} {u : Nat → Prop} {x y : Vertex n} {p : Face n}
    (nx : ¬u (Rank x)) (rk : Rank y = Rank x+1)
    (pp : Prime (Add (Sym u) x) p) (hx : Fits p x) (hh : Hi p = Rank x)
    {i : Fin n} (pi : p i = none) : ¬Unlocked u y (Facet p i (!x i)) := by
  let r := Facet p i (!x i)
  have xr : x i = true := by rw [rank_at_high hx hh.symm]; simp [HiV,pi]
  have hr := new_add_old_facet nx pp hx i pi
  have rr : Hi r+1 = Hi p := by
    have e := hi_facet p i (!x i) pi
    simpa [r,xr] using e
  rintro ⟨j,b,jr,hj⟩
  have fy := unlocked_parent_fits hr jr hj
  have bound := (rank_fits fy).2
  have upper : Hi (Relax r j) ≤ Hi r+1 := by
    have relax := hi_relax r j
    split at relax <;> omega
  have impossible : Rank y ≤ Hi p := Nat.le_trans bound (Nat.le_trans upper (Nat.le_of_eq rr))
  omega

theorem add_facet_parent_inj {n : Nat} {u : Nat → Prop} {x : Vertex n} {p q : Face n} {i j : Fin n}
    (nx : ¬u (Rank x)) (hf : p i = none) (hg : q j = none) (hp : Fits p x) (hq : Fits q x)
    (hr : Imp (Sym u) (Facet p i (!x i)))
    (e : Facet p i (!x i) = Facet q j (!x j)) : p = q := by
  have eqp : Relax (Facet p i (!x i)) i = p := relax_facet_free _ hf
  have eqq : Relax (Facet p i (!x i)) j = q := by rw [e,relax_facet_free _ hg]
  have eqi : i = j := unique_parent_containing_vertex (fun h => nx (hr x h))
    (eqp.symm ▸ hp) (eqq.symm ▸ hq)
  subst j
  exact eqp.symm.trans eqq

theorem adjacent_joint_reserve {n : Nat} {u : Nat → Prop} {x y : Vertex n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x)) (ny : ¬u (Rank y))
    (rk : Rank y = Rank x+1) :
    ∃ r, Prime (Sym u) r ∧ ¬Prime (AddTwo (Sym u) x y) r ∧
      (∀ q, Prime (AddTwo (Sym u) x y) q → Fits q x → ¬Fits q y →
        PrivateFacet u x y (fun t => t ≠ r) q) ∧
      (∀ q, Prime (AddTwo (Sym u) y x) q → Fits q y → ¬Fits q x →
        PrivateFacet u y x (fun t => t ≠ r) q) := by
  classical
  obtain ⟨p,i,j,ij,pi,pj,pp,px,hh⟩ := adjacent_outward_prime opt nx ny rk
  let r := Facet p i (!x i)
  have oldR := new_add_old_facet nx pp px i pi
  have rSafe := outward_facet_not_unlocked_above nx rk pp px hh pi
  refine ⟨r,oldR,unlocked_lost_from_double (add_facet_unlocked pp.1 pi),?_,?_⟩
  · intro q hqx hfx hfy
    obtain ⟨k,qk,un⟩ := private_charge_coord opt nx ny hqx hfx hfy
    by_cases e : Facet q k (!x k) = r
    · have eq := add_facet_parent_inj nx pi qk px hfx oldR.1 e.symm
      subst q
      refine ⟨j,pj,outward_facet_not_unlocked_above nx rk pp px hh pj,?_⟩
      intro same
      have t := congrArg (fun w : Face n => w i) same
      simp [Facet,r,pi,ij] at t
    · exact ⟨k,qk,un,e⟩
  · intro q hqy hfy hfx
    obtain ⟨k,qk,un⟩ := private_charge_coord opt ny nx hqy hfy hfx
    refine ⟨k,qk,un,?_⟩
    intro e
    have uf := add_facet_unlocked (single_of_double_prime_avoids hqy hfx).1 qk
    rw [e] at uf
    exact rSafe uf

#print axioms adjacent_outward_prime
#print axioms outward_facet_not_unlocked_above
#print axioms adjacent_joint_reserve

end PrimeFlip

namespace PrimeFlip

inductive TwoAddCharge {n : Nat} (u : Nat → Prop) (x y : Vertex n)
    (keep : Face n → Prop) (q r : Face n) : Prop
  | onlyX (i : Fin n) (hi : q i = none) (hx : Fits q x) (hy : ¬Fits q y)
      (h : r = Facet q i (!x i)) (un : ¬Unlocked u y r) (ok : keep r)
  | onlyY (i : Fin n) (hi : q i = none) (hy : Fits q y) (hx : ¬Fits q x)
      (h : r = Facet q i (!y i)) (un : ¬Unlocked u x r) (ok : keep r)
  | joint (hx : Fits q x) (hy : Fits q y) (reserved : ¬keep r)

theorem joint_unique {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q p : Face n}
    (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (nne : x ≠ y)
    (xq : Fits q x) (yq : Fits q y) (qp : Imp (AddTwo (Sym u) x y) q)
    (xp : Fits p x) (yp : Fits p y) (pp : Imp (AddTwo (Sym u) x y) p) : q = p := by
  rcases Nat.lt_trichotomy (Rank x) (Rank y) with l | e | g
  · exact joint_add_distinct_ranks_unique nx ny l xq yq qp xp yp pp
  · exact joint_add_same_rank_unique nx nne e xq yq qp xp yp pp
  · rw [addTwo_comm] at qp pp
    exact joint_add_distinct_ranks_unique ny nx g yq xq qp yp xp pp

theorem both_sides_charge_unique {n : Nat} {u : Nat → Prop} {x y : Vertex n} {q p r : Face n}
    {keep : Face n → Prop} (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (ne : x ≠ y)
    (hr : Prime (Sym u) r)
    (hq : Prime (AddTwo (Sym u) x y) q) (hp : Prime (AddTwo (Sym u) x y) p)
    (c : TwoAddCharge u x y keep q r) (d : TwoAddCharge u x y keep p r) : q = p := by
  cases c with
  | onlyX i hi hx hy he un ok =>
    cases d with
    | onlyX j hj hxp hyp ep unp okp =>
      rw [he] at hr
      exact add_facet_parent_inj nx hi hj hx hxp hr.1 (he.symm.trans ep)
    | onlyY j hj hyp hxp ep unp okp =>
      rw [addTwo_comm] at hp
      have t := add_facet_unlocked (single_of_double_prime_avoids hp hxp).1 hj
      exact False.elim (un (ep.symm ▸ t))
    | joint hxp hyp forb =>
      exact False.elim (forb ok)
  | onlyY i hi hy hx he un ok =>
    cases d with
    | onlyX j hj hxp hyp ep unp okp =>
      have t := add_facet_unlocked (single_of_double_prime_avoids hp hyp).1 hj
      exact False.elim (un (ep.symm ▸ t))
    | onlyY j hj hyp hxp ep unp okp =>
      rw [he] at hr
      exact add_facet_parent_inj ny hi hj hy hyp hr.1 (he.symm.trans ep)
    | joint hxp hyp forb =>
      exact False.elim (forb ok)
  | joint hx hy forb =>
    cases d with
    | onlyX j hj hxp hyp ep unp okp =>
      exact False.elim (forb okp)
    | onlyY j hj hyp hxp ep unp okp =>
      exact False.elim (forb okp)
    | joint hxp hyp forbp =>
      exact joint_unique nx ny ne hx hy hq.1 hxp hyp hp.1

theorem two_add_of_charge_choices {n : Nat} {u : Nat → Prop} {x y : Vertex n}
    (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (ne : x ≠ y) (keep : Face n → Prop)
    (left : ∀ q, Prime (AddTwo (Sym u) x y) q → Fits q x → ¬Fits q y →
      PrivateFacet u x y keep q)
    (right : ∀ q, Prime (AddTwo (Sym u) y x) q → Fits q y → ¬Fits q x →
      PrivateFacet u y x keep q)
    (joint : ∀ q, Prime (AddTwo (Sym u) x y) q → Fits q x → Fits q y →
      ∃ r, Prime (Sym u) r ∧ ¬ Prime (AddTwo (Sym u) x y) r ∧ ¬keep r) :
    PrimeCount (AddTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  let a := AddTwo (Sym u) x y
  let b := Sym (n := n) u
  have ex (q : Face n) (hc : Prime a q ∧ ¬ Prime b q) :
      ∃ r, Prime b r ∧ ¬ Prime a r ∧ TwoAddCharge u x y keep q r := by
    obtain ⟨hq,hn⟩ := hc
    by_cases xq : Fits q x <;> by_cases yq : Fits q y
    · obtain ⟨r,hr,forb,nok⟩ := joint q hq xq yq
      exact ⟨r,hr,forb,TwoAddCharge.joint xq yq nok⟩
    · obtain ⟨i,hi,nun,ok⟩ := left q hq xq yq
      have pf := single_of_double_prime_avoids hq yq
      exact ⟨Facet q i (!x i),new_add_old_facet nx pf xq i hi,
        unlocked_lost_from_double (add_facet_unlocked pf.1 hi),
        TwoAddCharge.onlyX i hi xq yq rfl nun ok⟩
    · have hq' : Prime (AddTwo (Sym u) y x) q := by rw [addTwo_comm]; exact hq
      obtain ⟨i,hi,nun,ok⟩ := right q hq' yq xq
      have pf := single_of_double_prime_avoids hq' xq
      refine ⟨Facet q i (!y i),new_add_old_facet ny pf yq i hi,?_ ,
        TwoAddCharge.onlyY i hi yq xq rfl nun ok⟩
      rw [show a = AddTwo (Sym u) y x from addTwo_comm _ _ _]
      exact unlocked_lost_from_double (add_facet_unlocked pf.1 hi)
    · exfalso
      apply hn
      constructor
      · intro z hz
        rcases hq.1 z hz with (e | e | e)
        · exact False.elim (xq (e ▸ hz))
        · exact False.elim (yq (e ▸ hz))
        · exact e
      · intro i b hb ho
        exact hq.2 i b hb (fun z hz => Or.inr (Or.inr (ho z hz)))
  let g (q : Face n) : Face n := if h : Prime a q ∧ ¬ Prime b q then Classical.choose (ex q h) else q
  have mapped (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) ∧ TwoAddCharge u x y keep q (g q) := by
    have h : Prime a q ∧ ¬ Prime b q := ⟨ha,hb⟩
    simpa [g,h] using Classical.choose_spec (ex q h)
  have map (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q) :
      Prime b (g q) ∧ ¬ Prime a (g q) :=
    ⟨(mapped q ha hb).1,(mapped q ha hb).2.1⟩
  have inject (q : Face n) (ha : Prime a q) (hb : ¬ Prime b q)
      (r : Face n) (ha' : Prime a r) (hb' : ¬ Prime b r) (he : g q = g r) : q = r := by
    have h := (mapped r ha' hb').2.2
    rw [← he] at h
    exact both_sides_charge_unique nx ny ne (map q ha hb).1 ha ha' (mapped q ha hb).2.2 h
  exact score_by_map_le (AllFaces n) (all_faces_nodup n) all_faces_complete (Blend b g)
    (blend_map g map) (blend_inj g map inject)

theorem two_add_of_shared_reserve {n : Nat} {u : Nat → Prop} {x y : Vertex n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (ne : x ≠ y)
    (r : Face n) (hr : Prime (Sym u) r) (hx : Unlocked u x r) (hy : Unlocked u y r) :
    PrimeCount (AddTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) := by
  apply two_add_of_charge_choices nx ny ne (fun q => q ≠ r)
  · intro q hq xq yq
    obtain ⟨i,hi,un⟩ := private_charge_coord opt nx ny hq xq yq
    exact ⟨i,hi,un,fun e => un (e.symm ▸ hy)⟩
  · intro q hq yq xq
    obtain ⟨i,hi,un⟩ := private_charge_coord opt ny nx hq yq xq
    exact ⟨i,hi,un,fun e => un (e.symm ▸ hx)⟩
  · exact fun _ _ _ _ => ⟨r,hr,unlocked_lost_from_double hx,fun bad => bad rfl⟩

theorem ordered_two_add_noninc {n : Nat} {u : Nat → Prop} {x y : Vertex n}
    (opt : SymOptimal (AllFaces n) u) (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) (ne : x ≠ y)
    (rank : Rank x ≤ Rank y) :
    PrimeCount (AddTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  by_cases joint : ∃ q, Prime (AddTwo (Sym u) x y) q ∧ Fits q x ∧ Fits q y
  · obtain ⟨q,hq,xq,yq⟩ := joint
    by_cases rk : Rank x = Rank y
    · obtain ⟨r,hr,ux,uy⟩ := same_rank_joint_reserve nx ne rk xq yq hq.1
      exact two_add_of_shared_reserve opt nx ny ne r hr ux uy
    · by_cases adj : Rank y = Rank x+1
      · obtain ⟨r,old,lost,xKeep,yKeep⟩ := adjacent_joint_reserve opt nx ny adj
        apply two_add_of_charge_choices nx ny ne (fun p => p ≠ r) xKeep yKeep
        exact fun _ _ _ _ => ⟨r,old,lost,fun nope => nope rfl⟩
      · have wide : Rank x + 2 ≤ Rank y := by omega
        obtain ⟨r,hr,ux,uy⟩ := wide_joint_reserve nx ny wide xq yq hq.1
        exact two_add_of_shared_reserve opt nx ny ne r hr ux uy
  · apply two_add_of_charge_choices nx ny ne (fun _ => True)
    · intro q hq xq yq
      obtain ⟨i,hi,un⟩ := private_charge_coord opt nx ny hq xq yq
      exact ⟨i,hi,un,True.intro⟩
    · intro q hq yq xq
      obtain ⟨i,hi,un⟩ := private_charge_coord opt ny nx hq yq xq
      exact ⟨i,hi,un,True.intro⟩
    · exact fun q hq xq yq => False.elim (joint ⟨q,hq,xq,yq⟩)

/-- Full comparison for any two insertions into a maximizing symmetric profile. -/
theorem symmetric_optimum_two_add {n : Nat} (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (x y : Vertex n) (nx : ¬u (Rank x)) (ny : ¬u (Rank y)) :
    PrimeCount (AddTwo (Sym u) x y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  by_cases ne : x = y
  · subst y
    have e : AddTwo (Sym u) x x = Add (Sym u) x := by
      funext z
      simp [AddTwo,Add]
    rw [e]
    exact add_noninc (AllFaces n) (all_faces_nodup n) all_faces_complete u x nx
      (optimal_neighbor (AllFaces n) (all_faces_nodup n) all_faces_complete u opt x nx)
  · rcases Nat.le_total (Rank x) (Rank y) with le | ge
    · exact ordered_two_add_noninc opt nx ny ne le
    · rw [addTwo_comm]
      exact ordered_two_add_noninc opt ny nx (Ne.symm ne) ge

#print axioms two_add_of_charge_choices
#print axioms both_sides_charge_unique
#print axioms symmetric_optimum_two_add

end PrimeFlip

namespace PrimeFlip

theorem flip_as_drop_of_true {n : Nat} {f : Vertex n → Prop} {x : Vertex n} (h : f x) :
    Flip f x = Drop f x := by
  funext z
  simp [Flip,Drop,h]

theorem flip_as_add_of_false {n : Nat} {f : Vertex n → Prop} {x : Vertex n} (h : ¬f x) :
    Flip f x = Add f x := by
  funext z
  by_cases e : z = x
  · subst z
    simp [Flip,Add,h]
  · simp [Flip,Add,e]

theorem flip_twice_same {n : Nat} (f : Vertex n → Prop) (x : Vertex n) :
    Flip (Flip f x) x = f := by
  classical
  funext z
  by_cases e : z = x
  · subst z
    simp [Flip]
  · simp [Flip,e]

theorem double_drop_as_dropTwo {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) :
    Drop (Drop f x) y = DropTwo f x y := by
  funext z
  apply propext
  change (z ≠ y ∧ z ≠ x ∧ f z) ↔ (z ≠ x ∧ z ≠ y ∧ f z)
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩

theorem double_add_as_addTwo {n : Nat} (f : Vertex n → Prop) (x y : Vertex n) :
    Add (Add f x) y = AddTwo f x y := by
  funext z
  apply propext
  change (z = y ∨ z = x ∨ f z) ↔ (z = x ∨ z = y ∨ f z)
  constructor <;> rintro (a | b | c)
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  · exact Or.inr (Or.inr c)
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  · exact Or.inr (Or.inr c)

theorem drop_add_commute {n : Nat} (f : Vertex n → Prop) {x y : Vertex n} (hne : x ≠ y) :
    Add (Drop f x) y = Drop (Add f y) x := by
  funext z
  apply propext
  change (z = y ∨ (z ≠ x ∧ f z)) ↔ (z ≠ x ∧ (z = y ∨ f z))
  constructor
  · rintro (h | ⟨h,k⟩)
    · exact ⟨fun e => hne (e.symm.trans h),Or.inl h⟩
    · exact ⟨h,Or.inr k⟩
  · rintro ⟨h,k | k⟩
    · exact Or.inl k
    · exact Or.inr ⟨h,k⟩

/-- Complete radius-two stability: in dimension at least five, every
symmetric maximizer of prime subcubes is a local maximizer against toggling
any two arbitrary truth-table entries, with no symmetry/binate assumption
on the perturbed Boolean function. -/
theorem symmetric_optimum_two_flip {n : Nat} (hn : 5 ≤ n) (u : Nat → Prop)
    (opt : SymOptimal (AllFaces n) u) (x y : Vertex n) :
    PrimeCount (Flip (Flip (Sym u) x) y) ≤ PrimeCount (n := n) (Sym u) := by
  classical
  by_cases xy : x = y
  · subst y
    rw [flip_twice_same]
    exact Nat.le_refl _
  · by_cases hx : Sym u x <;> by_cases hy : Sym u y
    · have h : Drop (Sym u) x y := ⟨Ne.symm xy,hy⟩
      rw [flip_as_drop_of_true hx, flip_as_drop_of_true h, double_drop_as_dropTwo]
      exact symmetric_optimum_two_drop hn u opt x y
    · have h : ¬Drop (Sym u) x y := fun a => hy a.2
      rw [flip_as_drop_of_true hx, flip_as_add_of_false h, drop_add_commute _ xy]
      exact symmetric_optimum_mixed_edit u opt y x hy
    · have h : Add (Sym u) x y := Or.inr hy
      rw [flip_as_add_of_false hx, flip_as_drop_of_true h]
      exact symmetric_optimum_mixed_edit u opt x y hx
    · have h : ¬Add (Sym u) x y := by
        rintro (e | e)
        · exact xy e.symm
        · exact hy e
      rw [flip_as_add_of_false hx, flip_as_add_of_false h, double_add_as_addTwo]
      exact symmetric_optimum_two_add u opt x y hx hy

#print axioms symmetric_optimum_two_flip

end PrimeFlip

namespace PrimeFlipHalfDeletion

theorem two_other_members {α : Type} [DecidableEq α] (ys : List α)
    (hn : ys.Nodup) (hl : 3 ≤ ys.length) (w : α) :
    ∃ a b, a ∈ ys ∧ b ∈ ys ∧ a ≠ b ∧ a ≠ w ∧ b ≠ w := by
  cases ys with
  | nil => simp at hl
  | cons a ys =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      cases ys with
      | nil => simp at hl
      | cons c ys =>
        have outer := List.nodup_cons.mp hn
        have inner := List.nodup_cons.mp outer.2
        have ab : a ≠ b := fun e => outer.1 (e.symm ▸ List.mem_cons_self)
        have ac : a ≠ c := fun e => outer.1 (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have bc : b ≠ c := fun e => inner.1 (e.symm ▸ List.mem_cons_self)
        have aMem : a ∈ a::b::c::ys := List.mem_cons_self
        have bMem : b ∈ a::b::c::ys := List.mem_cons_of_mem _ List.mem_cons_self
        have cMem : c ∈ a::b::c::ys := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        by_cases aw : a = w
        · exact ⟨b,c,bMem,cMem,bc,fun e => ab (aw.trans e.symm),fun e => ac (aw.trans e.symm)⟩
        · by_cases bw : b = w
          · exact ⟨a,c,aMem,cMem,ac,aw,fun e => bc (bw.trans e.symm)⟩
          · exact ⟨a,b,aMem,bMem,ab,aw,bw⟩

def intersect {α : Type} [DecidableEq α] (x y : List α) : List α :=
  x.filter (fun a => decide (a ∈ y))

theorem mem_intersect {α : Type} [DecidableEq α] {x y : List α} {a : α} :
    a ∈ intersect x y ↔ a ∈ x ∧ a ∈ y := by simp [intersect]

theorem intersection_budget {α : Type} [DecidableEq α] (holes left right : List α)
    (nl : left.Nodup) (nr : right.Nodup) (il : left ⊆ holes) (ir : right ⊆ holes) :
    left.length + right.length ≤ holes.length + (intersect left right).length := by
  let out := right.filter (fun a => !(decide (a ∈ left)))
  have nr' : out.Nodup := List.Pairwise.filter _ nr
  have union : (left ++ out).Nodup := by
    refine List.nodup_append.mpr ⟨nl,nr',?_⟩
    intro a ha b hb e
    subst b
    have none := (List.mem_filter.mp hb).2
    simp [ha] at none
  have sub : left ++ out ⊆ holes := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact il h
    · exact ir (List.mem_filter.mp h).1
  have un := List.Nodup.length_le_of_subset union sub
  rw [List.length_append] at un
  have hsplit : (intersect right left).length + out.length = right.length :=
    PrimeFlip.filter_length_partition right (fun a => decide (a ∈ left))
  have orient : (intersect right left).length ≤ (intersect left right).length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ nr)
    intro a ha
    obtain ⟨r,l⟩ := mem_intersect.mp ha
    exact mem_intersect.mpr ⟨l,r⟩
  omega

/-- The two marker maps of common deletion witnesses give two distinct
coordinates of the old run width per common witness, provided there are
at least three such witnesses. No enumeration or independence assumption. -/
theorem common_witness_width {α β : Type} [DecidableEq α] [DecidableEq β]
    (w : List α) (c a e v : List β) (belongs : α → β → Prop) (low high : α → β)
    (wN : w.Nodup) (aN : a.Nodup) (w3 : 3 ≤ w.length)
    (ce : c ⊆ e) (av : a ⊆ v)
    (lowMem : ∀ h ∈ w, low h ∈ c)
    (lowOmit : ∀ h ∈ w, ¬belongs h (low h))
    (lowOther : ∀ h ∈ w, ∀ j ∈ c, j ≠ low h → belongs h j)
    (allInE : ∀ h ∈ w, ∀ j, belongs h j → j ∈ e)
    (allOfA : ∀ h ∈ w, ∀ j ∈ a, belongs h j)
    (highOut : ∀ h ∈ w, high h ∉ v)
    (highHas : ∀ h ∈ w, belongs h (high h))
    (highOnly : ∀ h ∈ w, ∀ j, belongs h j → j ∉ v → j = high h)
    (lInj : ∀ h ∈ w, ∀ k ∈ w, low h = low k → h = k)
    (hInj : ∀ h ∈ w, ∀ k ∈ w, high h = high k → h = k) :
    a.length + 2*w.length ≤ e.length := by
  have loV (h : α) (hh : h ∈ w) : low h ∈ v := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,g,hf,hg,fg,fh,gh⟩ := two_other_members w wN w3 h
    have lf : low h ≠ low f := fun x => fh (lInj h hh f hf x).symm
    have lg : low h ≠ low g := fun x => gh (lInj h hh g hg x).symm
    have fHas := lowOther f hf (low h) (lowMem h hh) lf
    have gHas := lowOther g hg (low h) (lowMem h hh) lg
    have lfFlag := highOnly f hf (low h) fHas no
    have lgFlag := highOnly g hg (low h) gHas no
    exact fg (hInj f hf g hg (lfFlag.symm.trans lgFlag))
  have aE : a ⊆ e := by
    intro j hj
    cases w with
    | nil => simp at w3
    | cons h _ =>
      exact allInE h List.mem_cons_self j (allOfA h List.mem_cons_self j hj)
  let l := w.map low
  let r := w.map high
  have memL (j : β) (hj : j ∈ l) : j ∈ e ∧ j ∈ v ∧ j ∉ a := by
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hj
    exact ⟨ce (lowMem h hh),loV h hh,fun inA => lowOmit h hh (allOfA h hh _ inA)⟩
  have memR (j : β) (hj : j ∈ r) : j ∈ e ∧ j ∉ v := by
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hj
    exact ⟨allInE h hh _ (highHas h hh),highOut h hh⟩
  have ld : l.Nodup := by
    change (w.map low).Nodup
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (R := fun x y : α => x ≠ y)
      (fun {x y} hx hy hne e => hne (lInj x hx y hy e)) wN
  have rd : r.Nodup := by
    change (w.map high).Nodup
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (R := fun x y : α => x ≠ y)
      (fun {x y} hx hy hne e => hne (hInj x hx y hy e)) wN
  have ndLR : (l++r).Nodup := by
    refine List.nodup_append.mpr ⟨ld,rd,?_⟩
    intro j lj k rk eq
    subst k
    exact (memR j rk).2 (memL j lj).2.1
  have nd : (a++(l++r)).Nodup := by
    refine List.nodup_append.mpr ⟨aN,ndLR,?_⟩
    intro j aj k kk eq
    subst k
    rcases List.mem_append.mp kk with li | ri
    · exact (memL j li).2.2 aj
    · exact (memR j ri).2 (av aj)
  have sub : a++(l++r) ⊆ e := by
    intro j hj
    rcases List.mem_append.mp hj with aj | lrj
    · exact aE aj
    · rcases List.mem_append.mp lrj with lj | rj
      · exact (memL j lj).1
      · exact (memR j rj).1
  have h := List.Nodup.length_le_of_subset nd sub
  simp only [List.length_append,l,r,List.length_map] at h
  omega

theorem half_budget_common_at_least_three {n d t j : Nat}
    (ht : 5 ≤ t) (hn : 2*t ≤ n+1) (hd : 3*d ≤ n+2) (hb : n+2 ≤ j+t+d) :
    3 ≤ j := by omega

theorem half_budget_two_orientations_impossible {n d t j : Nat}
    (hn : 2*t ≤ n+1) (hd : 3*d ≤ n+2) (hb : n+2 ≤ j+t+d) (hwidth : 2*j ≤ d) :
    False := by omega

#print axioms intersection_budget
#print axioms common_witness_width
#print axioms half_budget_common_at_least_three
#print axioms half_budget_two_orientations_impossible

/-- Abstract no-overlap theorem for lower versus upper release-witness
families in a single run, using the half-dimension deletion budget. -/
theorem half_witness_no_both {α β : Type} [DecidableEq α] [DecidableEq β]
    (holes left right : List α) (c a e v : List β)
    (belongs : α → β → Prop) (low high : α → β)
    (n t d : Nat) (nt : 2*t ≤ n+1) (t5 : 5 ≤ t)
    (dCap : 3*d ≤ n+2) (dl : a.length+d = e.length)
    (hCap : holes.length ≤ t) (markers : n+2 ≤ left.length+right.length+d)
    (nl : left.Nodup) (nr : right.Nodup) (il : left ⊆ holes) (ir : right ⊆ holes)
    (aN : a.Nodup) (ce : c ⊆ e) (av : a ⊆ v)
    (lowMem : ∀ h ∈ left, low h ∈ c)
    (lowOmit : ∀ h ∈ left, ¬belongs h (low h))
    (lowOther : ∀ h ∈ left, ∀ j ∈ c, j ≠ low h → belongs h j)
    (allInE : ∀ h ∈ left, ∀ j, belongs h j → j ∈ e)
    (allOfA : ∀ h ∈ right, ∀ j ∈ a, belongs h j)
    (highOut : ∀ h ∈ right, high h ∉ v)
    (highHas : ∀ h ∈ right, belongs h (high h))
    (highOnly : ∀ h ∈ right, ∀ j, belongs h j → j ∉ v → j = high h)
    (lInj : ∀ h ∈ left, ∀ k ∈ left, low h = low k → h = k)
    (hInj : ∀ h ∈ right, ∀ k ∈ right, high h = high k → h = k) :
    False := by
  let w := intersect left right
  have leftW (h : α) (hh : h ∈ w) : h ∈ left := (mem_intersect.mp hh).1
  have rightW (h : α) (hh : h ∈ w) : h ∈ right := (mem_intersect.mp hh).2
  have rw := intersection_budget holes left right nl nr il ir
  change left.length + right.length ≤ holes.length + w.length at rw
  have bound : n+2 ≤ w.length+t+d := by omega
  have w3 := half_budget_common_at_least_three t5 nt dCap bound
  have nw : w.Nodup := List.Pairwise.filter _ nl
  have width := common_witness_width w c a e v belongs low high nw aN w3 ce av
    (fun h hh => lowMem h (leftW h hh))
    (fun h hh => lowOmit h (leftW h hh))
    (fun h hh => lowOther h (leftW h hh))
    (fun h hh => allInE h (leftW h hh))
    (fun h hh => allOfA h (rightW h hh))
    (fun h hh => highOut h (rightW h hh))
    (fun h hh => highHas h (rightW h hh))
    (fun h hh => highOnly h (rightW h hh))
    (fun h hh k hk => lInj h (leftW h hh) k (leftW k hk))
    (fun h hh k hk => hInj h (rightW h hh) k (rightW k hk))
  exact half_budget_two_orientations_impossible nt dCap bound (by omega)

#print axioms half_witness_no_both

end PrimeFlipHalfDeletion

namespace PrimeFlipRankCap
open PrimeFlip

def total {α : Type} (xs : List α) (w : α → Nat) : Nat := (xs.map w).sum

@[simp] theorem total_nil {α : Type} (w : α → Nat) : total [] w = 0 := rfl

@[simp] theorem total_cons {α : Type} (a : α) (xs : List α) (w : α → Nat) :
    total (a::xs) w = w a + total xs w := rfl

theorem total_const {α : Type} (s : List α) (c : Nat) :
    total s (fun _ => c) = s.length*c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem total_pointwise_le {α : Type} (s : List α) (x y : α → Nat)
    (h : ∀ a ∈ s, x a ≤ y a) : total s x ≤ total s y := by
  induction s with
  | nil => simp
  | cons a s ih =>
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem total_pointwise_eq {α : Type} (s : List α) (x y : α → Nat)
    (h : ∀ a ∈ s, x a = y a) : total s x = total s y :=
  Nat.le_antisymm (total_pointwise_le s x y (fun a aS => Nat.le_of_eq (h a aS)))
    (total_pointwise_le s y x (fun a aS => Nat.le_of_eq (h a aS).symm))

theorem total_add {α : Type} (s : List α) (x y : α → Nat) :
    total s (fun a => x a+y a) = total s x + total s y := by
  induction s with
  | nil => simp
  | cons a s ih => simp +arith [ih]

theorem total_exchange {α β : Type} (s : List α) (t : List β) (z : α → β → Nat) :
    total s (fun a => total t (z a)) = total t (fun b => total s (fun a => z a b)) := by
  induction s with
  | nil => simp [total_const]
  | cons a s ih =>
    simp only [total_cons]
    rw [total_add,ih]

theorem total_filter {α : Type} (s : List α) (p : α → Bool) (w : α → Nat) :
    total (s.filter p) w = total s (fun a => if p a then w a else 0) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    cases h : p a <;> simp [h,ih]

theorem integer_weight_cover {α β : Type} (s : List α) (t : List β)
    (z : α → β → Nat) (k B : Nat) (hk : 0 < k)
    (row : ∀ a ∈ s, total t (z a) = k)
    (col : ∀ b ∈ t, total s (fun a => z a b) ≤ k*B) :
    s.length ≤ t.length*B := by
  have h : s.length*k ≤ t.length*(k*B) := calc
    s.length*k = total s (fun _ => k) := (total_const s k).symm
    _ = total s (fun a => total t (z a)) := total_pointwise_eq _ _ _ (fun a ha => (row a ha).symm)
    _ = total t (fun b => total s (fun a => z a b)) := total_exchange s t z
    _ ≤ total t (fun _ => k*B) := total_pointwise_le _ _ _ col
    _ = t.length*(k*B) := total_const t _
  apply Nat.le_of_mul_le_mul_left _ hk
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

def Below {n : Nat} (x y : Vertex n) : Prop :=
  ∀ i, x i = true → y i = true

def Restriction {n : Nat} (f : Vertex n → Prop) (y : Vertex n) : Vertex n → Prop :=
  fun x => f x ∧ Below x y

def Trim {n : Nat} (f : Vertex n → Prop) (a : Nat) : Vertex n → Prop :=
  fun x => f x ∧ Rank x < a

theorem fits_below_hiVertex {n : Nat} {q : Face n} {x : Vertex n}
    (h : Fits q x) : Below x (HiV q) := by
  intro i xi
  unfold HiV
  cases e : q i with
  | none => rfl
  | some b =>
    cases b
    · exact False.elim (Bool.noConfusion (xi.symm.trans (h i false e)))
    · rfl

theorem prime_restrict_below {n : Nat} {f : Vertex n → Prop} {q : Face n} {y : Vertex n}
    (h : Prime f q) (stays : Below (HiV q) y) : Prime (Restriction f y) q := by
  refine ⟨?_,?_⟩
  · intro x fit
    exact ⟨h.1 x fit, fun i xi => stays i (fits_below_hiVertex fit i xi)⟩
  · intro i b eq imp
    exact h.2 i b eq (fun z fit => (imp z fit).1)

theorem prime_trim_low {n : Nat} {f : Vertex n → Prop} {q : Face n} {a : Nat}
    (h : Prime f q) (stays : Hi q < a) : Prime (Trim f a) q := by
  refine ⟨?_,?_⟩
  · intro x fit
    exact ⟨h.1 x fit,Nat.lt_of_le_of_lt (rank_fits fit).2 stays⟩
  · intro i b eq imp
    exact h.2 i b eq (fun z fit => (imp z fit).1)

noncomputable def localMass {n : Nat} (f : Vertex n → Prop) (a : Nat)
    (w : Face n → Nat) (y : Vertex n) : Nat :=
  total (AllFaces n) (fun q =>
    @ite Nat (Prime (Restriction f y) q ∧ a ≤ Hi q)
      (Classical.propDecidable _) (w q) 0)

/-- Rank-ceiling weighted comparison. The incidence multiplicities and the
local integer inequality are supplied separately; the theorem transports
full primes to restrictions and isolates all leftover low ranks in Trim. -/
theorem prime_count_rank_cap_reduction {n : Nat} (f : Vertex n → Prop)
    (a : Nat) (ys : List (Vertex n)) (w : Face n → Nat) (k B : Nat) (hk : 0 < k)
    (multiplicity : ∀ q, Prime f q → a ≤ Hi q →
      (ys.filter (fun y => @decide (Below (HiV q) y) (Classical.propDecidable _))).length*w q=k)
    (clocal : ∀ y ∈ ys, localMass f a w y ≤ k*B) :
    PrimeCount f ≤ ys.length*B + PrimeCount (Trim f a) := by
  classical
  let all := AllFaces n
  let old := PList all f
  let test : Face n → Bool := fun q => decide (a ≤ Hi q)
  let high := old.filter test
  let low := old.filter (fun q => !test q)
  let z : Face n → Vertex n → Nat := fun q y => if Below (HiV q) y then w q else 0
  have split : high.length+low.length = old.length := filter_length_partition old test
  have highDef : high = all.filter (fun q => decide (Prime f q ∧ a ≤ Hi q)) := by
    change (PList all f).filter test = _
    unfold PList
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    by_cases h : Prime f q <;> by_cases g : a ≤ Hi q <;> simp [test,h,g]
  have row (q : Face n) (h : q ∈ high) : total ys (z q) = k := by
    have h0 := List.mem_filter.mp h
    have h1 := (mem_plist.mp h0.1).2
    have h2 : a ≤ Hi q := by simpa [test] using h0.2
    have eq := total_filter ys
      (fun y => @decide (Below (HiV q) y) (Classical.propDecidable _)) (fun _ => w q)
    have e : total ys (z q) =
        (ys.filter (fun y => @decide (Below (HiV q) y) (Classical.propDecidable _))).length*w q := by
      rw [← total_const]
      simpa [z] using eq.symm
    exact e.trans (multiplicity q h1 h2)
  have col (y : Vertex n) (h : y ∈ ys) : total high (fun q => z q y) ≤ k*B := by
    apply Nat.le_trans _ (clocal y h)
    unfold localMass
    rw [highDef,total_filter]
    apply total_pointwise_le
    intro q _
    by_cases qa : Prime f q ∧ a ≤ Hi q
    · by_cases qy : Below (HiV q) y
      · have rp := prime_restrict_below qa.1 qy
        simp [qa,qy,z,rp]
      · simp [qy,z]
    · simp [qa]
  have hH := integer_weight_cover high ys z k B hk row col
  have ld : low.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ (all_faces_nodup n))
  have incl : low ⊆ PList all (Trim f a) := by
    intro q h
    have ee := List.mem_filter.mp h
    obtain ⟨qall,qp⟩ := mem_plist.mp ee.1
    have lt : Hi q < a := by
      have nle : ¬a ≤ Hi q := by simpa [test] using ee.2
      omega
    exact mem_plist.mpr ⟨qall,prime_trim_low qp lt⟩
  have hL : low.length ≤ PrimeCount (Trim f a) :=
    List.Nodup.length_le_of_subset ld incl
  have h0 : old.length = PrimeCount f := rfl
  omega

def chooseNat : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => chooseNat n (k+1) + chooseNat n k

def choices {α : Type} : List α → Nat → List (List α)
  | [],0 => [[]]
  | [],_+1 => []
  | _::_,0 => [[]]
  | a::s,k+1 => choices s (k+1) ++ (choices s k).map (a::·)

theorem choices_count {α : Type} (s : List α) (k : Nat) :
    (choices s k).length = chooseNat s.length k := by
  induction s generalizing k with
  | nil => cases k <;> rfl
  | cons a s ih => cases k <;> simp [choices,chooseNat,ih]

#print axioms integer_weight_cover
#print axioms prime_count_rank_cap_reduction
#print axioms choices_count

end PrimeFlipRankCap

namespace PrimeFlipRankCap
open PrimeFlip

def PreVertex {n : Nat} (b : Bool) (x : Vertex n) : Vertex (n+1) := Fin.cases b x

def allVertices : (n : Nat) → List (Vertex n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (allVertices n).map (PreVertex false) ++ (allVertices n).map (PreVertex true)

theorem below_preVertex {n : Nat} (x : Vertex (n+1)) (b : Bool) (y : Vertex n) :
    Below x (PreVertex b y) ↔ (x 0=true → b=true) ∧ Below (Tail x) y := by
  constructor
  · intro h
    exact ⟨fun h0 => h 0 h0,fun i hi => h i.succ hi⟩
  · rintro ⟨h0,h⟩ i hi
    induction i using Fin.cases with
    | zero => exact h0 hi
    | succ i => exact h i hi

theorem rank_preVertex {n : Nat} (b : Bool) (y : Vertex n) :
    Rank (PreVertex b y) = Rank y + Bit b := by
  rw [rank_succ]
  rfl

theorem total_append {α : Type} (l r : List α) (w : α → Nat) :
    total (l++r) w = total l w + total r w := by
  simp [total,List.sum_append]

theorem total_map {α β : Type} (l : List α) (g : α → β) (w : β → Nat) :
    total (l.map g) w = total l (fun x => w (g x)) := by
  simp [total,List.map_map,Function.comp_def]

noncomputable def supersetsCount {n : Nat} (x : Vertex n) (b : Nat) : Nat :=
  total (allVertices n) (fun y =>
    @ite Nat (Below x y ∧ Rank y=b) (Classical.propDecidable _) 1 0)

theorem same_integer_indicator (p : Prop) (d1 d2 : Decidable p) :
    @ite Nat p d1 1 0 = @ite Nat p d2 1 0 :=
  congrArg (fun d => @ite Nat p d 1 0) (Subsingleton.elim _ _)

theorem supersetsCount_zero {n : Nat} (x : Vertex (n+1)) :
    supersetsCount x 0 = if x 0 then 0 else supersetsCount (Tail x) 0 := by
  classical
  unfold supersetsCount
  rw [allVertices,total_append,total_map,total_map]
  cases e : x 0 <;> simp [below_preVertex,rank_preVertex,e,Bit,total_const]
  exact total_pointwise_eq _ _ _ (fun _ _ => same_integer_indicator _ _ _)

theorem supersetsCount_succ {n : Nat} (x : Vertex (n+1)) (b : Nat) :
    supersetsCount x (b+1) =
      (if x 0 then 0 else supersetsCount (Tail x) (b+1)) + supersetsCount (Tail x) b := by
  classical
  unfold supersetsCount
  rw [allVertices,total_append,total_map,total_map]
  cases e : x 0 <;> simp [below_preVertex,rank_preVertex,e,Bit,total_const]
  · congr 1 <;> exact total_pointwise_eq _ _ _ (fun _ _ => same_integer_indicator _ _ _)
  · exact total_pointwise_eq _ _ _ (fun _ _ => same_integer_indicator _ _ _)

theorem chooseNat_zero (n : Nat) : chooseNat n 0 = 1 := by cases n <;> rfl

theorem supersetsCount_formula {n : Nat} (x : Vertex n) (b : Nat) :
    supersetsCount x b = if Rank x ≤ b then chooseNat (n-Rank x) (b-Rank x) else 0 := by
  classical
  induction n generalizing b with
  | zero =>
    cases b
    · have rz : Rank x = 0 := by have t := rank_le_n x; omega
      have h (y : Vertex 0) : Below x y := fun i => Fin.elim0 i
      have hy (y : Vertex 0) : Rank y = 0 := by have t := rank_le_n y; omega
      simp [supersetsCount,allVertices,rz,h,hy,chooseNat]
    · have rz : Rank x = 0 := by have t := rank_le_n x; omega
      have hy (y : Vertex 0) : Rank y = 0 := by have t := rank_le_n y; omega
      simp [supersetsCount,allVertices,rz,hy,chooseNat]
  | succ n ih =>
    let r := Rank (Tail x)
    have rn : r ≤ n := rank_le_n _
    cases b with
    | zero =>
      rw [supersetsCount_zero,rank_succ]
      cases e : x 0
      · simp [Bit,ih,chooseNat_zero]
      · simp [Bit]
    | succ b =>
      rw [supersetsCount_succ,rank_succ]
      cases e : x 0
      · simp only [Bool.false_eq_true,↓reduceIte,Bit,Nat.add_zero]
        rw [ih (Tail x) (b+1),ih (Tail x) b]
        change (if r≤b+1 then chooseNat (n-r) (b+1-r) else 0) +
          (if r≤b then chooseNat (n-r) (b-r) else 0) =
          if r≤b+1 then chooseNat (n+1-r) (b+1-r) else 0
        by_cases er : r ≤ b
        · have er' : r ≤ b+1 := by omega
          simp only [er,er',if_true]
          have e1 : n+1-r = (n-r)+1 := by omega
          have e2 : b+1-r = (b-r)+1 := by omega
          rw [e1,e2,chooseNat]
        · by_cases f : r ≤ b+1
          · have e0 : b+1-r=0 := by omega
            simp [er,f,e0,chooseNat_zero]
          · simp [er,f]
      · simp only [↓reduceIte,Bit,Nat.zero_add]
        rw [ih (Tail x) b]
        have e1 : n+1-(r+1) = n-r := by omega
        have e2 : b+1-(r+1) = b-r := by omega
        have e3 : r+1≤b+1 ↔ r≤b := by omega
        change (if r≤b then chooseNat (n-r) (b-r) else 0) =
          if r+1≤b+1 then chooseNat (n+1-(r+1)) (b+1-(r+1)) else 0
        simp [e1,e2,e3]

noncomputable def rankVertices (n b : Nat) : List (Vertex n) :=
  (allVertices n).filter fun y => decide (Rank y = b)

theorem rankVertices_superset_card {n : Nat} (x : Vertex n) (b : Nat) :
    ((rankVertices n b).filter (fun y =>
      @decide (Below x y) (Classical.propDecidable _))).length =
      if Rank x ≤ b then chooseNat (n-Rank x) (b-Rank x) else 0 := by
  classical
  rw [← supersetsCount_formula x b]
  unfold rankVertices supersetsCount
  rw [List.filter_filter]
  have e : (allVertices n).filter (fun y =>
      decide (Below x y) && decide (Rank y = b)) =
      (allVertices n).filter (fun y => decide (Below x y ∧ Rank y=b)) := by
    apply List.filter_congr
    intro y _
    by_cases l : Below x y <;> by_cases r : Rank y=b <;> simp [l,r]
  rw [e,← Nat.mul_one ((allVertices n).filter (fun y => decide (Below x y ∧ Rank y=b))).length]
  rw [← total_const,total_filter]
  apply total_pointwise_eq
  intro y _
  by_cases h : Below x y ∧ Rank y = b <;> simp [h]

theorem rankVertices_card (n b : Nat) : (rankVertices n b).length = chooseNat n b := by
  classical
  have e := rankVertices_superset_card (fun _ : Fin n => false) b
  have h (y : Vertex n) : Below (fun _ => false) y := fun _ h => Bool.noConfusion h
  have ft : ((rankVertices n b).filter (fun y =>
      @decide (Below (fun _ => false) y) (Classical.propDecidable _))) = rankVertices n b :=
    List.filter_eq_self.mpr (fun y _ => by simp [h])
  rw [ft] at e
  simpa [rank_all_zero] using e

def RankCapped {n : Nat} (f : Vertex n → Prop) (b : Nat) : Prop :=
  ∀ x, f x → Rank x ≤ b

/-- Full ambient weighted counting reduction with exact binomial incidence.
Only the per-b-support local inequality is an external premise. -/
theorem rank_cap_exact_incidence {n : Nat} (f : Vertex n → Prop)
    (a b : Nat) (hcap : RankCapped f b) (w : Nat → Nat) (k B : Nat) (hk : 0 < k)
    (weights : ∀ r, a ≤ r → r ≤ b → chooseNat (n-r) (b-r)*w r=k)
    (clocal : ∀ y, Rank y=b → localMass f a (fun q => w (Hi q)) y ≤ k*B) :
    PrimeCount f ≤ chooseNat n b * B + PrimeCount (Trim f a) := by
  rw [← rankVertices_card n b]
  apply prime_count_rank_cap_reduction f a (rankVertices n b) (fun q => w (Hi q)) k B hk
  · intro q pq hq
    have hb : Hi q≤b := hcap _ (pq.1 _ (hiV_fits q))
    rw [rankVertices_superset_card (HiV q) b]
    change (if Hi q≤b then chooseNat (n-Hi q) (b-Hi q) else 0)*w (Hi q) = k
    rw [if_pos hb]
    exact weights _ hq hb
  · intro y hy
    apply clocal
    simpa [rankVertices] using (List.mem_filter.mp hy).2

#print axioms supersetsCount_formula
#print axioms rankVertices_superset_card
#print axioms rankVertices_card
#print axioms rank_cap_exact_incidence

end PrimeFlipRankCap

namespace PrimeFlipChains
open PrimeFlip
open PrimeFlipRankCap

def Adjacent {n : Nat} (x y : Vertex n) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

structure MaxChain (n : Nat) where
  vertex : Nat → Vertex n
  rank_eq : ∀ k, k ≤ n → Rank (vertex k) = k
  ordered : ∀ a b, a ≤ b → b ≤ n → Below (vertex a) (vertex b)
  next : ∀ k, k < n → Adjacent (vertex k) (vertex (k+1))

def RunSaturated {n : Nat} (f : Vertex n → Prop) (c : MaxChain n) : Prop :=
  ∀ a b, a ≤ b → b ≤ n → (∀ k, a ≤ k → k ≤ b → f (c.vertex k)) →
    ∀ z, Below (c.vertex a) z → Below z (c.vertex b) → f z

def Visible {n : Nat} (c : MaxChain n) (q : Face n) : Prop :=
  LoV q = c.vertex (Lo q) ∧ HiV q = c.vertex (Hi q)

def SameRanks {n : Nat} (q p : Face n) : Prop := Lo q = Lo p ∧ Hi q = Hi p

theorem below_trans {n : Nat} {x y z : Vertex n}
    (h : Below x y) (k : Below y z) : Below x z := fun i hi => k i (h i hi)

theorem between_iff_fits {n : Nat} {q : Face n} {x : Vertex n} :
    Fits q x ↔ Below (LoV q) x ∧ Below x (HiV q) := by
  constructor
  · intro h
    refine ⟨?_,fits_below_hiVertex h⟩
    intro i hi
    exact h i true (by simpa [LoV] using hi)
  · rintro ⟨hl,hu⟩ i b hb
    cases b
    · cases hx : x i
      · rfl
      · have hin := hu i hx
        simp [HiV,hb] at hin
    · exact hl i (by simp [LoV,hb])

theorem endpoints_determine {n : Nat} {q p : Face n}
    (hl : LoV q = LoV p) (hh : HiV q = HiV p) : q = p := by
  funext i
  have a := congrArg (fun x : Vertex n => x i) hl
  have b := congrArg (fun x : Vertex n => x i) hh
  cases hq : q i with
  | none =>
    cases hp : p i with
    | none => rfl
    | some v => cases v <;> simp [LoV,HiV,hq,hp] at a b
  | some v =>
    cases hp : p i with
    | none => cases v <;> simp [LoV,HiV,hq,hp] at a b
    | some w => cases v <;> cases w <;> simp [LoV,HiV,hq,hp] at a b ⊢

theorem visible_unique {n : Nat} (c : MaxChain n) {q p : Face n}
    (hq : Visible c q) (hp : Visible c p) (h : SameRanks q p) : q = p := by
  apply endpoints_determine
  · rw [hq.1,hp.1,h.1]
  · rw [hq.2,hp.2,h.2]

theorem strict_rank_witness {n : Nat} {x y : Vertex n}
    (h : Rank x < Rank y) : ∃ i, y i = true ∧ x i = false := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hh : Below y x := by
    intro i hiy
    cases hx : x i
    · exact False.elim (hnot ⟨i,hiy,hx⟩)
    · rfl
  exact (Nat.not_le_of_lt h) (rank_mono hh)

theorem visible_prime_of_profile {n : Nat} {f : Vertex n → Prop} {c : MaxChain n}
    (whole : RunSaturated f c) {q : Face n} (hq : Prime f q) (visible : Visible c q) :
    Prime (Sym (fun k => f (c.vertex k))) q := by
  have hlh := lo_le_hi q
  have hh := hi_le_n q
  have coll (k : Nat) (hl : Lo q ≤ k) (hu : k ≤ Hi q) : f (c.vertex k) := by
    apply hq.1
    apply between_iff_fits.mpr
    rw [visible.1,visible.2]
    exact ⟨c.ordered _ _ hl (Nat.le_trans hu hh),c.ordered _ _ hu hh⟩
  apply prime_sym_iff.mpr
  refine ⟨coll,?_,?_⟩
  · intro low nextTrue
    have loPrev : Lo q-1 ≤ n := by omega
    have rlt : Rank (c.vertex (Lo q-1)) < Rank (LoV q) := by
      rw [c.rank_eq _ loPrev]
      change Lo q - 1 < Lo q
      omega
    obtain ⟨i,hi,prev0⟩ := strict_rank_witness rlt
    have hb : q i = some true := by simpa [LoV] using hi
    have intoH : HiV (Relax q i) = HiV q := by
      funext j
      by_cases e : j = i
      · subst j; simp [HiV,Relax,hb]
      · simp [HiV,Relax,e]
    apply hq.2 i true hb
    intro z hz
    apply whole (Lo q-1) (Hi q) (by omega) hh
    · intro k a b
      by_cases e : k = Lo q-1
      · simpa [e] using nextTrue
      · exact coll k (by omega) b
    · intro j hj
      have neq : j ≠ i := by
        intro e; subst j; rw [prev0] at hj; contradiction
      have monot : Below (c.vertex (Lo q-1)) (LoV q) := by
        rw [visible.1]
        exact c.ordered _ _ (by omega) (by omega)
      have jq : q j = some true := by
        simpa [LoV] using monot j hj
      exact hz j true (by simp [Relax,neq,jq])
    · rw [←visible.2,←intoH]
      exact fits_below_hiVertex hz
  · intro high nextTrue
    have hiNext : Hi q+1 ≤ n := by omega
    have rlt : Rank (HiV q) < Rank (c.vertex (Hi q+1)) := by
      rw [c.rank_eq _ hiNext]
      change Hi q < Hi q+1
      omega
    obtain ⟨i,next1,hi⟩ := strict_rank_witness rlt
    have hb : q i = some false := by
      simpa [HiV] using hi
    have intoL : LoV (Relax q i) = LoV q := by
      funext j
      by_cases e : j = i
      · subst j; simp [LoV,Relax,hb]
      · simp [LoV,Relax,e]
    apply hq.2 i false hb
    intro z hz
    apply whole (Lo q) (Hi q+1) (by omega) hiNext
    · intro k a b
      by_cases e : k = Hi q+1
      · simpa [e] using nextTrue
      · exact coll k a (by omega)
    · rw [←visible.1,←intoL]
      exact (between_iff_fits.mp hz).1
    · intro j hj
      by_cases e : j = i
      · simpa [e] using next1
      · have qj : HiV q j = true := by
          have h := fits_below_hiVertex hz j hj
          simpa [HiV,Relax,e] using h
        have monot : Below (HiV q) (c.vertex (Hi q+1)) := by
          rw [visible.2]
          exact c.ordered _ _ (by omega) hiNext
        exact monot j qj

noncomputable def Weight {n : Nat} (q : Face n) : Nat :=
  total (AllFaces n) (fun p => @ite Nat (SameRanks q p) (Classical.propDecidable _) 1 0)

noncomputable def Charged {n : Nat} (q : Face n) (c : MaxChain n) : Nat :=
  @ite Nat (Visible c q) (Classical.propDecidable _) (Weight q) 0

theorem count_indicator_atMostOne {α : Type} (s : List α) (pred : α → Prop)
    (hs : s.Nodup) (honly : ∀ x y, pred x → pred y → x = y) :
    total s (fun a => @ite Nat (pred a) (Classical.propDecidable _) 1 0) ≤ 1 := by
  classical
  induction s with
  | nil => simp
  | cons a s ih =>
    have hn := List.nodup_cons.mp hs
    by_cases ha : pred a
    · have hh : total s (fun a => if pred a then 1 else 0) = 0 := by
        calc
          _ = total s (fun _ => 0) := total_pointwise_eq _ _ _ (by
            intro b hb
            have hbn : ¬pred b := fun hh => hn.1 ((honly a b ha hh).symm ▸ hb)
            simp [hbn])
          _ = 0 := by simp [total_const]
      simp [ha,hh]
    · simpa [ha] using ih hn.2

theorem visible_charge_le_symmetric {n : Nat} (f : Vertex n → Prop) (c : MaxChain n)
    (whole : RunSaturated f c) :
    total (PList (AllFaces n) f) (fun q => Charged q c) ≤
      PrimeCount (n := n) (Sym (fun k => f (c.vertex k))) := by
  classical
  let u (k : Nat) := f (c.vertex k)
  let G := PList (AllFaces n) f
  let S := PList (AllFaces n) (Sym u)
  let J : Face n → Face n → Nat := fun q p =>
    @ite Nat (Visible c q ∧ SameRanks q p) (Classical.propDecidable _) 1 0
  have nodes : G.Nodup := (all_faces_nodup n).filter _
  have row : ∀ q ∈ G, Charged q c = total S (J q) := by
    intro q hq
    have hqp := (mem_plist.mp hq).2
    by_cases hv : Visible c q
    · have ps := prime_sym_iff.mp (visible_prime_of_profile whole hqp hv)
      unfold Charged
      rw [if_pos hv]
      change Weight q = total ((AllFaces n).filter (fun p => decide (Prime (Sym u) p))) (J q)
      rw [total_filter]
      apply total_pointwise_eq
      intro p hp
      by_cases hsame : SameRanks q p
      · have pp : Prime (Sym u) p := by
          apply prime_sym_iff.mpr
          simpa only [hsame.1,hsame.2] using ps
        simp [J,hv,hsame,pp]
      · simp [J,hv,hsame]
    · unfold Charged
      rw [if_neg hv]
      symm
      calc
        total S (J q) = total S (fun _ => 0) := total_pointwise_eq _ _ _ (by
          intro p hp; simp [J,hv])
        _ = 0 := by simp [total_const]
  have col (p : Face n) : total G (fun q => J q p) ≤ 1 := by
    apply count_indicator_atMostOne G (fun q => Visible c q ∧ SameRanks q p) nodes
    rintro x y ⟨xv,xs⟩ ⟨yv,ys⟩
    exact visible_unique c xv yv ⟨xs.1.trans ys.1.symm,xs.2.trans ys.2.symm⟩
  change total G (fun q => Charged q c) ≤ S.length
  calc
    total G (fun q => Charged q c) = total G (fun q => total S (J q)) := total_pointwise_eq _ _ _ row
    _ = total S (fun p => total G (fun q => J q p)) := total_exchange G S J
    _ ≤ total S (fun _ => 1) := total_pointwise_le _ _ _ (fun p _ => col p)
    _ = S.length := by simp [total_const]

/-- Fully formal chain incidence comparison. The explicit finite
chain list is to be equipped with its exact visible-endpoint incidence,
which the combinatorial paper counts by permutations. -/
theorem symmetric_bound_of_chain_saturation {n : Nat} (f : Vertex n → Prop)
    (chainList : List (MaxChain n)) (hpos : 0 < chainList.length)
    (saturation : ∀ c ∈ chainList, RunSaturated f c)
    (incidence : ∀ q, Prime f q →
      total chainList (fun c => Charged q c) = chainList.length)
    (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) := by
  classical
  let G := PList (AllFaces n) f
  let B := PrimeCount (n := n) (Sym u)
  have sumBound : G.length*chainList.length ≤ chainList.length*B := calc
    G.length*chainList.length = total G (fun _ => chainList.length) := (total_const G chainList.length).symm
    _ = total G (fun q => total chainList (fun c => Charged q c)) :=
      total_pointwise_eq _ _ _ (fun q hq => (incidence q (mem_plist.mp hq).2).symm)
    _ = total chainList (fun c => total G (fun q => Charged q c)) :=
      total_exchange G chainList Charged
    _ ≤ total chainList (fun _ => B) := total_pointwise_le _ _ _ (by
      intro c hc
      exact Nat.le_trans (visible_charge_le_symmetric f c (saturation c hc))
        (optimal (fun k => f (c.vertex k))))
    _ = chainList.length*B := total_const chainList B
  change G.length ≤ B
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_comm chainList.length G.length]
  exact sumBound

inductive TruePath {n : Nat} (f : Vertex n → Prop) : Vertex n → Vertex n → Prop where
  | start {x : Vertex n} : f x → TruePath f x x
  | extend {x y z : Vertex n} : TruePath f x y → Adjacent y z → f z → TruePath f x z

def ConvexComponents {n : Nat} (f : Vertex n → Prop) : Prop :=
  ∀ x y, TruePath f x y → ∀ z, Below x z → Below z y → f z

theorem true_chain_has_path {n : Nat} {f : Vertex n → Prop} (c : MaxChain n)
    {a b : Nat} (hab : a ≤ b) (hbn : b ≤ n)
    (run : ∀ k, a ≤ k → k ≤ b → f (c.vertex k)) :
    TruePath f (c.vertex a) (c.vertex b) := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    subst a
    exact .start (run 0 (by omega) (by omega))
  | succ b ih =>
    by_cases e : a = b+1
    · subst a; exact .start (run _ (by omega) (by omega))
    · exact .extend (ih (by omega) (by omega) (fun k hl hh => run k hl (by omega)))
        (c.next b (by omega)) (run _ (by omega) (by omega))

theorem convex_components_chain_saturated {n : Nat} {f : Vertex n → Prop}
    (h : ConvexComponents f) (c : MaxChain n) : RunSaturated f c := by
  intro a b hab hbn run z hl hu
  exact h _ _ (true_chain_has_path c hab hbn run) z hl hu

theorem symmetric_bound_of_convex_components {n : Nat} (f : Vertex n → Prop)
    (chainList : List (MaxChain n)) (hpos : 0 < chainList.length)
    (components : ConvexComponents f)
    (incidence : ∀ q, Prime f q →
      total chainList (fun c => Charged q c) = chainList.length)
    (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) :=
  symmetric_bound_of_chain_saturation f chainList hpos
    (fun c _ => convex_components_chain_saturated components c) incidence u optimal

#print axioms visible_unique
#print axioms visible_prime_of_profile
#print axioms visible_charge_le_symmetric
#print axioms true_chain_has_path
#print axioms convex_components_chain_saturated
#print axioms symmetric_bound_of_chain_saturation
#print axioms symmetric_bound_of_convex_components
end PrimeFlipChains

namespace PrimeFlipChains
open PrimeFlip
open PrimeFlipRankCap

def On {n : Nat} (x : Vertex n) (i : Fin n) : Vertex n := Put x i true

def SquareComplete {n : Nat} (f : Vertex n → Prop) : Prop :=
  ∀ x i j, i ≠ j → x i = false → x j = false →
    f x → f (On x i) → f (On (On x i) j) → f (On x j)

def PathReady {n : Nat} (f : Vertex n → Prop) : Vertex n → List (Fin n) → Prop
  | x, [] => f x
  | x, i::rest => f x ∧ x i = false ∧ PathReady f (On x i) rest

def Follow {n : Nat} : Vertex n → List (Fin n) → Vertex n
  | x, [] => x
  | x, i::rest => Follow (On x i) rest

theorem ready_initial {n : Nat} {f : Vertex n → Prop} {x : Vertex n} {l : List (Fin n)}
    (h : PathReady f x l) : f x := by
  cases l with
  | nil => exact h
  | cons i l => exact h.1

theorem on_comm {n : Nat} (x : Vertex n) (i j : Fin n) :
    On (On x i) j = On (On x j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [On,Put,hi,hj]

theorem pull_step {n : Nat} {f : Vertex n → Prop} (squares : SquareComplete f)
    {x : Vertex n} {l : List (Fin n)} {i : Fin n} (h : PathReady f x l)
    (mem : i ∈ l) : x i = false ∧ PathReady f (On x i) (l.erase i) := by
  induction l generalizing x with
  | nil => simp at mem
  | cons j rest ih =>
    obtain ⟨hx,hj,hr⟩ := h
    by_cases e : i = j
    · subst j
      simpa using (show x i = false ∧ PathReady f (On x i) rest from ⟨hj,hr⟩)
    · have hjne : j ≠ i := Ne.symm e
      have hm : i ∈ rest := by
        rcases List.mem_cons.mp mem with eq | hmem
        · exact False.elim (e eq)
        · exact hmem
      obtain ⟨hi0,hready⟩ := ih hr hm
      have hi : x i = false := by simpa [On,Put,e] using hi0
      have fj : f (On x j) := ready_initial hr
      have fji : f (On (On x j) i) := ready_initial hready
      have fi := squares x j i hjne hj hi hx fj fji
      have hcomm := on_comm x j i
      have hrest : PathReady f (On (On x i) j) (rest.erase i) := hcomm ▸ hready
      have hj' : On x i j = false := by simpa [On,Put,hjne] using hj
      simp only [List.erase_cons, beq_iff_eq, hjne, ↓reduceIte]
      exact ⟨hi,fi,hj',hrest⟩

theorem ready_reaches_target {n : Nat} {f : Vertex n → Prop} (squares : SquareComplete f)
    {x z : Vertex n} {l : List (Fin n)}
    (hready : PathReady f x l) (hxz : Below x z)
    (covered : ∀ i, z i = true → x i = false → i ∈ l) : f z := by
  classical
  have aux : ∀ k (steps : List (Fin n)) (start : Vertex n), steps.length = k →
      PathReady f start steps → Below start z →
      (∀ i, z i = true → start i = false → i ∈ steps) → f z := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro steps start hlen ready below cover
      by_cases e : start = z
      · rw [←e]; exact ready_initial ready
      · have hbits : ∃ i, z i = true ∧ start i = false := by
          apply Classical.byContradiction
          intro hno
          apply e
          funext i
          cases hS : start i <;> cases hZ : z i
          · rfl
          · exact False.elim (hno ⟨i,hZ,hS⟩)
          · exact False.elim (Bool.noConfusion ((below i hS).symm.trans hZ))
          · rfl
        obtain ⟨i,zi,si⟩ := hbits
        have hi := cover i zi si
        obtain ⟨_,pull⟩ := pull_step squares ready hi
        have hsmall : (steps.erase i).length < k := by
          have hlen' := List.length_erase_of_mem hi
          have hp : 0 < steps.length := by
            cases steps with
            | nil => simp at hi
            | cons a xs => simp
          omega
        apply ih _ hsmall (steps.erase i) (On start i) rfl pull
        · intro j onj
          by_cases e : j = i
          · simpa [e] using zi
          · exact below j (by simpa [On,Put,e] using onj)
        · intro j zj joff
          have ne : j ≠ i := by
            intro e; subst j; simp [On,Put] at joff
          apply (List.mem_erase_of_ne ne).mpr
          exact cover j zj (by simpa [On,Put,ne] using joff)
  exact aux l.length l x rfl hready hxz covered

theorem follows_untouched {n : Nat} (x : Vertex n) (l : List (Fin n)) (i : Fin n)
    (hne : i ∉ l) : Follow x l i = x i := by
  induction l generalizing x with
  | nil => rfl
  | cons j rest ih =>
    have ij : i ≠ j := fun eq => hne (eq ▸ List.mem_cons_self)
    have no : i ∉ rest := fun hm => hne (List.mem_cons_of_mem _ hm)
    change Follow (On x j) rest i = x i
    rw [ih _ no]
    simp [On,Put,ij]

theorem chain_step_on {n : Nat} (c : MaxChain n) (k : Nat) (hk : k < n) :
    ∃ i : Fin n, c.vertex k i = false ∧ c.vertex (k+1) = On (c.vertex k) i := by
  obtain ⟨i,hne,eq⟩ := c.next k hk
  have le := c.ordered k (k+1) (by omega) (by omega)
  have hb : c.vertex k i = false ∧ c.vertex (k+1) i = true := by
    cases h₁ : c.vertex k i <;> cases h₂ : c.vertex (k+1) i
    · exact False.elim (hne (h₁.trans h₂.symm))
    · exact ⟨rfl,rfl⟩
    · exact False.elim (Bool.noConfusion ((le i h₁).symm.trans h₂))
    · exact False.elim (hne (h₁.trans h₂.symm))
  refine ⟨i,hb.1,?_⟩
  funext j
  by_cases e : j = i
  · subst j; simp [On,Put,hb.2]
  · simpa [On,Put,e] using (eq j e).symm

theorem chain_segment_ready {n : Nat} {f : Vertex n → Prop} (c : MaxChain n)
    {a b : Nat} (ab : a ≤ b) (bn : b ≤ n)
    (run : ∀ k, a ≤ k → k ≤ b → f (c.vertex k)) :
    ∃ l, PathReady f (c.vertex a) l ∧ Follow (c.vertex a) l = c.vertex b := by
  have aux : ∀ m a b, b-a=m → a ≤ b → b ≤ n →
      (∀ k, a ≤ k → k ≤ b → f (c.vertex k)) →
      ∃ l, PathReady f (c.vertex a) l ∧ Follow (c.vertex a) l = c.vertex b := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hm ab bn run
      by_cases hEq : a = b
      · subst b
        exact ⟨[],run _ (by omega) (by omega),rfl⟩
      · obtain ⟨i,hi,step⟩ := chain_step_on c a (by omega)
        obtain ⟨rest,ready,follow⟩ := ih (b-(a+1)) (by omega) (a+1) b rfl
          (by omega) bn (fun k ha hb => run k (by omega) hb)
        refine ⟨i::rest,⟨run _ (by omega) (by omega),hi,?_⟩,?_⟩
        · rwa [←step]
        · change Follow (On (c.vertex a) i) rest = c.vertex b
          rwa [←step]
  exact aux (b-a) a b rfl ab bn run

theorem square_complete_chain_saturated {n : Nat} {f : Vertex n → Prop}
    (squares : SquareComplete f) (c : MaxChain n) : RunSaturated f c := by
  intro a b ab bn run z hlow hhigh
  obtain ⟨l,ready,follow⟩ := chain_segment_ready c ab bn run
  apply ready_reaches_target squares ready hlow
  intro i zi ai
  classical
  apply Classical.byContradiction
  intro no
  have e := follows_untouched (c.vertex a) l i no
  rw [follow,ai] at e
  exact Bool.noConfusion ((hhigh i zi).symm.trans e)

theorem symmetric_bound_of_square_complete {n : Nat} (f : Vertex n → Prop)
    (chainList : List (MaxChain n)) (hpos : 0 < chainList.length)
    (squares : SquareComplete f)
    (incidence : ∀ q, Prime f q →
      total chainList (fun c => Charged q c) = chainList.length)
    (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) :=
  symmetric_bound_of_chain_saturation f chainList hpos
    (fun c _ => square_complete_chain_saturated squares c) incidence u optimal

#print axioms pull_step
#print axioms ready_reaches_target
#print axioms chain_segment_ready
#print axioms square_complete_chain_saturated
#print axioms symmetric_bound_of_square_complete
end PrimeFlipChains

namespace PrimeFlipChains
open PrimeFlip
open PrimeFlipRankCap

def InsertVertex {n : Nat} (c : MaxChain n) (r : Nat) (k : Nat) : Vertex (n+1) :=
  if k ≤ r then PreVertex false (c.vertex k) else PreVertex true (c.vertex (k-1))

theorem preVertex_below_preVertex {n : Nat} {a b : Bool} {x y : Vertex n}
    (h₀ : a = true → b = true) (h : Below x y) :
    Below (PreVertex a x) (PreVertex b y) := by
  exact (below_preVertex (PreVertex a x) b y).mpr ⟨h₀,h⟩

theorem preAdjacent {n : Nat} (b : Bool) {x y : Vertex n} (h : Adjacent x y) :
    Adjacent (PreVertex b x) (PreVertex b y) := by
  obtain ⟨i,hd,hs⟩ := h
  refine ⟨i.succ,hd,?_⟩
  intro j hne
  induction j using Fin.cases with
  | zero => rfl
  | succ k =>
    exact hs k (fun e => hne (congrArg Fin.succ e))

theorem newPreAdjacent {n : Nat} (x : Vertex n) :
    Adjacent (PreVertex false x) (PreVertex true x) := by
  refine ⟨0,by change false ≠ true; decide,?_⟩
  intro j hne
  induction j using Fin.cases with
  | zero => exact False.elim (hne rfl)
  | succ k => rfl

def InsertChain {n : Nat} (c : MaxChain n) (r : Fin (n+1)) : MaxChain (n+1) where
  vertex := InsertVertex c r.val
  rank_eq := by
    intro k hk
    by_cases hr : k ≤ r.val
    · rw [InsertVertex,if_pos hr,rank_preVertex,c.rank_eq _ (by omega)]
      rfl
    · rw [InsertVertex,if_neg hr,rank_preVertex,c.rank_eq _ (by omega)]
      have h : 0 < k := by omega
      simp [Bit]
      omega
  ordered := by
    intro a b hab hbn
    by_cases aR : a ≤ r.val <;> by_cases bR : b ≤ r.val
    · rw [InsertVertex,if_pos aR,InsertVertex,if_pos bR]
      exact preVertex_below_preVertex (fun h => h) (c.ordered _ _ hab (by omega))
    · rw [InsertVertex,if_pos aR,InsertVertex,if_neg bR]
      exact preVertex_below_preVertex (fun _ => rfl) (c.ordered _ _ (by omega) (by omega))
    · omega
    · rw [InsertVertex,if_neg aR,InsertVertex,if_neg bR]
      exact preVertex_below_preVertex (fun h => h) (c.ordered _ _ (by omega) (by omega))
  next := by
    intro k hk
    by_cases eq : k = r.val
    · rw [InsertVertex,if_pos (by omega),InsertVertex,if_neg (by omega)]
      have e : k+1-1=k := by omega
      rw [e]
      exact newPreAdjacent _
    · by_cases hr : k < r.val
      · rw [InsertVertex,if_pos (by omega),InsertVertex,if_pos (by omega)]
        exact preAdjacent false (c.next _ (by omega))
      · rw [InsertVertex,if_neg (by omega),InsertVertex,if_neg (by omega)]
        have e : k+1-1=(k-1)+1 := by omega
        rw [e]
        exact preAdjacent true (c.next _ (by omega))

def ZeroChain : MaxChain 0 where
  vertex := fun _ i => Fin.elim0 i
  rank_eq := by
    intro k hk
    have e : k=0 := by omega
    simp [Rank,List.ofFn_zero,e]
  ordered := fun _ _ _ _ i => Fin.elim0 i
  next := fun k hk => False.elim (Nat.not_lt_zero k hk)

def chainCatalog : (n : Nat) → List (MaxChain n)
  | 0 => [ZeroChain]
  | n+1 => (chainCatalog n).flatMap (fun c => (List.finRange (n+1)).map (InsertChain c))

theorem total_flatMap {α β : Type} (l : List α) (f : α → List β) (w : β → Nat) :
    total (l.flatMap f) w = total l (fun a => total (f a) w) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,total_append,total_cons,ih]

theorem catalog_nonempty (n : Nat) : 0 < (chainCatalog n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases he : chainCatalog n with
    | nil => simp [he] at ih
    | cons c l =>
      simp [chainCatalog,he,List.length_finRange]
      omega

theorem vertex_eq_parts {n : Nat} (x y : Vertex (n+1)) :
    x = y ↔ x 0 = y 0 ∧ Tail x=Tail y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨hz,ht⟩
    funext i
    induction i using Fin.cases with
    | zero => exact hz
    | succ j => exact congrFun ht j

@[simp] theorem preVertex_zero {n : Nat} (b : Bool) (x : Vertex n) : PreVertex b x 0 = b := rfl

@[simp] theorem preVertex_tail {n : Nat} (b : Bool) (x : Vertex n) : Tail (PreVertex b x)=x := rfl

@[simp] theorem loV_tail {n : Nat} (q : Face (n+1)) : Tail (LoV q)=LoV (Tail q) := rfl

@[simp] theorem hiV_tail {n : Nat} (q : Face (n+1)) : Tail (HiV q)=HiV (Tail q) := rfl

def SlotBound {n : Nat} (q : Face (n+1)) (r : Nat) : Prop :=
  match q 0 with
  | some true => r < Lo q
  | some false => Hi q ≤ r
  | none => Lo q ≤ r ∧ r < Hi q

theorem visible_insertion {n : Nat} (q : Face (n+1)) (c : MaxChain n) (r : Fin (n+1)) :
    Visible (InsertChain c r) q ↔ Visible c (Tail q) ∧ SlotBound q r.val := by
  let a:=Lo q
  let b:=Hi q
  have hab : a≤b := lo_le_hi q
  have hL := lo_succ q
  have hH := hi_succ q
  unfold Visible
  change (LoV q = InsertVertex c r.val a ∧ HiV q = InsertVertex c r.val b) ↔ _
  rw [vertex_eq_parts,vertex_eq_parts]
  by_cases ra : a ≤ r.val <;> by_cases rb : b ≤ r.val
  · unfold InsertVertex
    rw [if_pos ra,if_pos rb]
    cases hq : q 0 with
    | none => simp [SlotBound,hq,LoV,HiV,←show b=Hi q from rfl,rb]
    | some v =>
      cases v
      · simp [hq] at hL hH
        have a' : Lo (Tail q)=a := hL.symm
        have b' : Hi (Tail q)=b := by omega
        simp [SlotBound,LoV,HiV,hq,a',b',show Hi q ≤ r.val from rb]
      · simp [SlotBound,LoV,HiV,hq,←show a=Lo q from rfl, Nat.not_lt_of_ge ra]
  · unfold InsertVertex
    rw [if_pos ra,if_neg rb]
    cases hq : q 0 with
    | none =>
      simp [hq] at hL hH
      have ha' : Lo (Tail q)=a := hL.symm
      have hb' : Hi (Tail q)=b-1 := by omega
      simp [SlotBound,LoV,HiV,hq,ha',hb',show Lo q ≤ r.val from ra,show r.val < Hi q from Nat.lt_of_not_ge rb]
    | some v =>
      cases v
      · simp [SlotBound,LoV,HiV,hq,←show b=Hi q from rfl,rb]
      · simp [SlotBound,LoV,HiV,hq,←show a=Lo q from rfl,Nat.not_lt_of_ge ra]
  · omega
  · unfold InsertVertex
    rw [if_neg ra,if_neg rb]
    cases hq : q 0 with
    | none => simp [SlotBound,LoV,HiV,hq,←show a=Lo q from rfl,ra]
    | some v =>
      cases v
      · simp [SlotBound,LoV,HiV,hq,←show b=Hi q from rfl,rb]
      · simp [hq] at hL hH
        have ha' : Lo (Tail q)=a-1 := by omega
        have hb' : Hi (Tail q)=b-1 := by omega
        simp [SlotBound,LoV,HiV,hq,ha',hb',show r.val < Lo q from Nat.lt_of_not_ge ra]

noncomputable def intCount (n a b : Nat) : Nat :=
  total (List.finRange n) (fun r => @ite Nat (a ≤ r.val ∧ r.val < b) (Classical.propDecidable _) 1 0)

theorem int_count_length {n a b : Nat} (hab : a≤b) (hbn : b≤n) : intCount n a b = b-a := by
  classical
  induction n generalizing a b with
  | zero =>
    have ea : a=0 := by omega
    have eb : b=0 := by omega
    simp [ea,eb,intCount]
  | succ n ih =>
    cases b with
    | zero =>
      have ea : a=0 := by omega
      simp [ea,intCount,total_const]
    | succ b =>
      have hb : b≤n := by omega
      unfold intCount
      rw [List.finRange_succ,total_cons,total_map]
      cases a with
      | zero =>
        have head : (if 0 ≤ (0 : Fin (n+1)).val ∧ (0 : Fin (n+1)).val < b+1 then 1 else 0) = (1 : Nat) := by
          simp
        have tail : (total (List.finRange n) (fun r =>
            @ite Nat (0 ≤ r.succ.val ∧ r.succ.val < b+1) (Classical.propDecidable _) 1 0)) =
            intCount n 0 b := by
          apply total_pointwise_eq
          intro r hr
          have e : (0 ≤ r.succ.val ∧ r.succ.val < b+1) = (0 ≤ r.val ∧ r.val < b) := by
            apply propext; simp only [Fin.val_succ]; omega
          simp
        rw [tail,ih (by omega) hb]
        simp [Nat.add_comm]
      | succ a =>
        have hab' : a≤b := by omega
        have tail : (total (List.finRange n) (fun r =>
            @ite Nat (a+1 ≤ r.succ.val ∧ r.succ.val < b+1) (Classical.propDecidable _) 1 0)) =
            intCount n a b := by
          apply total_pointwise_eq
          intro r hr
          have e : (a+1 ≤ r.succ.val ∧ r.succ.val < b+1) = (a ≤ r.val ∧ r.val < b) := by
            apply propext; simp only [Fin.val_succ]; omega
          simp
        rw [tail,ih hab' hb]
        simp

end PrimeFlipChains

namespace PrimeFlipChains
open PrimeFlip
open PrimeFlipRankCap

def SlotSize {n : Nat} (q : Face (n+1)) : Nat :=
  match q 0 with
  | some true => Lo q
  | some false => n+1 - Hi q
  | none => Hi q - Lo q

theorem slots_count {n : Nat} (q : Face (n+1)) :
    total (List.finRange (n+1)) (fun r =>
      @ite Nat (SlotBound q r.val) (Classical.propDecidable _) 1 0) = SlotSize q := by
  classical
  have hm := lo_le_hi q
  have hH := hi_le_n q
  cases he : q 0 with
  | none =>
    rw [SlotSize,he]
    calc
      _ = intCount (n+1) (Lo q) (Hi q) := total_pointwise_eq _ _ _ (by
        intro r hr; simp [SlotBound,he])
      _ = _ := int_count_length hm hH
  | some b =>
    cases b
    · rw [SlotSize,he]
      calc
        _ = intCount (n+1) (Hi q) (n+1) := total_pointwise_eq _ _ _ (by
          intro r hr
          have hh : r.val < n+1 := r.isLt
          simp [SlotBound,he,hh])
        _ = _ := int_count_length hH (by omega)
    · rw [SlotSize,he]
      calc
        _ = intCount (n+1) 0 (Lo q) := total_pointwise_eq _ _ _ (by
          intro r hr; simp [SlotBound,he])
        _ = _ := by simpa using int_count_length (n := n+1) (a := 0) (b := Lo q) (by omega) (by omega)

noncomputable def VisibleIndicator {n : Nat} (q : Face n) (c : MaxChain n) : Nat :=
  @ite Nat (Visible c q) (Classical.propDecidable _) 1 0

noncomputable def VisCount {n : Nat} (q : Face n) : Nat :=
  total (chainCatalog n) (VisibleIndicator q)

theorem total_mul_constant {α : Type} (s : List α) (w : α→Nat) (k : Nat) :
    total s (fun x => w x*k)=total s w*k := by
  induction s with
  | nil => simp
  | cons a s ih => rw [total_cons,total_cons,Nat.add_mul,ih]

theorem visible_count_succ {n : Nat} (q : Face (n+1)) :
    VisCount q = VisCount (Tail q)*SlotSize q := by
  classical
  unfold VisCount
  rw [chainCatalog,total_flatMap]
  rw [←total_mul_constant]
  apply total_pointwise_eq
  intro c hc
  rw [total_map]
  by_cases h : Visible c (Tail q)
  · rw [VisibleIndicator, if_pos h, Nat.one_mul]
    rw [←slots_count]
    apply total_pointwise_eq
    intro r hr
    simp [VisibleIndicator,visible_insertion,h]
  · rw [VisibleIndicator, if_neg h, Nat.zero_mul]
    calc
      _ = total (List.finRange (n+1)) (fun _ => 0) := total_pointwise_eq _ _ _ (by
        intro r hr; simp [VisibleIndicator,visible_insertion,h])
      _ = 0 := by simp [total_const]

def Fct : Nat → Nat
  | 0 => 1
  | k+1 => Fct k*(k+1)

theorem vis_count_factorials {n : Nat} (q : Face n) :
    VisCount q = Fct (Lo q)*Fct (Hi q-Lo q)*Fct (n-Hi q) := by
  induction n with
  | zero =>
    have hlo : Lo q=0 := by have h := lo_le_hi q; have hh := hi_le_n q; omega
    have hhi : Hi q=0 := by have hh := hi_le_n q; omega
    have vis : Visible ZeroChain q := by
      constructor <;> funext i <;> exact Fin.elim0 i
    simp [VisCount,chainCatalog,VisibleIndicator,vis,hlo,hhi,Fct]
  | succ n ih =>
    rw [visible_count_succ,ih]
    have hl := lo_succ q
    have hh := hi_succ q
    have ht := lo_le_hi (Tail q)
    have huv := hi_le_n (Tail q)
    cases he : q 0 with
    | none =>
      simp [he] at hl hh
      have mid : Hi q-Lo q = (Hi (Tail q)-Lo (Tail q))+1 := by omega
      have tail : n+1-Hi q = n-Hi (Tail q) := by omega
      rw [SlotSize,he,mid,tail,hl,Fct]
      ac_rfl
    | some b =>
      cases b
      · simp [he] at hl hh
        have tail : n+1-Hi q = (n-Hi (Tail q))+1 := by omega
        rw [SlotSize,he,tail,hl,hh,Fct]
        ac_rfl
      · simp [he] at hl hh
        have mid : Hi q-Lo q = Hi (Tail q)-Lo (Tail q) := by omega
        have tail : n+1-Hi q = n-Hi (Tail q) := by omega
        rw [SlotSize,he,tail,mid,hl,Fct]
        ac_rfl

theorem vis_count_same_ranks {n : Nat} {p q : Face n} (h : SameRanks p q) :
    VisCount p = VisCount q := by
  rw [vis_count_factorials,vis_count_factorials,h.1,h.2]

def Span {n : Nat} (x y : Vertex n) : Face n :=
  fun i => if x i then some true else if y i then none else some false

theorem span_endpoints {n : Nat} {x y : Vertex n} (h : Below x y) :
    LoV (Span x y)=x ∧ HiV (Span x y)=y := by
  constructor
  · funext i
    cases hx : x i <;> cases hy : y i <;> simp [LoV,Span,hx,hy]
  · funext i
    have hh := h i
    cases hx : x i <;> cases hy : y i <;> simp [HiV,Span,hx,hy] at hh ⊢

theorem indicator_ge_one {α : Type} (s : List α) (pred : α→Prop)
    (x : α) (hm : x∈s) (hp : pred x) :
    1 ≤ total s (fun y => @ite Nat (pred y) (Classical.propDecidable _) 1 0) := by
  classical
  induction s with
  | nil => simp at hm
  | cons a s ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst a; simp [hp]
    · have hh := ih h
      have hsum :
        total s (fun y => @ite Nat (pred y) (Classical.propDecidable _) 1 0) ≤
        total (a::s) (fun y => @ite Nat (pred y) (Classical.propDecidable _) 1 0) := by
        simp
      exact Nat.le_trans hh hsum

theorem shape_visibility_partition {n : Nat} (q : Face n) (c : MaxChain n) :
    total (AllFaces n) (fun p =>
      @ite Nat (SameRanks q p ∧ Visible c p) (Classical.propDecidable _) 1 0) = 1 := by
  classical
  let T : Face n → Prop := fun p => SameRanks q p ∧ Visible c p
  let p := Span (c.vertex (Lo q)) (c.vertex (Hi q))
  have he := span_endpoints (c.ordered _ _ (lo_le_hi q) (hi_le_n q))
  have pll : Lo p = Lo q := by
    change Rank (LoV (Span (c.vertex (Lo q)) (c.vertex (Hi q)))) = Lo q
    rw [he.1,c.rank_eq]
    exact Nat.le_trans (lo_le_hi q) (hi_le_n q)
  have phh : Hi p = Hi q := by
    change Rank (HiV (Span (c.vertex (Lo q)) (c.vertex (Hi q)))) = Hi q
    rw [he.2,c.rank_eq]
    exact hi_le_n q
  have witness : T p := by
    refine ⟨⟨pll.symm,phh.symm⟩,?_⟩
    unfold Visible
    rw [pll,phh]
    exact he
  have only : ∀ x y, T x → T y → x=y := by
    rintro x y ⟨xr,xv⟩ ⟨yr,yv⟩
    exact visible_unique c xv yv ⟨xr.1.symm.trans yr.1,xr.2.symm.trans yr.2⟩
  exact Nat.le_antisymm (count_indicator_atMostOne _ T (all_faces_nodup n) only)
    (indicator_ge_one _ T p (all_faces_complete p) witness)

theorem exact_catalog_incidence {n : Nat} (q : Face n) :
    total (chainCatalog n) (fun c => Charged q c) = (chainCatalog n).length := by
  classical
  let J : Face n → MaxChain n → Nat := fun p c =>
    @ite Nat (SameRanks q p ∧ Visible c p) (Classical.propDecidable _) 1 0
  calc
    total (chainCatalog n) (fun c => Charged q c) =
        VisCount q*Weight q := by
      unfold VisCount
      rw [←total_mul_constant]
      apply total_pointwise_eq
      intro c hc
      by_cases hv : Visible c q <;> simp [Charged,VisibleIndicator,hv]
    _ = total (AllFaces n) (fun p => total (chainCatalog n) (J p)) := by
      unfold Weight
      rw [Nat.mul_comm]
      rw [←total_mul_constant]
      apply total_pointwise_eq
      intro p hp
      by_cases hr : SameRanks q p
      · rw [if_pos hr,Nat.one_mul,vis_count_same_ranks hr]
        apply total_pointwise_eq
        intro c hc
        simp [J,VisibleIndicator,hr]
      · rw [if_neg hr,Nat.zero_mul]
        symm
        calc
          _ = total (chainCatalog n) (fun _ => 0) := total_pointwise_eq _ _ _ (by
            intro c hc; simp [J,hr])
          _ = 0 := by simp [total_const]
    _ = total (chainCatalog n) (fun c => total (AllFaces n) (fun p => J p c)) :=
      total_exchange (AllFaces n) (chainCatalog n) J
    _ = total (chainCatalog n) (fun _ => 1) := total_pointwise_eq _ _ _ (fun c _ =>
      shape_visibility_partition q c)
    _ = (chainCatalog n).length := by simp [total_const]

theorem exact_symmetric_bound_of_chain_saturation {n : Nat} (f : Vertex n → Prop)
    (sat : ∀ c : MaxChain n, RunSaturated f c)
    (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) :=
  symmetric_bound_of_chain_saturation f (chainCatalog n) (catalog_nonempty n)
    (fun c _ => sat c) (fun q _ => exact_catalog_incidence q) u optimal

theorem exact_symmetric_bound_of_convex_components {n : Nat} (f : Vertex n → Prop)
    (h : ConvexComponents f) (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) :=
  exact_symmetric_bound_of_chain_saturation f (fun c => convex_components_chain_saturated h c) u optimal

theorem exact_symmetric_bound_of_square_complete {n : Nat} (f : Vertex n → Prop)
    (h : SquareComplete f) (u : Nat → Prop) (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) :=
  exact_symmetric_bound_of_chain_saturation f (fun c => square_complete_chain_saturated h c) u optimal

#print axioms visible_insertion
#print axioms int_count_length
#print axioms slots_count
#print axioms vis_count_factorials
#print axioms shape_visibility_partition
#print axioms exact_catalog_incidence
#print axioms exact_symmetric_bound_of_chain_saturation
#print axioms exact_symmetric_bound_of_convex_components
#print axioms exact_symmetric_bound_of_square_complete
end PrimeFlipChains

namespace PrimeFlipChains
open PrimeFlip

def Tone (m b : Bool) : Bool := if m then !b else b

@[simp] theorem tone_twice (m b : Bool) : Tone m (Tone m b) = b := by
  cases m <;> cases b <;> rfl

def TurnVertex {n : Nat} (m x : Vertex n) : Vertex n := fun i => Tone (m i) (x i)

def TurnFace {n : Nat} (m : Vertex n) (q : Face n) : Face n :=
  fun i => (q i).map (Tone (m i))

def TurnTruth {n : Nat} (m : Vertex n) (f : Vertex n → Prop) : Vertex n → Prop :=
  fun x => f (TurnVertex m x)

@[simp] theorem turnVertex_twice {n : Nat} (m x : Vertex n) :
    TurnVertex m (TurnVertex m x) = x := by
  funext i; simp [TurnVertex]

@[simp] theorem turnFace_twice {n : Nat} (m : Vertex n) (q : Face n) :
    TurnFace m (TurnFace m q) = q := by
  funext i
  cases e : q i <;> simp [TurnFace,e]

@[simp] theorem turnTruth_twice {n : Nat} (m : Vertex n) (f : Vertex n→Prop) :
    TurnTruth m (TurnTruth m f)=f := by
  funext x; simp [TurnTruth]

theorem turnFace_injective {n : Nat} (m : Vertex n) :
    ∀ p q : Face n, TurnFace m p=TurnFace m q → p=q := by
  intro p q h
  have e := congrArg (TurnFace m) h
  simpa using e

theorem turn_fits {n : Nat} (m : Vertex n) {q : Face n} {x : Vertex n} :
    Fits (TurnFace m q) (TurnVertex m x) ↔ Fits q x := by
  constructor
  · intro h i b hb
    have hh : TurnFace m q i = some (Tone (m i) b) := by simp [TurnFace,hb]
    have hv := h i _ hh
    change Tone (m i) (x i) = Tone (m i) b at hv
    simpa using congrArg (Tone (m i)) hv
  · intro h i b hb
    cases hv : q i with
    | none => simp [TurnFace,hv] at hb
    | some v =>
      have he : Tone (m i) v = b := by simpa [TurnFace,hv] using hb
      change Tone (m i) (x i) = b
      rw [h i v hv,he]

theorem turn_relax {n : Nat} (m : Vertex n) (q : Face n) (i : Fin n) :
    Relax (TurnFace m q) i = TurnFace m (Relax q i) := by
  funext k
  by_cases e : k = i <;> simp [Relax,TurnFace,e]

theorem turn_imp {n : Nat} (m : Vertex n) {f : Vertex n → Prop} {q : Face n} :
    Imp (TurnTruth m f) (TurnFace m q) ↔ Imp f q := by
  constructor
  · intro h x hx
    have h' := h (TurnVertex m x) ((turn_fits m).mpr hx)
    simpa [TurnTruth] using h'
  · intro h y hy
    have hy' : Fits q (TurnVertex m y) := by
      apply (turn_fits m).mp
      simpa only [turnVertex_twice] using hy
    exact h (TurnVertex m y) hy'

theorem turn_prime {n : Nat} (m : Vertex n) {f : Vertex n → Prop} {q : Face n} :
    Prime (TurnTruth m f) (TurnFace m q) ↔ Prime f q := by
  constructor
  · intro p
    refine ⟨(turn_imp m).mp p.1,?_⟩
    intro i b hb hbig
    apply p.2 i (Tone (m i) b)
    · simp [TurnFace,hb]
    · rw [turn_relax]
      exact (turn_imp m).mpr hbig
  · intro p
    refine ⟨(turn_imp m).mpr p.1,?_⟩
    intro i b hb hbig
    rw [turn_relax] at hbig
    cases v : q i with
    | none => simp [TurnFace,v] at hb
    | some c => exact p.2 i c v ((turn_imp m).mp hbig)

theorem turn_count_ge {n : Nat} (m : Vertex n) (f : Vertex n→Prop) :
    PrimeCount f ≤ PrimeCount (TurnTruth m f) := by
  classical
  let A := PList (AllFaces n) f
  let B := PList (AllFaces n) (TurnTruth m f)
  change A.length ≤ B.length
  apply length_le_by_map A B ((all_faces_nodup n).filter _) (TurnFace m)
  · intro q hq
    apply mem_plist.mpr
    exact ⟨all_faces_complete _,(turn_prime m).mpr (mem_plist.mp hq).2⟩
  · exact turnFace_injective m

theorem turn_count_invariant {n : Nat} (m : Vertex n) (f : Vertex n→Prop) :
    PrimeCount (TurnTruth m f) = PrimeCount f := by
  apply Nat.le_antisymm
  · simpa only [turnTruth_twice] using turn_count_ge m (TurnTruth m f)
  · exact turn_count_ge m f

theorem exact_symmetric_bound_of_oriented_convex_components {n : Nat}
    (m : Vertex n) (f : Vertex n → Prop)
    (h : ConvexComponents (TurnTruth m f)) (u : Nat → Prop)
    (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) := by
  rw [←turn_count_invariant m f]
  exact exact_symmetric_bound_of_convex_components _ h u optimal

theorem exact_symmetric_bound_of_oriented_square_complete {n : Nat}
    (m : Vertex n) (f : Vertex n → Prop)
    (h : SquareComplete (TurnTruth m f)) (u : Nat → Prop)
    (optimal : SymOptimal (AllFaces n) u) :
    PrimeCount f ≤ PrimeCount (n := n) (Sym u) := by
  rw [←turn_count_invariant m f]
  exact exact_symmetric_bound_of_square_complete _ h u optimal

#print axioms turn_fits
#print axioms turn_prime
#print axioms turn_count_invariant
#print axioms exact_symmetric_bound_of_oriented_convex_components
#print axioms exact_symmetric_bound_of_oriented_square_complete
end PrimeFlipChains

namespace PrimeFlipBulk
open PrimeFlip
open PrimeFlipRankCap
open PrimeFlipChains

def Fibre {d m : Nat} (f : Vertex d → Vertex m → Prop) (r : Face d) : Vertex m → Prop :=
  fun y => ∀ x, Fits r x → f x y

def PairPrime {d m : Nat} (f : Vertex d → Vertex m → Prop) (r : Face d) (q : Face m) : Prop :=
  Prime (Fibre f r) q ∧
    ∀ i b, r i = some b → ¬ Imp (Fibre f (Relax r i)) q

noncomputable def RowPrimes {d m : Nat} (f : Vertex d → Vertex m → Prop) (r : Face d) :
    List (Face m) :=
  (AllFaces m).filter (fun q => @decide (PairPrime f r q) (Classical.propDecidable _))

theorem mem_rowPrimes {d m : Nat} {f : Vertex d→Vertex m→Prop} {r : Face d} {q : Face m} :
    q ∈ RowPrimes f r ↔ PairPrime f r q := by simp [RowPrimes,all_faces_complete]

noncomputable def BulkCount {d m : Nat} (f : Vertex d → Vertex m → Prop) : Nat :=
  total (AllFaces d) (fun r => (RowPrimes f r).length)

def Profiled {d m : Nat} (f : Vertex d → Vertex m → Prop) (c : MaxChain m) :
    Vertex d → Vertex m → Prop :=
  fun x y => f x (c.vertex (Rank y))

theorem square_complete_fibre {d m : Nat} {f : Vertex d → Vertex m → Prop}
    (h : ∀ x, SquareComplete (f x)) (r : Face d) : SquareComplete (Fibre f r) := by
  intro y i j hij yi yj hy hyi hyij x hx
  exact h x y i j hij yi yj (hy x hx) (hyi x hx) (hyij x hx)

theorem fibre_profile {d m : Nat} (f : Vertex d→Vertex m→Prop) (c : MaxChain m) (r : Face d) :
    Fibre (Profiled f c) r = Sym (fun k => Fibre f r (c.vertex k)) := by
  rfl

theorem visible_pair_carried {d m : Nat} {f : Vertex d → Vertex m → Prop}
    (comp : ∀ x, SquareComplete (f x)) {r : Face d} {q : Face m}
    (h : PairPrime f r q) (c : MaxChain m) (hv : Visible c q) :
    PairPrime (Profiled f c) r q := by
  refine ⟨?_,?_⟩
  · rw [fibre_profile]
    exact visible_prime_of_profile (square_complete_chain_saturated (square_complete_fibre comp r) c) h.1 hv
  · intro i b hi hb
    apply h.2 i b hi
    intro z zq
    have sat := square_complete_chain_saturated (square_complete_fibre comp (Relax r i)) c
    apply sat (Lo q) (Hi q) (lo_le_hi _) (hi_le_n _)
    · intro k ak kb
      obtain ⟨y,hy,ry⟩ := rank_achieved q k ak kb
      have hh := hb y hy
      rw [fibre_profile] at hh
      change Fibre f (Relax r i) (c.vertex (Rank y)) at hh
      rwa [ry] at hh
    · rw [←hv.1]
      exact (between_iff_fits.mp zq).1
    · rw [←hv.2]
      exact (between_iff_fits.mp zq).2

theorem pair_prime_same_ranks {d m : Nat} {u : Vertex d→Nat→Prop} {r : Face d}
    {q p : Face m} (h : PairPrime (fun x y => u x (Rank y)) r q)
    (same : SameRanks q p) : PairPrime (fun x y => u x (Rank y)) r p := by
  let a (k : Nat) := ∀ x, Fits r x → u x k
  have hf : Fibre (fun x (y : Vertex m) => u x (Rank y)) r = Sym a := rfl
  refine ⟨?_,?_⟩
  · rw [hf]
    have hq := h.1
    rw [hf] at hq
    apply prime_sym_iff.mpr
    simpa only [same.1,same.2] using prime_sym_iff.mp hq
  · intro i b hri hp
    apply h.2 i b hri
    let ur (k : Nat) := ∀ x, Fits (Relax r i) x → u x k
    have e : Fibre (fun x (y : Vertex m) => u x (Rank y)) (Relax r i) = Sym ur := rfl
    rw [e] at hp ⊢
    apply imp_sym_iff.mpr
    simpa only [same.1,same.2] using imp_sym_iff.mp hp

theorem visible_row_charge {d m : Nat} (f : Vertex d→Vertex m→Prop)
    (comp : ∀ x, SquareComplete (f x)) (r : Face d) (c : MaxChain m) :
    total (RowPrimes f r) (fun q => Charged q c) ≤ (RowPrimes (Profiled f c) r).length := by
  classical
  let G := RowPrimes f r
  let S := RowPrimes (Profiled f c) r
  let J : Face m → Face m → Nat := fun q p =>
    @ite Nat (Visible c q ∧ SameRanks q p) (Classical.propDecidable _) 1 0
  have nodes : G.Nodup := (all_faces_nodup m).filter _
  have row : ∀ q ∈ G, Charged q c = total S (J q) := by
    intro q hq
    have hqp := mem_rowPrimes.mp hq
    by_cases hv : Visible c q
    · have p := visible_pair_carried comp hqp c hv
      unfold Charged
      rw [if_pos hv]
      change Weight q = total ((AllFaces m).filter (fun a =>
        @decide (PairPrime (Profiled f c) r a) (Classical.propDecidable _))) (J q)
      rw [total_filter]
      apply total_pointwise_eq
      intro a ha
      by_cases hsame : SameRanks q a
      · have pp : PairPrime (Profiled f c) r a := pair_prime_same_ranks
          (u := fun x k => f x (c.vertex k)) p hsame
        simp [J,hv,hsame,pp]
      · simp [J,hv,hsame]
    · unfold Charged
      rw [if_neg hv]
      symm
      calc
        total S (J q) = total S (fun _ => 0) := total_pointwise_eq _ _ _ (by
          intro p hp; simp [J,hv])
        _ = 0 := by simp [total_const]
  have col (p : Face m) : total G (fun q => J q p) ≤ 1 := by
    apply count_indicator_atMostOne G (fun q => Visible c q ∧ SameRanks q p) nodes
    rintro x y ⟨xv,xs⟩ ⟨yv,ys⟩
    exact visible_unique c xv yv ⟨xs.1.trans ys.1.symm,xs.2.trans ys.2.symm⟩
  change total G (fun q => Charged q c) ≤ S.length
  calc
    _ = total G (fun q => total S (J q)) := total_pointwise_eq _ _ _ row
    _ = total S (fun p => total G (fun q => J q p)) := total_exchange G S J
    _ ≤ total S (fun _ => 1) := total_pointwise_le _ _ _ (fun p _ => col p)
    _ = S.length := by simp [total_const]

theorem exact_row_sum {d m : Nat} (f : Vertex d→Vertex m→Prop) (r : Face d) :
    total (chainCatalog m) (fun c => total (RowPrimes f r) (fun q => Charged q c)) =
      (RowPrimes f r).length*(chainCatalog m).length := by
  rw [←total_exchange _ _ (fun q c => Charged q c)]
  calc
    _ = total (RowPrimes f r) (fun _ => (chainCatalog m).length) :=
      total_pointwise_eq _ _ _ (fun q _ => exact_catalog_incidence q)
    _ = _ := total_const _ _

theorem bulk_count_le_rank_profile {d m : Nat} (f : Vertex d→Vertex m→Prop)
    (comp : ∀ x, SquareComplete (f x)) (B : Nat)
    (upper : ∀ u : Vertex d→Nat→Prop, BulkCount (fun x (y : Vertex m) => u x (Rank y)) ≤ B) :
    BulkCount f ≤ B := by
  let rows := AllFaces d
  let cat := chainCatalog m
  let charges : Face d → MaxChain m → Nat := fun r c =>
    total (RowPrimes f r) (fun q => Charged q c)
  let L := cat.length
  have hpos : 0 < L := catalog_nonempty m
  have bound : BulkCount f*L ≤ L*B := calc
    _ = total rows (fun r => (RowPrimes f r).length*L) :=
      (total_mul_constant rows _ L).symm
    _ = total rows (fun r => total cat (charges r)) :=
      total_pointwise_eq _ _ _ (fun r _ => (exact_row_sum f r).symm)
    _ = total cat (fun c => total rows (fun r => charges r c)) :=
      total_exchange rows cat charges
    _ ≤ total cat (fun _ => B) := total_pointwise_le _ _ _ (by
      intro c hc
      have one : total rows (fun r => charges r c) ≤ BulkCount (Profiled f c) :=
        total_pointwise_le _ _ _ (fun r _ => visible_row_charge f comp r c)
      exact Nat.le_trans one (upper (fun x k => f x (c.vertex k))))
    _ = _ := total_const cat B
  apply Nat.le_of_mul_le_mul_left _ hpos
  rwa [Nat.mul_comm L (BulkCount f)]

#print axioms square_complete_fibre
#print axioms visible_pair_carried
#print axioms pair_prime_same_ranks
#print axioms visible_row_charge
#print axioms exact_row_sum
#print axioms bulk_count_le_rank_profile
end PrimeFlipBulk

namespace PrimeFlipBulk
open PrimeFlip
open PrimeFlipRankCap
open PrimeFlipChains

def Joint {α : Type} {d m : Nat} (l : Fin d → α) (r : Fin m → α) : Fin (d+m) → α :=
  Fin.addCases l r

def Outer {α : Type} {d m : Nat} (x : Fin (d+m) → α) : Fin d → α :=
  fun i => x (Fin.castAdd m i)

def Inner {α : Type} {d m : Nat} (x : Fin (d+m) → α) : Fin m → α :=
  fun i => x (Fin.natAdd d i)

@[simp] theorem joint_outer_eval {α : Type} {d m : Nat}
    (l : Fin d→α) (r : Fin m→α) (i : Fin d) : Joint l r (Fin.castAdd m i)=l i :=
  Fin.addCases_left i

@[simp] theorem joint_inner_eval {α : Type} {d m : Nat}
    (l : Fin d→α) (r : Fin m→α) (i : Fin m) : Joint l r (Fin.natAdd d i)=r i :=
  Fin.addCases_right i

@[simp] theorem outer_joint {α : Type} {d m : Nat} (l : Fin d→α) (r : Fin m→α) :
    Outer (Joint l r)=l := by funext i; simp [Outer]

@[simp] theorem inner_joint {α : Type} {d m : Nat} (l : Fin d→α) (r : Fin m→α) :
    Inner (Joint l r)=r := by funext i; simp [Inner]

theorem joint_decompose {α : Type} {d m : Nat} (x : Fin (d+m)→α) :
    Joint (Outer (d:=d) x) (Inner (m:=m) x)=x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Outer]
  · simp [Inner]

theorem joint_injective {α : Type} {d m : Nat} {l l' : Fin d→α} {r r' : Fin m→α}
    (h : Joint l r=Joint l' r') : l=l' ∧ r=r' := by
  refine ⟨?_,?_⟩
  · simpa using congrArg (Outer (d:=d) (m:=m)) h
  · simpa using congrArg (Inner (d:=d) (m:=m)) h

def JoinedTruth {d m : Nat} (f : Vertex d→Vertex m→Prop) : Vertex (d+m)→Prop :=
  fun x => f (Outer x) (Inner x)

theorem fits_joint {d m : Nat} {r : Face d} {q : Face m} {x : Vertex (d+m)} :
    Fits (Joint r q) x ↔ Fits r (Outer x) ∧ Fits q (Inner x) := by
  constructor
  · intro h
    exact ⟨fun i b hb => h (Fin.castAdd m i) b (by simpa using hb),
      fun i b hb => h (Fin.natAdd d i) b (by simpa using hb)⟩
  · rintro ⟨hl,hr⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro b hb
      exact hl j b (by simpa using hb)
    · intro b hb
      exact hr j b (by simpa using hb)

theorem cast_ne_natAdd {d m : Nat} (i : Fin d) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd d j := by
  intro h
  have he := congrArg Fin.val h
  simp at he
  omega

theorem relax_joint_outer {d m : Nat} (r : Face d) (q : Face m) (i : Fin d) :
    Relax (Joint r q) (Fin.castAdd m i)=Joint (Relax r i) q := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases h : j=i
    · subst j; simp [Relax]
    · have h' : Fin.castAdd m j ≠ Fin.castAdd m i := by
        intro e; apply h; exact Fin.ext (congrArg (fun z : Fin (d+m) => z.val) e)
      simp [Relax,h,h']
  · simp [Relax,Ne.symm (cast_ne_natAdd i j)]

theorem relax_joint_inner {d m : Nat} (r : Face d) (q : Face m) (i : Fin m) :
    Relax (Joint r q) (Fin.natAdd d i)=Joint r (Relax q i) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp [Relax,cast_ne_natAdd j i]
  · by_cases h : j=i
    · subst j; simp [Relax]
    · have h' : Fin.natAdd d j ≠ Fin.natAdd d i := by
        intro e; apply h; apply Fin.ext
        have he := congrArg Fin.val e
        simp at he
        omega
      simp [Relax,h,h']

theorem implication_joint {d m : Nat} {f : Vertex d→Vertex m→Prop}
    {r : Face d} {q : Face m} :
    Imp (JoinedTruth f) (Joint r q) ↔ Imp (Fibre f r) q := by
  constructor
  · intro h y hy x hx
    have hh : Fits (Joint r q) (Joint x y) := fits_joint.mpr (by simpa using And.intro hx hy)
    simpa [JoinedTruth] using h (Joint x y) hh
  · intro h x hx
    obtain ⟨hxL,hxR⟩ := fits_joint.mp hx
    exact h (Inner x) hxR (Outer x) hxL

theorem prime_joint {d m : Nat} {f : Vertex d→Vertex m→Prop} {r : Face d} {q : Face m} :
    Prime (JoinedTruth f) (Joint r q) ↔ PairPrime f r q := by
  constructor
  · intro P
    refine ⟨⟨implication_joint.mp P.1,?_⟩,?_⟩
    · intro i b hi hb
      apply P.2 (Fin.natAdd d i) b (by simpa using hi)
      rw [relax_joint_inner]
      exact implication_joint.mpr hb
    · intro i b hi hb
      apply P.2 (Fin.castAdd m i) b (by simpa using hi)
      rw [relax_joint_outer]
      exact implication_joint.mpr hb
  · intro p
    refine ⟨implication_joint.mpr p.1.1,?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro b hi hb
      rw [relax_joint_outer] at hb
      exact p.2 j b (by simpa using hi) (implication_joint.mp hb)
    · intro b hi hb
      rw [relax_joint_inner] at hb
      exact p.1.2 j b (by simpa using hi) (implication_joint.mp hb)

noncomputable def PairList {d m : Nat} (f : Vertex d→Vertex m→Prop) :
    List (Face d × Face m) :=
  (AllFaces d).flatMap (fun r => (RowPrimes f r).map (fun q => (r,q)))

theorem pairList_len {d m : Nat} (f : Vertex d→Vertex m→Prop) :
    (PairList f).length = BulkCount f := by
  unfold BulkCount PairList
  have l : ∀ s : List (Face d),
      (s.flatMap (fun r => (RowPrimes f r).map (fun q => (r,q)))).length =
        total s (fun r => (RowPrimes f r).length) := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => rw [List.flatMap_cons,List.length_append,List.length_map,total_cons,ih]
  exact l _

theorem mem_pairList {d m : Nat} {f : Vertex d→Vertex m→Prop} {p : Face d × Face m} :
    p ∈ PairList f ↔ PairPrime f p.1 p.2 := by
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hs
    rw [←he]
    exact mem_rowPrimes.mp hq
  · intro h
    apply List.mem_flatMap.mpr
    exact ⟨p.1,all_faces_complete _,List.mem_map.mpr ⟨p.2,mem_rowPrimes.mpr h,rfl⟩⟩

theorem pairList_nodup {d m : Nat} (f : Vertex d→Vertex m→Prop) : (PairList f).Nodup := by
  have aux : ∀ s : List (Face d), s.Nodup →
      (s.flatMap (fun r => (RowPrimes f r).map (fun q => (r,q)))).Nodup := by
    intro s ns
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [List.flatMap_cons,List.Nodup,List.pairwise_append]
      refine ⟨?_,ih (List.nodup_cons.mp ns).2,?_⟩
      · exact List.Pairwise.map _ (fun q r neq e => neq (congrArg Prod.snd e))
          ((all_faces_nodup m).filter _)
      · intro p hp q hq he
        obtain ⟨u,hu,eu⟩ := List.mem_map.mp hp
        obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hq
        obtain ⟨w,_,ew⟩ := List.mem_map.mp hw
        have hv_eq : a = v := congrArg Prod.fst (eu.trans (he.trans ew.symm))
        exact (List.nodup_cons.mp ns).1 (by simpa only [←hv_eq] using hv)
  exact aux _ (all_faces_nodup d)

theorem joined_count {d m : Nat} (f : Vertex d→Vertex m→Prop) :
    PrimeCount (JoinedTruth f) = BulkCount f := by
  classical
  rw [←pairList_len f]
  let A := PList (AllFaces (d+m)) (JoinedTruth f)
  let B := PairList f
  change A.length = B.length
  apply Nat.le_antisymm
  · apply length_le_by_map A B ((all_faces_nodup (d+m)).filter _)
      (fun p => (Outer (d:=d) p,Inner (m:=m) p))
    · intro p hp
      apply mem_pairList.mpr
      apply prime_joint.mp
      rw [joint_decompose]
      exact (mem_plist.mp hp).2
    · intro p q e
      rw [←joint_decompose (d:=d) (m:=m) p,←joint_decompose (d:=d) (m:=m) q]
      have h1 : Outer (d:=d) p = Outer (d:=d) q := congrArg Prod.fst e
      have h2 : Inner (m:=m) p = Inner (m:=m) q := congrArg Prod.snd e
      rw [h1,h2]
  · apply length_le_by_map B A (pairList_nodup f)
      (fun p => Joint p.1 p.2)
    · intro p hp
      apply mem_plist.mpr
      exact ⟨all_faces_complete _,prime_joint.mpr (mem_pairList.mp hp)⟩
    · intro p q e
      obtain ⟨l,r⟩ := joint_injective e
      exact Prod.ext l r

theorem joined_profile_bound {d m : Nat} (f : Vertex d→Vertex m→Prop)
    (comp : ∀ x, SquareComplete (f x)) (B : Nat)
    (upper : ∀ u : Vertex d→Nat→Prop,
      PrimeCount (JoinedTruth (fun x (y : Vertex m) => u x (Rank y))) ≤ B) :
    PrimeCount (JoinedTruth f) ≤ B := by
  rw [joined_count]
  apply bulk_count_le_rank_profile f comp B
  intro u
  rw [←joined_count]
  exact upper u

def BulkTurn {d m : Nat} (v : Vertex m) (f : Vertex d→Vertex m→Prop) :
    Vertex d→Vertex m→Prop :=
  fun x y => f x (TurnVertex v y)

theorem bulk_turn_joint {d m : Nat} (v : Vertex m) (f : Vertex d→Vertex m→Prop) :
    JoinedTruth (BulkTurn v f) = TurnTruth (Joint (fun _ : Fin d => false) v) (JoinedTruth f) := by
  funext x
  have h₁ : Outer (TurnVertex (Joint (fun _ : Fin d => false) v) x) = Outer x := by
    funext i; simp [Outer,TurnVertex,Tone]
  have h₂ : Inner (TurnVertex (Joint (fun _ : Fin d => false) v) x) = TurnVertex v (Inner x) := by
    funext i; simp [Inner,TurnVertex]
  simp [JoinedTruth,BulkTurn,TurnTruth,h₁,h₂]

theorem joined_common_orientation_profile_bound {d m : Nat} (f : Vertex d→Vertex m→Prop)
    (v : Vertex m) (comp : ∀ x, SquareComplete (BulkTurn v f x)) (B : Nat)
    (upper : ∀ u : Vertex d→Nat→Prop,
      PrimeCount (JoinedTruth (fun x (y : Vertex m) => u x (Rank y))) ≤ B) :
    PrimeCount (JoinedTruth f) ≤ B := by
  rw [←turn_count_invariant (Joint (fun _ : Fin d => false) v) (JoinedTruth f),←bulk_turn_joint]
  exact joined_profile_bound (BulkTurn v f) comp B upper

#print axioms prime_joint
#print axioms pairList_nodup
#print axioms joined_count
#print axioms joined_profile_bound
#print axioms joined_common_orientation_profile_bound
end PrimeFlipBulk
