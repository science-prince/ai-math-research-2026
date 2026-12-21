import Std

/-! Core face-level verification of single-block substitution. ImageSpec ties a
local face to the ternary output it induces. Counting and the bridge to official
Finset endpoints are handled in the paper checkpoint, not assumed here. -/
namespace WiderSubstitution

abbrev Point (ι : Type) := ι → Bool
abbrev Pattern (ι : Type) := ι → Option Bool

def FitsBit (u : Option Bool) (b : Bool) : Prop :=
  ∀ c, u = some c → b = c

def BitLe (u v : Option Bool) : Prop :=
  ∀ b, v = some b → u = some b

def Hits (p : Pattern ι) (x : Point ι) : Prop := ∀ i, FitsBit (p i) (x i)
def FaceLe (p q : Pattern ι) : Prop := ∀ i, BitLe (p i) (q i)
def free (ι : Type) : Pattern ι := fun _ => none
def pointIn (p : Pattern ι) : Point ι := fun i => (p i).getD false

def InnerPrime (f : Point ι → Prop) (p : Pattern ι) : Prop :=
  (∀ x, Hits p x → f x) ∧ ∀ q, FaceLe p q → (∀ x, Hits q x → f x) → p = q

def PTrue (F : Point α → Point β → Prop) (p : Pattern α) (t : Pattern β) : Prop :=
  ∀ x, Hits p x → ∀ y, Hits t y → F x y

def PPrime (F : Point α → Point β → Prop) (p : Pattern α) (t : Pattern β) : Prop :=
  PTrue F p t ∧ ∀ q r, FaceLe p q → FaceLe t r → PTrue F q r → p = q ∧ t = r

def OTrue (g : Bool → Point β → Prop) (u : Option Bool) (t : Pattern β) : Prop :=
  ∀ b, FitsBit u b → ∀ y, Hits t y → g b y

def OPrime (g : Bool → Point β → Prop) (u : Option Bool) (t : Pattern β) : Prop :=
  OTrue g u t ∧ ∀ v r, BitLe u v → FaceLe t r → OTrue g v r → u = v ∧ t = r

def ImageSpec (h : Point α → Bool) (p : Pattern α) (u : Option Bool) : Prop :=
  ∀ b, FitsBit u b ↔ ∃ x, Hits p x ∧ h x = b

private theorem bit_le_iff {u v : Option Bool} :
    BitLe u v ↔ ∀ b, FitsBit u b → FitsBit v b := by
  constructor
  · intro e b hb c hc
    exact hb c (e c hc)
  · intro h c hc
    cases u with
    | none =>
      have he : (!c) = c := h (!c) (by simp [FitsBit]) c hc
      cases c <;> simp at he
    | some d =>
      have he : d = c := h d (by intro t hd; exact Option.some.inj hd) c hc
      exact congrArg some he

private theorem bit_antisymm {u v : Option Bool} (h : BitLe u v) (k : BitLe v u) :
    u = v := by
  cases v with
  | none =>
    cases u with
    | none => rfl
    | some b => have he := k b rfl; contradiction
  | some b => exact h b rfl

private theorem hit_point (p : Pattern ι) : Hits p (pointIn p) := by
  intro i b hi
  simp [pointIn, hi]

private theorem hit_free (x : Point ι) : Hits (free ι) x := by
  intro i
  simp [free, FitsBit]

private theorem face_refl (p : Pattern ι) : FaceLe p p := fun _ _ h => h

private theorem le_free (p : Pattern ι) : FaceLe p (free ι) := by
  intro i
  simp [BitLe, free]

private theorem free_le_eq {q : Pattern ι} (h : FaceLe (free ι) q) : free ι = q := by
  funext i
  cases e : q i with
  | none => rfl
  | some b => exact h i b e

private theorem hit_of_le {p q : Pattern ι} (w : FaceLe p q) {x : Point ι}
    (hx : Hits p x) : Hits q x := fun i b hb => hx i b (w i b hb)

private theorem spec_unique {h : Point α → Bool} {p : Pattern α} {u v : Option Bool}
    (s : ImageSpec h p u) (t : ImageSpec h p v) : u = v :=
  bit_antisymm
    (bit_le_iff.mpr fun b hb => (t b).mpr ((s b).mp hb))
    (bit_le_iff.mpr fun b hb => (s b).mpr ((t b).mp hb))

private theorem spec_free (h : Point α → Bool) (surj : ∀ b, ∃ x, h x = b) :
    ImageSpec h (free α) none := by
  intro b
  constructor
  · intro _
    obtain ⟨x, hx⟩ := surj b
    exact ⟨x, hit_free x, hx⟩
  · intro _
    simp [FitsBit]

private theorem spec_const {h : Point α → Bool} {p : Pattern α} {b : Bool}
    (c : ∀ x, Hits p x → h x = b) : ImageSpec h p (some b) := by
  intro d
  constructor
  · intro hd
    have he := hd b rfl
    exact ⟨pointIn p, hit_point p, (c _ (hit_point p)).trans he.symm⟩
  · rintro ⟨x, hx, hd⟩ e he
    exact hd.symm.trans ((c _ hx).trans (Option.some.inj he))

private theorem two (b v : Bool) : b = v ∨ b = !v := by cases b <;> cases v <;> decide

private theorem spec_exists (h : Point α → Bool) (p : Pattern α) : ∃ u, ImageSpec h p u := by
  classical
  let b := h (pointIn p)
  by_cases ex : ∃ x, Hits p x ∧ h x = !b
  · refine ⟨none, ?_⟩
    intro v
    constructor
    · intro _
      rcases two v b with hv | hv
      · exact ⟨pointIn p, hit_point p, hv.symm⟩
      · rw [hv]
        exact ex
    · intro _
      simp [FitsBit]
  · refine ⟨some b, spec_const ?_⟩
    intro x hx
    rcases two (h x) b with hb | hb
    · exact hb
    · exact False.elim (ex ⟨x, hx, hb⟩)

private theorem image_le {h : Point α → Bool} {p q : Pattern α} {u v : Option Bool}
    (pq : FaceLe p q) (s : ImageSpec h p u) (t : ImageSpec h q v) : BitLe u v := by
  apply bit_le_iff.mpr
  intro b hb
  obtain ⟨x, hx, hv⟩ := (s b).mp hb
  exact (t b).mpr ⟨x, hit_of_le pq hx, hv⟩

private theorem product_truth {h : Point α → Bool} {p : Pattern α} {u : Option Bool}
    {g : Bool → Point β → Prop} {t : Pattern β} (s : ImageSpec h p u) :
    PTrue (fun x y => g (h x) y) p t ↔ OTrue g u t := by
  constructor
  · intro f b hb y hy
    obtain ⟨x, hx, he⟩ := (s b).mp hb
    rw [← he]
    exact f x hx y hy
  · intro f x hx y hy
    exact f (h x) ((s (h x)).mpr ⟨x, hx, rfl⟩) y hy

theorem substitution_prime_iff {h : Point α → Bool} {g : Bool → Point β → Prop}
    {p : Pattern α} {t : Pattern β} {u : Option Bool}
    (surj : ∀ b, ∃ x, h x = b) (sp : ImageSpec h p u) :
    PPrime (fun x y => g (h x) y) p t ↔
      OPrime g u t ∧ (match u with
        | none => p = free α
        | some b => InnerPrime (fun x => h x = b) p) := by
  constructor
  · rintro ⟨ht, hmax⟩
    have ot : OTrue g u t := (product_truth sp).mp ht
    refine ⟨⟨ot, ?_⟩, ?_⟩
    · intro v r uv tr gr
      cases v with
      | none =>
        have sf := spec_free h surj
        have eq := hmax (free α) r (le_free p) tr ((product_truth sf).mpr gr)
        have su : ImageSpec h (free α) u := by rw [← eq.1]; exact sp
        exact ⟨spec_unique su sf, eq.2⟩
      | some b =>
        have e : u = some b := uv b rfl
        have eq := hmax p r (face_refl p) tr ((product_truth sp).mpr (by rw [e]; exact gr))
        exact ⟨e, eq.2⟩
    · cases u with
      | none =>
        exact (hmax (free α) t (le_free p) (face_refl t)
          ((product_truth (spec_free h surj)).mpr ot)).1
      | some b =>
        refine ⟨(fun x hx => ((sp (h x)).mpr ⟨x, hx, rfl⟩) b rfl), ?_⟩
        intro q pq q_const
        exact (hmax q t pq (face_refl t) ((product_truth (spec_const q_const)).mpr ot)).1
  · rintro ⟨hout, hin⟩
    refine ⟨(product_truth sp).mpr hout.1, ?_⟩
    intro q r pq tr ht
    obtain ⟨v, sq⟩ := spec_exists h q
    obtain ⟨uv, rt⟩ := hout.2 v r (image_le pq sp sq) tr ((product_truth sq).mp ht)
    rw [← uv] at sq
    refine ⟨?_, rt⟩
    cases u with
    | none =>
      change p = free α at hin
      rw [hin] at pq
      exact hin.trans (free_le_eq pq)
    | some b =>
      exact hin.2 q pq fun x hx => ((sq (h x)).mpr ⟨x, hx, rfl⟩) b rfl

/-! The one-coordinate deletion rule matches the pinned primeCount definition:
freeing a literal is enough to test maximality in the cubic inclusion order. -/
def dropLiteral [DecidableEq ι] (p : Pattern ι) (i : ι) : Pattern ι :=
  fun j => if j = i then none else p j

private theorem le_drop [DecidableEq ι] (p : Pattern ι) (i : ι) :
    FaceLe p (dropLiteral p i) := by
  intro j b h
  by_cases e : j = i
  · simp [dropLiteral, e] at h
  · simpa [dropLiteral, e] using h

theorem prime_iff_literal_deletions [DecidableEq ι] {f : Point ι → Prop} {p : Pattern ι} :
    InnerPrime f p ↔ (∀ x, Hits p x → f x) ∧
      ∀ i b, p i = some b → ¬ (∀ x, Hits (dropLiteral p i) x → f x) := by
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    intro i b hb hd
    have he := congrFun (hm (dropLiteral p i) (le_drop p i) hd) i
    simp [dropLiteral, hb] at he
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    intro q pq hq
    funext i
    cases qi : q i with
    | some b => exact pq i b qi
    | none =>
      cases pi : p i with
      | none => rfl
      | some b =>
        exfalso
        apply hm i b pi
        have dq : FaceLe (dropLiteral p i) q := by
          intro j t hj
          by_cases je : j = i
          · simp [je, qi] at hj
          · simpa [dropLiteral, je] using pq j t hj
        exact fun x hx => hq x (hit_of_le dq hx)

#print axioms prime_iff_literal_deletions

#print axioms substitution_prime_iff
end WiderSubstitution
