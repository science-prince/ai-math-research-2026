import Lean

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

open Std Lean.Grind
namespace Capacity53

universe u v
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
variable {X : Type v}

def mx (x y : R) : R := if x ≤ y then y else x
def mn (x y : R) : R := if x ≤ y then x else y
theorem left_mx (x y : R) : x ≤ mx x y := by unfold mx; split <;> grind
theorem right_mx (x y : R) : y ≤ mx x y := by unfold mx; split <;> grind
theorem mx_le {x y z : R} (a : x ≤ z) (b : y ≤ z) : mx x y ≤ z := by unfold mx; split <;> assumption
theorem mn_left (x y : R) : mn x y ≤ x := by unfold mn; split <;> grind
theorem mn_right (x y : R) : mn x y ≤ y := by unfold mn; split <;> grind
theorem le_mn {x y z : R} (a : z ≤ x) (b : z ≤ y) : z ≤ mn x y := by unfold mn; split <;> assumption
theorem mx_eq_left {x y : R} (h : y ≤ x) : mx x y = x := by unfold mx; split <;> grind
theorem mn_eq_left {x y : R} (h : x ≤ y) : mn x y = x := by unfold mn; simp [h]

def cost (K : X → R) (x y : X) : R := mx 0 (K y - K x)
def Inc (K G : X → R) : Prop := ∀ x y, G y ≤ G x + cost K x y
def Within (L U G : X → R) : Prop := ∀ x, L x ≤ G x ∧ G x ≤ U x
def Compat (K L U : X → R) : Prop := ∀ x y, L y ≤ U x + cost K x y
def Least (K L E : X → R) : Prop :=
  ∀ x, (∀ t, L t - cost K x t ≤ E x) ∧
      (∀ z, (∀ t, L t - cost K x t ≤ z) → E x ≤ z)
def Greatest (K U E : X → R) : Prop :=
  ∀ x, (∀ t, E x ≤ U t + cost K t x) ∧
      (∀ z, (∀ t, z ≤ U t + cost K t x) → z ≤ E x)

theorem cost_nonneg (K : X → R) (x y : X) : 0 ≤ cost K x y := left_mx 0 _
theorem cost_ge (K : X → R) (x y : X) : K y-K x ≤ cost K x y := right_mx 0 _
theorem cost_self (K : X → R) (x : X) : cost K x x = 0 := by unfold cost mx; grind
theorem cost_reverse_zero {K : X → R} {x y : X} (h : K x ≤ K y) : cost K y x = 0 := by
  unfold cost; apply mx_eq_left; grind
theorem cost_forward {K : X → R} {x y : X} (h : K x ≤ K y) : cost K x y = K y-K x := by
  unfold cost mx
  have H : 0 ≤ K y-K x := by grind
  simp [H]
theorem triangle (K : X → R) (x y z : X) : cost K x z ≤ cost K x y + cost K y z := by
  have h₁ := cost_nonneg K x y
  have h₂ := cost_nonneg K y z
  have h₃ := cost_ge K x y
  have h₄ := cost_ge K y z
  change mx 0 (K z-K x) ≤ cost K x y + cost K y z
  apply mx_le <;> grind

theorem all_envelopes {K L U E H : X → R}
    (he : Least K L E) (hh : Greatest K U H) :
    Inc K E ∧ Inc K H ∧ (∀ x, L x ≤ E x) ∧ (∀ x, H x ≤ U x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    apply (he y).2
    intro t
    have h₁ := (he x).1 t
    have h₂ := triangle K x y t
    grind
  · intro x y
    have h := (hh x).2 (H y-cost K x y)
    have h' : H y-cost K x y ≤ H x := by
      apply h; intro t
      have h₁ := (hh y).1 t
      have h₂ := triangle K t x y
      grind
    grind
  · intro x
    have h := (he x).1 x
    rw [cost_self] at h
    grind
  · intro x
    have h := (hh x).1 x
    rw [cost_self] at h
    grind

theorem feasibility {K L U E : X → R} (he : Least K L E) :
    Compat K L U ↔ ∃ G, Inc K G ∧ Within L U G := by
  constructor
  · intro h
    refine ⟨E, ?_, ?_⟩
    · intro x y
      apply (he y).2
      intro t
      have h₁ := (he x).1 t
      have h₂ := triangle K x y t
      grind
    · intro x
      constructor
      · have h₁ := (he x).1 x
        rw [cost_self] at h₁
        grind
      · apply (he x).2
        intro t
        have h₁ := h x t
        grind
  · rintro ⟨G,hg,hw⟩ x y
    have h₁ := hw y
    have h₂ := hw x
    have h₃ := hg x y
    grind

theorem envelope_order {K L U E H G : X → R}
    (he : Least K L E) (hh : Greatest K U H) (hg : Inc K G) (hw : Within L U G) :
    ∀ x, E x ≤ G x ∧ G x ≤ H x := by
  intro x
  constructor
  · apply (he x).2; intro t
    have h₁ := (hw t).1
    have h₂ := hg x t
    grind
  · apply (hh x).2; intro t
    have h₁ := (hw t).2
    have h₂ := hg t x
    grind

theorem mx_inc {K F G : X → R} (hf : Inc K F) (hg : Inc K G) :
    Inc K (fun x => mx (F x) (G x)) := by
  intro x y
  apply mx_le
  · have h₁ := left_mx (F x) (G x)
    have h₂ := hf x y
    grind
  · have h₁ := right_mx (F x) (G x)
    have h₂ := hg x y
    grind

theorem mn_inc {K F G : X → R} (hf : Inc K F) (hg : Inc K G) :
    Inc K (fun x => mn (F x) (G x)) := by
  intro x y
  have h₁: mn (F y) (G y) ≤ F x + cost K x y := by
    exact IsPreorder.le_trans _ _ _ (mn_left _ _) (hf x y)
  have h₂: mn (F y) (G y) ≤ G x + cost K x y := by
    exact IsPreorder.le_trans _ _ _ (mn_right _ _) (hg x y)
  change mn (F y) (G y) ≤ (if F x ≤ G x then F x else G x) + cost K x y
  split <;> assumption

theorem raise_inc (K : X → R) (a : X) (r : R) :
    Inc K (fun x => r-cost K x a) := by
  intro x y
  have h := triangle K x y a
  grind

theorem lower_inc (K : X → R) (a : X) (r : R) :
    Inc K (fun x => r+cost K a x) := by
  intro x y
  have h := triangle K a x y
  grind

def rangeFor (K E : X → R) : List (X × R) → X → R
  | [], x => E x
  | p :: ps, x => mx (rangeFor K E ps x) (p.2-cost K x p.1)

theorem range_inc {K E : X → R} (hE : Inc K E) (ps : List (X × R)) :
    Inc K (rangeFor K E ps) := by
  induction ps with
  | nil => exact hE
  | cons p ps ih =>
    exact mx_inc ih (raise_inc K p.1 p.2)

theorem range_le {K E : X → R} (ps : List (X × R)) (x : X) (r : R)
    (he : E x ≤ r) (hp : ∀ p ∈ ps, p.2 ≤ r+cost K x p.1) :
    rangeFor K E ps x ≤ r := by
  induction ps with
  | nil => exact he
  | cons p ps ih =>
    unfold rangeFor
    apply mx_le (ih fun a ha => hp a (by simp [ha]))
    have hh := hp p (by simp)
    grind

theorem e_le_range (K E : X → R) (ps : List (X × R)) (x : X) :
    E x ≤ rangeFor K E ps x := by
  induction ps with
  | nil => unfold rangeFor; grind
  | cons p ps ih =>
    unfold rangeFor
    exact IsPreorder.le_trans _ _ _ ih (left_mx _ _)

theorem pin_le_range (K E : X → R) (ps : List (X × R)) {p : X × R} (hp : p ∈ ps) :
    p.2 ≤ rangeFor K E ps p.1 := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    unfold rangeFor
    rcases List.mem_cons.mp hp with h | h
    · subst q
      have H := right_mx (rangeFor K E qs p.1) (p.2-cost K p.1 p.1)
      rw [cost_self] at H ⊢
      grind
    · exact IsPreorder.le_trans _ _ _ (ih h) (left_mx _ _)

theorem pin_list {K E H : X → R} (hE : Inc K E) (hH : Inc K H)
    (EH : ∀ x, E x ≤ H x) (xs : List (X × R))
    (hb : ∀ p ∈ xs, E p.1 ≤ p.2 ∧ p.2 ≤ H p.1)
    (hc : ∀ p ∈ xs, ∀ q ∈ xs, q.2 ≤ p.2 + cost K p.1 q.1) :
    ∃ G, Inc K G ∧ Within E H G ∧ ∀ p ∈ xs, G p.1 = p.2 := by
  refine ⟨rangeFor K E xs,range_inc hE xs,?_,?_⟩
  · intro x
    refine ⟨e_le_range K E xs x, range_le xs x _ (EH x) ?_⟩
    intro p hp
    have h₁ := (hb p hp).2
    have h₂ := hH x p.1
    grind
  · intro p hp
    have a := pin_le_range K E xs hp
    have b := range_le xs p.1 p.2 (hb p hp).1 (hc p hp)
    grind

theorem pin_greatest {K E H : X → R} (hE : Inc K E) (hH : Inc K H)
    (EH : ∀ x, E x ≤ H x) {a : X} {r : R} (lo : E a ≤ r) (hi : r ≤ H a) :
    let G := fun x => mn (H x) (r + cost K a x)
    Inc K G ∧ Within E H G ∧ G a = r ∧
    ∀ T, Inc K T → Within E H T → T a = r → ∀ x, T x ≤ G x := by
  dsimp
  refine ⟨mn_inc hH (lower_inc K a r),?_,?_,?_⟩
  · intro x
    refine ⟨le_mn (EH x) ?_,mn_left _ _⟩
    have h := hE a x
    grind
  · rw [cost_self]
    have h : r+0 = r := by grind
    rw [h]
    unfold mn
    split <;> grind
  · intro T hT bw pa x
    apply le_mn (bw x).2
    have h := hT a x
    grind

theorem pin_least {K E H : X → R} (hE : Inc K E) (hH : Inc K H)
    (EH : ∀ x, E x ≤ H x) {a : X} {r : R} (lo : E a ≤ r) (hi : r ≤ H a) :
    let G := fun x => mx (E x) (r - cost K x a)
    Inc K G ∧ Within E H G ∧ G a = r ∧
    ∀ T, Inc K T → Within E H T → T a = r → ∀ x, G x ≤ T x := by
  dsimp
  refine ⟨mx_inc hE (raise_inc K a r),?_,?_,?_⟩
  · intro x
    refine ⟨left_mx _ _,mx_le (EH x) ?_⟩
    have h := hH x a
    grind
  · rw [cost_self]
    have h : r-0 = r := by grind
    rw [h]
    unfold mx
    split <;> grind
  · intro T hT bw pa x
    apply mx_le (bw x).1
    have h := hT x a
    grind

theorem gap_range {K E H : X → R} (hE : Inc K E) (hH : Inc K H)
    (EH : ∀ x, E x ≤ H x) {a b : X} (hab : K a ≤ K b) (d : R) :
    (∃ G, Inc K G ∧ Within E H G ∧ G b-G a = d) ↔
      mx 0 (E b-H a) ≤ d ∧ d ≤ mn (K b-K a) (H b-E a) := by
  have f := cost_forward hab
  have r := cost_reverse_zero hab
  constructor
  · rintro ⟨G,hG,hW,h⟩
    have h₁ := hG a b
    have h₂ := hG b a
    have h₃ := hW a
    have h₄ := hW b
    rw [f] at h₁
    rw [r] at h₂
    exact ⟨mx_le (by grind) (by grind),le_mn (by grind) (by grind)⟩
  · rintro ⟨dl,du⟩
    have d0 : 0 ≤ d := IsPreorder.le_trans _ _ _ (left_mx _ _) dl
    have d1 : E b-H a ≤ d := IsPreorder.le_trans _ _ _ (right_mx _ _) dl
    have d2 : d ≤ K b-K a := IsPreorder.le_trans _ _ _ du (mn_left _ _)
    have d3 : d ≤ H b-E a := IsPreorder.le_trans _ _ _ du (mn_right _ _)
    let v := mx (E a) (E b-d)
    have va : E a ≤ v := left_mx _ _
    have vb : E b ≤ v+d := by have z := right_mx (E a) (E b-d); grind
    have ha : v ≤ H a := mx_le (EH a) (by grind)
    have hb : v ≤ H b-d := mx_le (by grind) (by have h := EH b; grind)
    have hbp : v+d ≤ H b := by grind
    obtain ⟨G,hg,hw,hp⟩ := pin_list hE hH EH [(a,v),(b,v+d)]
      (by intro p h; simp at h; rcases h with h|h <;> subst p <;> exact ⟨by assumption,by assumption⟩)
      (by
        intro p hp q hq
        simp at hp hq
        rcases hp with hp|hp <;> rcases hq with hq|hq <;> subst p <;> subst q
        · simp only [cost_self]; grind
        · rw [f]; grind
        · rw [r]; grind
        · simp only [cost_self]; grind)
    have pa : G a = v := hp (a,v) (by simp)
    have pb : G b = v+d := hp (b,v+d) (by simp)
    refine ⟨G,hg,hw,?_⟩
    grind

theorem beta_overhang {a b β : R} (hβ : 1 ≤ β) (h : a ≤ b) :
    (β-1)*a ≤ β*b-a := by
  have u := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ β by grind)
  grind

theorem blend_gap {a b Fₐ Fᵦ : R} {M : R}
    (h : a ≤ b) (hM : 0 ≤ M) (ht : Fₐ ≤ Fᵦ) :
    0 ≤ mn (M*(b-a)) (Fᵦ-Fₐ) := by
  have u := OrderedRing.mul_nonneg hM (show 0 ≤ b-a by grind)
  apply le_mn u
  grind


/-- The earliest quantile is a running supremum after detrending by S. -/
def Oracle (q S H : R → R) : Prop :=
  ∀ x, (∀ t, t ≤ x → q t-S t ≤ H x-S x) ∧
      (∀ z, (∀ t, t ≤ x → q t-S t ≤ z) → H x-S x ≤ z)
def Slope (S H : R → R) : Prop :=
  ∀ x y, x ≤ y → S y-S x ≤ H y-H x

theorem earliest {q S H : R → R} (ho : Oracle q S H) :
    Slope S H ∧ (∀ x, q x ≤ H x) ∧
    ∀ G, Slope S G → (∀ x, q x ≤ G x) → ∀ x, H x ≤ G x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y xy
    have h : H x-S x ≤ H y-S y := by
      apply (ho x).2
      intro t tx
      exact (ho y).1 t (IsPreorder.le_trans _ _ _ tx xy)
    grind
  · intro x
    have h := (ho x).1 x (IsPreorder.le_refl _)
    grind
  · intro G hg qg x
    have h : H x-S x ≤ G x-S x := by
      apply (ho x).2
      intro t tx
      have a := hg t x tx
      have b := qg t
      grind
    grind

/-- An upper quantile bound is feasible iff it lies above the earliest law. -/
theorem upper_wedge {q S H B : R → R} (ho : Oracle q S H) :
    (∃ G, Slope S G ∧ Within q B G) ↔ (∀ x, H x ≤ B x) := by
  have he := earliest ho
  constructor
  · rintro ⟨G,hg,hw⟩ x
    exact IsPreorder.le_trans _ _ _ (he.2.2 G hg (fun t => (hw t).1) x) (hw x).2
  · intro hb
    exact ⟨H,he.1,fun x => ⟨he.2.1 x,hb x⟩⟩

/-- The directional pair constraint bounds the envelope in capacity space. -/
theorem cap_wedge {q S J B : R → R} (ho : Oracle q S J) :
    (∀ r p, r ≤ p → q r + S p-S r ≤ B p) ↔ ∀ p, J p ≤ B p := by
  constructor
  · intro h p
    have z : J p-S p ≤ B p-S p := by
      apply (ho p).2
      intro r hr
      have a := h r p hr
      grind
    grind
  · intro h r p hr
    have z := (ho p).1 r hr
    have a := h p
    grind

/-- Left approach of the source excludes a false earlier inverse on a flat of K. -/
theorem inverse_flat_safe {K q J H : R → R}
    (ho : Oracle (fun x => K (q x)) (fun x => x) J)
    (mono : ∀ x y, x ≤ y → K x ≤ K y)
    (ident : ∀ p, K (H p) = J p)
    (approach : ∀ y p, y < q p → ∃ r, r < p ∧ y ≤ q r) :
    ∀ p, q p ≤ H p := by
  intro p
  by_cases h : q p ≤ H p
  · exact h
  exfalso
  have e : H p < q p := by grind
  obtain ⟨r,hr,hqr⟩ := approach (H p) p e
  have a := mono _ _ hqr
  have b := (ho p).1 r (Preorder.le_of_lt hr)
  have c := ident p
  grind

theorem uniform_delay {q S H : R → R} (ho : Oracle q S H)
    (mono : ∀ x t, t ≤ x → q t ≤ q x) (S0 : ∀ t, 0 ≤ S t) (x : R) :
    H x-q x ≤ S x := by
  have h : H x-S x ≤ q x := by
    apply (ho x).2
    intro t tx
    have a := mono x t tx
    have b := S0 t
    grind
  grind

/-- Quadratic CDF example: complete square when maximizing t+(1-t²)/M. -/
theorem square_complete {t M : R} (hM : 0 < M) :
    t+(1-t*t)/M = 1/M+M/4-(t-M/2)*(t-M/2)/M := by
  have hM' : M ≠ 0 := Preorder.ne_of_gt hM
  grind
#print axioms left_mx
#print axioms mn_inc
#print axioms cost_reverse_zero
#print axioms triangle
#print axioms all_envelopes
#print axioms feasibility
#print axioms envelope_order
#print axioms pin_list
#print axioms pin_greatest
#print axioms pin_least
#print axioms gap_range
#print axioms beta_overhang
#print axioms blend_gap
#print axioms earliest
#print axioms upper_wedge
#print axioms cap_wedge
#print axioms inverse_flat_safe
#print axioms uniform_delay
#print axioms square_complete
end Capacity53
