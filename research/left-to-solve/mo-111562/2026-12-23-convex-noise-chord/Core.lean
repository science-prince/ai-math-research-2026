import Lean

namespace ChordNoise

-- The scalar deterministic statement has no topological assumptions once the
-- endpoints of each nonempty feasible observation fiber are supplied.
def ErrorBound {α β : Type} (Fits : α → β → Prop) (c : α → Rat)
    (est : β → Rat) (r : Rat) : Prop :=
  ∀ a y, Fits a y → est y - r ≤ c a ∧ c a ≤ est y + r

def PairBound {α β : Type} (Fits : α → β → Prop) (c : α → Rat) (r : Rat) : Prop :=
  ∀ a b y, Fits a y → Fits b y → c a - c b ≤ 2 * r

def mid (lo hi : Rat) : Rat := (lo + hi) / 2

theorem endpoints_midpoint {lo hi c r : Rat}
    (hlo : lo ≤ c) (hhi : c ≤ hi) (hw : hi - lo ≤ 2 * r) :
    mid lo hi - r ≤ c ∧ c ≤ mid lo hi + r := by
  unfold mid
  grind

theorem estimator_forces_pair_bound {α β : Type} {Fits : α → β → Prop} {c : α → Rat}
    {est : β → Rat} {r : Rat} (h : ErrorBound Fits c est r) :
    PairBound Fits c r := by
  intro a b y ha hb
  have h₁ := (h a y ha).2
  have h₂ := (h b y hb).1
  grind

theorem midpoint_achieves_pair_bound {α β : Type} {Fits : α → β → Prop} {c : α → Rat}
    {r : Rat} (aLo aHi : β → α)
    (hfit : ∀ y, (∃ a, Fits a y) → Fits (aLo y) y ∧ Fits (aHi y) y)
    (hends : ∀ a y, Fits a y → c (aLo y) ≤ c a ∧ c a ≤ c (aHi y))
    (h : PairBound Fits c r) :
    ErrorBound Fits c (fun y => mid (c (aLo y)) (c (aHi y))) r := by
  intro a y ha
  have hy := hfit y ⟨a, ha⟩
  have hz := hends a y ha
  exact endpoints_midpoint hz.1 hz.2 (h (aHi y) (aLo y) y hy.2 hy.1)

theorem exact_scalar_minimax {α β : Type} {Fits : α → β → Prop} {c : α → Rat}
    {r : Rat} (aLo aHi : β → α)
    (hfit : ∀ y, (∃ a, Fits a y) → Fits (aLo y) y ∧ Fits (aHi y) y)
    (hends : ∀ a y, Fits a y → c (aLo y) ≤ c a ∧ c a ≤ c (aHi y)) :
    (∃ est, ErrorBound Fits c est r) ↔ PairBound Fits c r := by
  constructor
  · rintro ⟨est, he⟩
    exact estimator_forces_pair_bound he
  · intro h
    exact ⟨_, midpoint_achieves_pair_bound aLo aHi hfit hends h⟩

def noisy {α β : Type} (J : α → β → Rat) (K : (β → Rat) → Prop)
    (p : α) (y : β → Rat) : Prop := K (fun i => y i - J p i)

theorem indistinguishable_iff_difference {α β : Type}
    (J : α → β → Rat) (K : (β → Rat) → Prop) (a b : α) :
    (∃ y, noisy J K a y ∧ noisy J K b y) ↔
    ∃ u v : β → Rat, K u ∧ K v ∧ ∀ i, J a i - J b i = v i - u i := by
  constructor
  · rintro ⟨y, ha, hb⟩
    refine ⟨_, _, ha, hb, ?_⟩
    intro i
    grind
  · rintro ⟨u, v, hu, hv, h⟩
    refine ⟨fun i => J a i + u i, ?_, ?_⟩
    · unfold noisy
      suffices he : (fun i => J a i + u i - J a i) = u by simpa only [he] using hu
      funext i
      grind
    · unfold noisy
      suffices he : (fun i => J a i + u i - J b i) = v by simpa only [he] using hv
      funext i
      have hi := h i
      grind

-- Exact, finite ground-state transform on a path. The analytic use of
-- Sobolev fibers and their limiting geometry is separate (PROOF.md).
def sq (x : Rat) := x * x

structure Site where
  w : Rat
  x : Rat

def Site.val (s : Site) := s.w * s.x

def headWeight : List Site → Rat
  | [] => 0
  | s :: _ => s.w

def energy (s : Site) : List Site → Rat
  | [] => sq s.val
  | t :: ts => sq (s.val - t.val) + energy t ts

def mass : List Site → Rat
  | [] => 0
  | t :: ts => sq t.val + mass ts

def edgeForm (s : Site) : List Site → Rat
  | [] => 0
  | t :: ts => s.w * t.w * sq (s.x - t.x) + edgeForm t ts

def residual (lam prev : Rat) : List Site → Rat
  | [] => 0
  | t :: ts =>
    t.w * ((2-lam) * t.w - prev - headWeight ts) * sq t.x + residual lam t.w ts

def boundary : Site := ⟨0,0⟩

theorem edge_identity (a b x y : Rat) :
    sq (a*x - b*y) = a*b*sq (x-y) + a*(a-b)*sq x + b*(b-a)*sq y := by
  unfold sq
  grind

theorem path_transform (lam : Rat) (s : Site) (ts : List Site) :
    energy s ts =
      lam * mass ts + edgeForm s ts + s.w * (s.w - headWeight ts) * sq s.x +
        residual lam s.w ts := by
  induction ts generalizing s with
  | nil =>
    unfold energy mass edgeForm headWeight Site.val residual sq
    grind
  | cons t ts ih =>
    simp only [energy, mass, edgeForm, headWeight, residual, Site.val]
    rw [ih, edge_identity]
    simp only [sq, headWeight]
    grind

theorem dirichlet_transform (lam : Rat) (ts : List Site) :
    energy boundary ts = lam * mass ts + edgeForm boundary ts + residual lam 0 ts := by
  rw [path_transform lam boundary ts]
  unfold boundary
  grind

def supersol (lam prev : Rat) : List Site → Prop
  | [] => True
  | t :: ts => prev + headWeight ts ≤ (2-lam)*t.w ∧ supersol lam t.w ts

theorem sq_nonnegative (x : Rat) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have hn : 0 ≤ -x := by grind
    have he : x*x = (-x)*(-x) := by grind
    rw [he]
    exact Rat.mul_nonneg hn hn

theorem edges_nonnegative (s : Site) (ts : List Site) (hs : 0 ≤ s.w)
    (ht : ∀ t ∈ ts, 0 ≤ t.w) : 0 ≤ edgeForm s ts := by
  induction ts generalizing s with
  | nil => simp only [edgeForm, Rat.le_refl]
  | cons t ts ih =>
    refine Rat.add_nonneg ?_ (ih t (ht t (List.mem_cons_self ..)) (fun v hv => ht v (List.mem_cons_of_mem _ hv)))
    exact Rat.mul_nonneg (Rat.mul_nonneg hs (ht t (List.mem_cons_self ..))) (sq_nonnegative _)

theorem residual_nonnegative (lam prev : Rat) (ts : List Site)
    (ht : ∀ t ∈ ts, 0 ≤ t.w) (hsol : supersol lam prev ts) :
    0 ≤ residual lam prev ts := by
  induction ts generalizing prev with
  | nil => simp only [residual, Rat.le_refl]
  | cons t ts ih =>
    simp only [supersol] at hsol
    have h := hsol.1
    have hnon : 0 ≤ (2-lam) * t.w - prev - headWeight ts := by grind
    refine Rat.add_nonneg ?_ (ih t.w (fun v hv => ht v (List.mem_cons_of_mem _ hv)) hsol.2)
    exact Rat.mul_nonneg (Rat.mul_nonneg (ht t (List.mem_cons_self ..)) hnon) (sq_nonnegative _)

theorem discrete_dirichlet (lam : Rat) (ts : List Site)
    (ht : ∀ t ∈ ts, 0 ≤ t.w) (hsol : supersol lam 0 ts) :
    lam * mass ts ≤ energy boundary ts := by
  rw [dirichlet_transform lam ts]
  have he : 0 ≤ edgeForm boundary ts := edges_nonnegative boundary ts (Rat.le_refl) ht
  have hr := residual_nonnegative lam 0 ts ht hsol
  grind

theorem pair_bound_iff_difference {α β : Type}
    (J : α → β → Rat) (K : (β → Rat) → Prop) (c : α → Rat) (r : Rat) :
    PairBound (noisy J K) c r ↔
    ∀ a b u v, K u → K v → (∀ i, J a i - J b i = v i - u i) → c a - c b ≤ 2*r := by
  constructor
  · intro hp a b u v hu hv hd
    obtain ⟨y, hay, hby⟩ := (indistinguishable_iff_difference J K a b).2 ⟨u, v, hu, hv, hd⟩
    exact hp a b y hay hby
  · intro hp a b y hay hby
    obtain ⟨u, v, hu, hv, hd⟩ := (indistinguishable_iff_difference J K a b).1 ⟨y, hay, hby⟩
    exact hp a b u v hu hv hd

-- Algebraic core of the contrast comparison, with the positive spectral
-- factor supplied abstractly. For the continuum application q = pi squared.
theorem compare_contrast_rayleigh {a b q g f : Rat} (hq : 0 < q) (hf : 0 < f)
    (hg : sq a ≤ sq b * sq g) (hi : q * sq g ≤ f) :
    sq a / f ≤ sq b / q := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hg (Rat.le_of_lt hq)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hi (sq_nonnegative b)
  have h₃ : sq a * q ≤ sq b * f := by grind
  have hy : (sq b / q) * q = sq b := Rat.div_mul_cancel (Rat.ne_of_gt hq)
  have hx : (sq a / f) * f = sq a := Rat.div_mul_cancel (Rat.ne_of_gt hf)
  apply Rat.le_of_mul_le_mul_right (c := f*q) _ (Rat.mul_pos hf hq)
  calc
    (sq a / f) * (f*q) = sq a * q := by
      rw [← Rat.mul_assoc, hx]
    _ ≤ sq b * f := h₃
    _ = (sq b / q) * (f*q) := by grind

theorem loss_positive_if_pair_exceeds {α β : Type} {Fits : α → β → Prop}
    {c : α → Rat} {est : β → Rat} {r : Rat} {a b : α} {y : β}
    (_ha : Fits a y) (_hb : Fits b y) (hd : 2*r < c a - c b) :
    r < c a - est y ∨ r < est y - c b := by
  by_cases h : r < c a - est y
  · exact Or.inl h
  · right
    have h' := Rat.not_lt.mp h
    grind

-- A two-site positive ground state exhibits exact attainment of the bound.
theorem two_site_equality (x : Rat) :
    energy boundary [⟨1,x⟩, ⟨1,x⟩] = mass [⟨1,x⟩, ⟨1,x⟩] := by
  simp only [energy, mass, boundary, Site.val, sq]
  grind

-- For linear interpolation over an interval of length h, this form,
-- multiplied by h/3, is the exact integral of the squared interpolant.
def consistentMass (s : Site) : List Site → Rat
  | [] => sq s.val
  | t :: ts => sq s.val + s.val * t.val + sq t.val + consistentMass t ts

theorem consistent_mass_balance (s : Site) (ts : List Site) :
    2 * consistentMass s ts = 6 * mass ts - energy s ts + 3 * sq s.val := by
  induction ts generalizing s with
  | nil =>
    simp only [consistentMass, mass, energy]
    grind
  | cons t ts ih =>
    have h := ih t
    simp only [consistentMass, mass, energy, sq] at *
    grind

theorem boundary_mass_balance (ts : List Site) :
    2 * consistentMass boundary ts = 6 * mass ts - energy boundary ts := by
  have h := consistent_mass_balance boundary ts
  have h' : sq boundary.val = 0 := by unfold sq boundary Site.val; grind
  rw [h'] at h
  grind

end ChordNoise

#print axioms ChordNoise.exact_scalar_minimax
#print axioms ChordNoise.indistinguishable_iff_difference
#print axioms ChordNoise.dirichlet_transform
#print axioms ChordNoise.discrete_dirichlet
#print axioms ChordNoise.pair_bound_iff_difference
#print axioms ChordNoise.compare_contrast_rayleigh
#print axioms ChordNoise.loss_positive_if_pair_exceeds
#print axioms ChordNoise.two_site_equality
#print axioms ChordNoise.boundary_mass_balance
