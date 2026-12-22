import Lean

namespace CappedCDF

universe u
variable {A : Type u}

/-- Directed budget from the cumulative density cap. -/
def dir (c : A → Rat) (x y : A) : Rat := max 0 (c x - c y)

def Rising (c f : A → Rat) : Prop :=
  ∀ x y, f x ≤ f y + dir c x y

def Between (l u f : A → Rat) : Prop := ∀ x, l x ≤ f x ∧ f x ≤ u x

theorem rmaxLeft (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]
  split <;> grind

theorem rmaxRight (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]
  split <;> grind

theorem rmaxLe (a b x : Rat) : max a b ≤ x ↔ a ≤ x ∧ b ≤ x := by
  rw [Rat.max_def]
  split <;> grind

theorem rminGe (a b x : Rat) : x ≤ min a b ↔ x ≤ a ∧ x ≤ b := by
  rw [Rat.min_def]
  split <;> grind

theorem dirNonneg (c : A → Rat) (x y : A) : 0 ≤ dir c x y :=
  rmaxLeft 0 (c x-c y)

theorem dirSelf (c : A → Rat) (x : A) : dir c x x = 0 := by
  unfold dir
  have hz : c x - c x = 0 := by grind
  rw [hz, Rat.max_def]
  split <;> grind

theorem dirForward (c : A → Rat) (x y : A) (h : c y ≤ c x) :
    dir c x y = c x-c y := by
  have hz : 0 ≤ c x-c y := by grind
  simp [dir, Rat.max_def, hz]

theorem dirBackward (c : A → Rat) (x y : A) (h : c x ≤ c y) :
    dir c x y = 0 := by
  unfold dir
  rw [Rat.max_def]
  split <;> grind

theorem dirTri (c : A → Rat) (x y z : A) :
    dir c x z ≤ dir c x y + dir c y z := by
  apply (rmaxLe 0 (c x-c z) _).mpr
  have hx := dirNonneg c x y
  have hy := dirNonneg c y z
  have hz := rmaxRight 0 (c x-c y)
  have hw := rmaxRight 0 (c y-c z)
  change c x-c y ≤ dir c x y at hz
  change c y-c z ≤ dir c y z at hw
  constructor <;> grind

theorem coneRising (c : A → Rat) (p : A) (h : Rat) :
    Rising c (fun x => h-dir c p x) := by
  intro x y
  have ht := dirTri c p x y
  grind

theorem risingMax {c f g : A → Rat} (hf : Rising c f) (hg : Rising c g) :
    Rising c (fun x => max (f x) (g x)) := by
  intro x y
  have fxy := hf x y
  have gxy := hg x y
  have fy := rmaxLeft (f y) (g y)
  have gy := rmaxRight (f y) (g y)
  apply (rmaxLe (f x) (g x) _).mpr
  constructor <;> grind

/-- Raise a baseline by each prescribed lower cone. -/
def rise (c g : A → Rat) : List (A × Rat) → A → Rat
  | [], x => g x
  | p::ps, x => max (p.2-dir c p.1 x) (rise c g ps x)

theorem riseRising {c g : A → Rat} (hg : Rising c g) (ps : List (A × Rat)) :
    Rising c (rise c g ps) := by
  induction ps with
  | nil => exact hg
  | cons p ps ih =>
      exact risingMax (coneRising c p.1 p.2) ih

theorem riseLe {c g : A → Rat} (ps : List (A × Rat)) (x : A) (v : Rat) :
    rise c g ps x ≤ v ↔ g x ≤ v ∧ ∀ p ∈ ps, p.2-dir c p.1 x ≤ v := by
  induction ps with
  | nil => simp [rise]
  | cons p ps ih =>
      simp only [rise, rmaxLe, ih, List.mem_cons]
      constructor
      · rintro ⟨hp, h0, hps⟩
        refine ⟨h0, ?_⟩
        intro q hq
        rcases hq with rfl | hq
        · exact hp
        · exact hps q hq
      · rintro ⟨h0, hall⟩
        exact ⟨hall p (Or.inl rfl), h0, fun q hq => hall q (Or.inr hq)⟩

theorem riseBase (c g : A → Rat) (ps : List (A × Rat)) (x : A) :
    g x ≤ rise c g ps x :=
  ((riseLe ps x _).mp (Rat.le_refl)).1

theorem risePin (c g : A → Rat) (ps : List (A × Rat)) (p : A × Rat)
    (hp : p ∈ ps) : p.2 ≤ rise c g ps p.1 := by
  have h := ((riseLe (c := c) (g := g) ps p.1 (rise c g ps p.1)).mp Rat.le_refl).2 p hp
  rw [dirSelf] at h
  grind

/-- The exact finite feasibility test with prescribed endpoint values. -/
theorem pinsIff {c l u : A → Rat} (hl : Rising c l) (hu : Rising c u)
    (hlu : ∀ x, l x ≤ u x) (ps : List (A × Rat)) :
    (∃ f, Rising c f ∧ Between l u f ∧ ∀ p ∈ ps, f p.1 = p.2) ↔
      ((∀ p ∈ ps, l p.1 ≤ p.2 ∧ p.2 ≤ u p.1) ∧
        ∀ p ∈ ps, ∀ q ∈ ps, p.2 ≤ q.2 + dir c p.1 q.1) := by
  constructor
  · rintro ⟨f,hf,hbox,hpins⟩
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
    · rw [← hpins p hp]
      exact hbox p.1
    · rw [← hpins p hp, ← hpins q hq]
      exact hf p.1 q.1
  · rintro ⟨hbox,hpins⟩
    refine ⟨rise c l ps, riseRising hl ps, ?_, ?_⟩
    · intro x
      refine ⟨riseBase c l ps x, (riseLe ps x _).mpr ⟨hlu x, ?_⟩⟩
      intro p hp
      have h := hu p.1 x
      have hh := (hbox p hp).2
      grind
    · intro p hp
      apply Rat.le_antisymm
      · apply (riseLe ps p.1 _).mpr
        refine ⟨(hbox p hp).1, ?_⟩
        intro q hq
        have h := hpins q hq p hp
        grind
      · exact risePin c l ps p hp

theorem twoPins {c l u : A → Rat} (hl : Rising c l) (hu : Rising c u)
    (hlu : ∀ x, l x ≤ u x) (a b : A) (p q : Rat)
    (hp : l a ≤ p ∧ p ≤ u a) (hq : l b ≤ q ∧ q ≤ u b)
    (h1 : p ≤ q + dir c a b) (h2 : q ≤ p + dir c b a) :
    ∃ f, Rising c f ∧ Between l u f ∧ f a = p ∧ f b = q := by
  obtain ⟨f,hf,hbox,hfvals⟩ := (pinsIff hl hu hlu [(a,p),(b,q)]).mpr (by
    refine ⟨?_,?_⟩
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    · intro x hx y hy
      simp at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp [dirSelf, Rat.add_zero]
      · exact h1
      · exact h2
      · simp [dirSelf, Rat.add_zero])
  exact ⟨f,hf,hbox,hfvals (a,p) (by simp),hfvals (b,q) (by simp)⟩

theorem windowBounds {c l u f : A → Rat} {a b : A}
    (hc : c a ≤ c b) (hf : Rising c f) (hbox : Between l u f) :
    max 0 (l b - u a) ≤ f b - f a ∧
      f b - f a ≤ min (c b - c a) (u b - l a) := by
  have h1 := hf a b
  have h2 := hf b a
  rw [dirBackward c a b hc, Rat.add_zero] at h1
  rw [dirForward c b a hc] at h2
  have ha := hbox a
  have hb := hbox b
  refine ⟨(rmaxLe _ _ _).mpr ⟨?_,?_⟩, (rminGe _ _ _).mpr ⟨?_,?_⟩⟩ <;> grind

theorem windowMax {c l u : A → Rat} (hl : Rising c l) (hu : Rising c u)
    (hlu : ∀ x, l x ≤ u x) {a b : A} (hc : c a ≤ c b) :
    ∃ f, Rising c f ∧ Between l u f ∧ f b - f a = min (c b - c a) (u b - l a) := by
  have hn : 0 ≤ c b - c a := by grind
  have hl1 := hl a b
  have hl2 := hl b a
  rw [dirBackward c a b hc, Rat.add_zero] at hl1
  rw [dirForward c b a hc] at hl2
  have ha := hlu a
  have hb := hlu b
  let z := min (c b - c a) (u b - l a)
  have hz0 : 0 ≤ z := (rminGe _ _ _).mpr ⟨hn,by grind⟩
  have hz1 : z ≤ c b - c a := by unfold z; rw [Rat.min_def]; split <;> grind
  have hz2 : z ≤ u b - l a := by unfold z; rw [Rat.min_def]; split <;> grind
  have hz3 : l b - l a ≤ z := (rminGe _ _ _).mpr ⟨by grind,by grind⟩
  obtain ⟨f,hf,hbox,hp,hq⟩ := twoPins hl hu hlu a b (l a) (l a+z)
    ⟨Rat.le_refl,ha⟩ ⟨by grind,by grind⟩
    (by rw [dirBackward c a b hc]; grind)
    (by rw [dirForward c b a hc]; grind)
  exact ⟨f,hf,hbox,by change f b - f a = z; grind⟩

theorem windowMin {c l u : A → Rat} (hl : Rising c l) (hu : Rising c u)
    (hlu : ∀ x, l x ≤ u x) {a b : A} (hc : c a ≤ c b) :
    ∃ f, Rising c f ∧ Between l u f ∧ f b - f a = max 0 (l b - u a) := by
  have hn : 0 ≤ c b - c a := by grind
  have hu1 := hu a b
  have hu2 := hu b a
  rw [dirBackward c a b hc, Rat.add_zero] at hu1
  rw [dirForward c b a hc] at hu2
  have ha := hlu a
  have hb := hlu b
  let z := max 0 (l b - u a)
  have hz0 : 0 ≤ z := rmaxLeft _ _
  have hz1 : z ≤ c b - c a := (rmaxLe _ _ _).mpr ⟨hn,by grind⟩
  have hz2 : z ≤ u b - u a := (rmaxLe _ _ _).mpr ⟨by grind,by grind⟩
  have hz3 : l b - u a ≤ z := rmaxRight _ _
  obtain ⟨f,hf,hbox,hp,hq⟩ := twoPins hl hu hlu a b (u a) (u a+z)
    ⟨ha,Rat.le_refl⟩ ⟨by grind,by grind⟩
    (by rw [dirBackward c a b hc]; grind)
    (by rw [dirForward c b a hc]; grind)
  exact ⟨f,hf,hbox,by change f b - f a = z; grind⟩

/-- Finite obstacle compatibility: on an enumerated domain, every ordered
    obstacle pair fits precisely when a capped increasing interpolant exists. -/
theorem finiteFeasible {c l u : A → Rat} (xs : List A) (hx : ∀ x, x ∈ xs)
    (hu : ∀ x, 0 ≤ u x) :
    (∃ f, Rising c f ∧ Between l u f) ↔
      ∀ x y, l x ≤ u y + dir c x y := by
  constructor
  · rintro ⟨f,hf,hbox⟩ x y
    have hix := (hbox x).1
    have hiy := (hbox y).2
    have hxy := hf x y
    grind
  · intro h
    let ps := xs.map (fun x => (x,l x))
    have hz : Rising c (fun _ => 0) := by
      intro a b
      simpa [Rat.zero_add] using dirNonneg c a b
    refine ⟨rise c (fun _ => 0) ps, riseRising hz ps, ?_⟩
    intro x
    have hx' : (x,l x) ∈ ps :=
      List.mem_map.mpr ⟨x,hx x,rfl⟩
    refine ⟨risePin c _ ps (x,l x) hx', (riseLe ps x _).mpr ⟨hu x, ?_⟩⟩
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    have hh := h v x
    change l v - dir c v x ≤ u x
    grind

def low (c l : A → Rat) (xs : List A) : A → Rat :=
  rise c (fun _ => 0) (xs.map (fun x => (x, l x)))

def high (c u : A → Rat) (xs : List A) (x : A) : Rat :=
  1 - low (fun y => -c y) (fun y => 1-u y) xs x

theorem loSpec {c l u : A → Rat} (xs : List A) (hx : ∀ x, x ∈ xs)
    (hl : ∀ x, 0 ≤ l x) (hu : ∀ x, 0 ≤ u x)
    (hp : ∀ x y, l x ≤ u y + dir c x y) :
    Rising c (low c l xs) ∧ Between l u (low c l xs) ∧
      ∀ f, Rising c f → Between l u f → ∀ x, low c l xs x ≤ f x := by
  have hz : Rising c (fun _ => 0) := by
    intro a b
    simpa [Rat.zero_add] using dirNonneg c a b
  refine ⟨riseRising hz _, ?_, ?_⟩
  · intro x
    have hm : (x,l x) ∈ xs.map (fun x => (x,l x)) :=
      List.mem_map.mpr ⟨x,hx x,rfl⟩
    refine ⟨risePin c _ _ (x,l x) hm, (riseLe _ x _).mpr ⟨hu x,?_⟩⟩
    intro p hp'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp'
    have h := hp v x
    change l v - dir c v x ≤ u x
    grind
  · intro f hf hb x
    apply (riseLe _ x _).mpr
    refine ⟨Rat.le_trans (hl x) (hb x).1, ?_⟩
    intro p hp'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp'
    have h := hf v x
    have hlv := (hb v).1
    change l v - dir c v x ≤ f x
    grind

theorem dirFlip (c : A → Rat) (x y : A) :
    dir (fun t => -c t) x y = dir c y x := by
  unfold dir
  have h : -c x - -c y = c y - c x := by grind
  rw [h]

theorem hiSpec {c l u : A → Rat} (xs : List A) (hx : ∀ x, x ∈ xs)
    (hl : ∀ x, l x ≤ 1) (hu : ∀ x, u x ≤ 1)
    (hp : ∀ x y, l x ≤ u y + dir c x y) :
    Rising c (high c u xs) ∧ Between l u (high c u xs) ∧
      ∀ f, Rising c f → Between l u f → ∀ x, f x ≤ high c u xs x := by
  let c' : A → Rat := fun x => -c x
  let l' : A → Rat := fun x => 1-u x
  let u' : A → Rat := fun x => 1-l x
  have hl' : ∀ x, 0 ≤ l' x := by intro x; have h := hu x; dsimp [l']; grind
  have hu' : ∀ x, 0 ≤ u' x := by intro x; have h := hl x; dsimp [u']; grind
  have hp' : ∀ x y, l' x ≤ u' y + dir c' x y := by
    intro x y
    change 1-u x ≤ 1-l y + dir (fun t => -c t) x y
    rw [dirFlip]
    have h := hp y x
    grind
  obtain ⟨hr,hbox,hm⟩ := loSpec xs hx hl' hu' hp'
  refine ⟨?_,?_,?_⟩
  · intro x y
    have h := hr y x
    change low c' l' xs y ≤ low c' l' xs x + dir (fun t => -c t) y x at h
    rw [dirFlip] at h
    change 1 - low c' l' xs x ≤ 1 - low c' l' xs y + dir c x y
    grind
  · intro x
    obtain ⟨h₁,h₂⟩ := hbox x
    change 1-u x ≤ low c' l' xs x at h₁
    change low c' l' xs x ≤ 1-l x at h₂
    change l x ≤ 1-low c' l' xs x ∧ 1-low c' l' xs x ≤ u x
    constructor <;> grind
  · intro f hf hb x
    have hf' : Rising c' (fun y => 1-f y) := by
      intro a b
      change 1-f a ≤ 1-f b + dir (fun t => -c t) a b
      rw [dirFlip]
      have h := hf b a
      grind
    have hb' : Between l' u' (fun y => 1-f y) := by
      intro y
      obtain ⟨h₁,h₂⟩ := hb y
      change 1-u y ≤ 1-f y ∧ 1-f y ≤ 1-l y
      constructor <;> grind
    have h := hm (fun y => 1-f y) hf' hb' x
    change f x ≤ 1-low c' l' xs x
    grind

/-- Exact rational finite-grid analogue of the smallest and largest interval
    probabilities, with no raw-obstacle consistency beyond pair feasibility. -/
theorem finiteWindow {c l u : A → Rat} (xs : List A) (hx : ∀ x, x ∈ xs)
    (hl : ∀ x, 0 ≤ l x) (hu : ∀ x, u x ≤ 1)
    (hp : ∀ x y, l x ≤ u y + dir c x y) {a b : A} (hc : c a ≤ c b) :
    (∀ f, Rising c f → Between l u f →
      max 0 (low c l xs b - high c u xs a) ≤ f b - f a ∧
        f b - f a ≤ min (c b - c a) (high c u xs b - low c l xs a)) ∧
    (∃ f, Rising c f ∧ Between l u f ∧
      f b - f a = max 0 (low c l xs b - high c u xs a)) ∧
    (∃ f, Rising c f ∧ Between l u f ∧
      f b - f a = min (c b - c a) (high c u xs b - low c l xs a)) := by
  have hdiag (x : A) : l x ≤ u x := by
    have h := hp x x
    simpa [dirSelf, Rat.add_zero] using h
  have hl1 x := Rat.le_trans (hdiag x) (hu x)
  have hu0 x := Rat.le_trans (hl x) (hdiag x)
  obtain ⟨hlr,hlb,hlm⟩ := loSpec xs hx hl hu0 hp
  obtain ⟨hur,hub,hum⟩ := hiSpec xs hx hl1 hu hp
  have hh x := hlm _ hur hub x
  have transport (f : A → Rat) (h : Between (low c l xs) (high c u xs) f) :
      Between l u f :=
    fun x => ⟨Rat.le_trans (hlb x).1 (h x).1, Rat.le_trans (h x).2 (hub x).2⟩
  refine ⟨fun f hf hb => windowBounds hc hf (fun x => ⟨hlm f hf hb x,hum f hf hb x⟩), ?_, ?_⟩
  · obtain ⟨f,hf,hb,hv⟩ := windowMin hlr hur hh hc
    exact ⟨f,hf,transport f hb,hv⟩
  · obtain ⟨f,hf,hb,hv⟩ := windowMax hlr hur hh hc
    exact ⟨f,hf,transport f hb,hv⟩

/-- Affine interpolation of points in a multiplicative wedge. -/
theorem wedgeSegment (β x₀ x₁ y₀ y₁ t : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : x₀ ≤ y₀) (h₀' : y₀ ≤ β*x₀)
    (h₁ : x₁ ≤ y₁) (h₁' : y₁ ≤ β*x₁) :
    (1-t)*x₀+t*x₁ ≤ (1-t)*y₀+t*y₁ ∧
    (1-t)*y₀+t*y₁ ≤ β*((1-t)*x₀+t*x₁) := by
  have hs : 0 ≤ 1-t := by grind
  have ha := Rat.mul_le_mul_of_nonneg_left h₀ hs
  have hb := Rat.mul_le_mul_of_nonneg_left h₁ ht
  have hc := Rat.mul_le_mul_of_nonneg_left h₀' hs
  have hd := Rat.mul_le_mul_of_nonneg_left h₁' ht
  have he : (1-t)*(β*x₀)+t*(β*x₁) = β*((1-t)*x₀+t*x₁) := by grind
  constructor <;> grind

end CappedCDF
