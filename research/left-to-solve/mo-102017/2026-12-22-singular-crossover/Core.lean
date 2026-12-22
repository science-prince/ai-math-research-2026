import Lean

namespace KilledCrossover

abbrev Vec (ι : Type) := ι → Rat
def zeroV {ι : Type} : Vec ι := fun _ => 0
def addV {ι : Type} (x y : Vec ι) : Vec ι := fun i => x i + y i
def subV {ι : Type} (x y : Vec ι) : Vec ι := fun i => x i - y i
def scaleV {ι : Type} (r : Rat) (x : Vec ι) : Vec ι := fun i => r * x i

structure Linear (ι κ : Type) where
  f : Vec ι → Vec κ
  add : ∀ x y, f (addV x y) = addV (f x) (f y)
  sub : ∀ x y, f (subV x y) = subV (f x) (f y)
  scale : ∀ r x, f (scaleV r x) = scaleV r (f x)

theorem inv_cancel_scale {ι : Type} (s : Rat) (hs : s ≠ 0) (x : Vec ι) :
    scaleV s⁻¹ (scaleV s x) = x := by
  funext i
  simp only [scaleV, ← Rat.mul_assoc, Rat.inv_mul_cancel s hs, Rat.one_mul]

theorem split_components {ι κ : Type} (E : Linear κ ι) (H : Linear ι κ)
    (hHE : ∀ a, H.f (E.f a) = a) (x : Vec ι) (s : Rat) (hs : s ≠ 0) :
    let u := subV x (E.f (H.f x))
    let a := scaleV s (H.f x)
    H.f u = zeroV ∧ addV u (scaleV s⁻¹ (E.f a)) = x := by
  dsimp
  constructor
  · rw [H.sub, hHE]
    funext i
    simp only [subV, zeroV, Rat.sub_self]
  · rw [E.scale, inv_cancel_scale s hs]
    funext i
    simp only [addV, subV]
    grind

theorem reconstruct_components {ι κ : Type} (E : Linear κ ι) (H : Linear ι κ)
    (hHE : ∀ a, H.f (E.f a) = a) (u : Vec ι) (a : Vec κ)
    (s : Rat) (hs : s ≠ 0) (hu : H.f u = zeroV) :
    scaleV s (H.f (addV u (scaleV s⁻¹ (E.f a)))) = a := by
  rw [H.add, H.scale, hu, hHE]
  funext i
  simp only [scaleV, addV, zeroV, Rat.zero_add, ← Rat.mul_assoc, Rat.mul_inv_cancel s hs, Rat.one_mul]

theorem border_eval {ι κ : Type} (L L₀ : Linear ι ι) (E : Linear κ ι)
    (hLE : ∀ a, L₀.f (E.f a) = zeroV) (s : Rat) (u : Vec ι) (a : Vec κ) :
    L.f (addV u (scaleV s⁻¹ (E.f a))) =
      addV (L.f u) (scaleV s⁻¹ (subV (L.f (E.f a)) (L₀.f (E.f a)))) := by
  rw [L.add, L.scale, hLE]
  funext i
  simp only [addV, scaleV, subV, zeroV]
  grind

theorem output_eval {ι κ : Type} (D D₀ : Linear ι ι) (E : Linear κ ι)
    (hDE : ∀ a, D₀.f (E.f a) = zeroV) (s : Rat) (u : Vec ι) (a : Vec κ) :
    D.f (addV u (scaleV s⁻¹ (E.f a))) =
      addV (D.f u) (scaleV s⁻¹ (subV (D.f (E.f a)) (D₀.f (E.f a)))) := by
  exact border_eval D D₀ E hDE s u a

theorem left_projection {ι κ : Type} (L Z : Linear ι ι) (E : Linear κ ι)
    (H : Linear ι κ) (hHL : ∀ u, H.f (L.f u) = zeroV)
    (u : Vec ι) (a : Vec κ) (x : Vec ι) (hh : addV (L.f u) (Z.f (E.f a)) = x) :
    H.f (Z.f (E.f a)) = H.f x := by
  rw [← hh, H.add, hHL]
  funext i
  simp only [addV, zeroV, Rat.zero_add]

theorem disconnect_mass (x survive kill leftover : Rat)
    (h₁ : x = survive + kill) (h₂ : survive = leftover) :
    kill = x-leftover := by grind

theorem crossover_mass (k g θ a : Rat)
    (h : ((1-θ)+θ*g)*a = k) :
    (θ*g)*a = k - (1-θ)*a := by grind

theorem hazard_rate (w π : Rat) (hw : 0 ≤ w) (hπ : 0 ≤ π) : 0 ≤ w*π :=
  Rat.mul_nonneg hw hπ

theorem hazard_target (w π : Rat) (hπ : π ≠ 0) : (w/π)*π = w :=
  Rat.div_mul_cancel hπ

theorem hazard_compete (g θ : Rat) (hg : 0 < g) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    0 < (1-θ)+θ*g := by
  by_cases hx : θ = 0
  · subst θ
    grind
  · have hp : 0 < θ := Rat.lt_of_le_of_ne hθ₀ (Ne.symm hx)
    have hmg : 0 < θ*g := Rat.mul_pos hp hg
    have hsub : 0 ≤ 1-θ := (Rat.le_iff_sub_nonneg θ 1).1 hθ₁
    grind

theorem different_rates (a b c d : Rat) (h₁ : a+b ≠ 0) (h₂ : c+d ≠ 0)
    (h : a*d ≠ b*c) : a/(a+b) ≠ c/(c+d) := by
  intro he
  have hprod := congrArg (fun x : Rat => x*((a+b)*(c+d))) he
  have hleft : a/(a+b)*((a+b)*(c+d)) = a*(c+d) := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel h₁]
  have hright : c/(c+d)*((a+b)*(c+d)) = c*(a+b) := by
    rw [Rat.mul_comm (a+b) (c+d), ← Rat.mul_assoc, Rat.div_mul_cancel h₂]
  rw [hleft, hright] at hprod
  exact h (by grind)

def denom (q d₁ d₂ : Rat) : Rat := 1-q*q*(1-d₁)*(1-d₂)

theorem denom_expand (q d₁ d₂ : Rat) :
    denom q d₁ d₂ = (1-q*q)+q*q*(d₁+d₂-d₁*d₂) := by unfold denom; grind

theorem denom_singular (q : Rat) : denom q 0 0 = 1-q*q := by unfold denom; grind

theorem normalized_denom (ε δ a b : Rat) :
    denom (1-δ) (ε*a) (ε*b) =
    δ*(2-δ)+(1-δ)*(1-δ)*ε*(a+b-ε*a*b) := by unfold denom; grind

theorem denom_positive {q d₁ d₂ : Rat} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (h₁ : 0 < d₁) (h₁b : d₁ ≤ 1) (h₂ : 0 ≤ d₂) (h₂b : d₂ ≤ 1) :
    0 < denom q d₁ d₂ := by
  have ha : 0 ≤ 1-d₁ := (Rat.le_iff_sub_nonneg d₁ 1).1 h₁b
  have hb : 0 ≤ 1-d₂ := (Rat.le_iff_sub_nonneg d₂ 1).1 h₂b
  have hb1 : 1-d₂ ≤ 1 := by grind
  have ha1 : 1-d₁ < 1 := by grind
  have hq2 : q*q ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hq₁ hq
    simpa using Rat.le_trans h (by simpa using hq₁)
  have hq0 : 0 ≤ q*q := Rat.mul_nonneg hq hq
  have hn := Rat.mul_nonneg hq0 ha
  have hl := Rat.mul_le_mul_of_nonneg_left hb1 hn
  have hl' : q*q*(1-d₁)*(1-d₂) ≤ q*q*(1-d₁) := by simpa using hl
  have hm := Rat.mul_le_mul_of_nonneg_right hq2 ha
  have hm' : q*q*(1-d₁) ≤ 1-d₁ := by simpa using hm
  have hout : q*q*(1-d₁)*(1-d₂) < 1 := by grind
  unfold denom
  grind

def v₁ (q d₂ x₁ x₂ den : Rat) := (x₁+q*(1-d₂)*x₂)/den
def v₂ (q d₁ x₁ x₂ den : Rat) := (q*(1-d₁)*x₁+x₂)/den

theorem cycle_first (q d₁ d₂ x₁ x₂ : Rat) (h : denom q d₁ d₂ ≠ 0) :
    let den := denom q d₁ d₂
    v₁ q d₂ x₁ x₂ den - q*(1-d₂)*v₂ q d₁ x₁ x₂ den = x₁ := by
  dsimp [v₁, v₂]
  let den := denom q d₁ d₂
  change (x₁ + q*(1-d₂)*x₂)/den - q*(1-d₂)*((q*(1-d₁)*x₁+x₂)/den) = x₁
  have he : ((x₁ + q*(1-d₂)*x₂)/den - q*(1-d₂)*((q*(1-d₁)*x₁+x₂)/den))*den=x₁*den := by
    calc
       _ = ((x₁+q*(1-d₂)*x₂)/den)*den - q*(1-d₂)*(((q*(1-d₁)*x₁+x₂)/den)*den) := by grind
       _ = x₁*den := by rw [Rat.div_mul_cancel h, Rat.div_mul_cancel h]; unfold den denom; grind
  have hi : (((x₁+q*(1-d₂)*x₂)/den - q*(1-d₂)*((q*(1-d₁)*x₁+x₂)/den))-x₁)*den = 0 := by grind
  have hout := (Rat.mul_eq_zero.mp hi).resolve_right h
  grind

theorem cycle_second (q d₁ d₂ x₁ x₂ : Rat) (h : denom q d₁ d₂ ≠ 0) :
    let den := denom q d₁ d₂
    v₂ q d₁ x₁ x₂ den - q*(1-d₁)*v₁ q d₂ x₁ x₂ den = x₂ := by
  have hs : denom q d₂ d₁ = denom q d₁ d₂ := by unfold denom; grind
  simpa [hs, v₁, v₂, Rat.add_comm] using cycle_first q d₂ d₁ x₂ x₁ (hs ▸ h)

theorem cycle_mass (q d₁ d₂ x₁ x₂ u v : Rat)
    (h₁ : u-q*(1-d₂)*v=x₁) (h₂ : v-q*(1-d₁)*u=x₂) :
    d₁*u+d₂*v+(1-q)*((1-d₁)*u+(1-d₂)*v)=x₁+x₂ := by grind

theorem cycle_endpoint₁ (q d₁ d₂ : Rat) :
    let y₁ := d₁
    let y₂ := d₂*q*(1-d₁)
    y₁+y₂+(1-q)*((1-d₁)+(1-d₂)*q*(1-d₁)) = denom q d₁ d₂ := by
  unfold denom
  grind

theorem two_class_det (g₁ g₂ a b t : Rat) :
    (g₁+a+t)*(g₂+b+t)-a*b = (g₁+t)*(g₂+t)+(g₁+t)*b+(g₂+t)*a := by grind

theorem two_class_det_pos (g₁ g₂ a b t : Rat)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 < (g₁+a+t)*(g₂+b+t)-a*b := by
  rw [two_class_det]
  have h₁ : 0 < g₁+t := by grind
  have h₂ : 0 < g₂+t := by grind
  have hp := Rat.mul_pos h₁ h₂
  have hq := Rat.mul_nonneg (Rat.le_of_lt h₁) hb
  have hr := Rat.mul_nonneg (Rat.le_of_lt h₂) ha
  grind

theorem rate_monotonic (g t : Rat) (hg : 0 < g) (ht : 0 ≤ t) :
    g/(g+t) ≤ 1 := by
  have hp : 0 < g+t := by grind
  rw [← Rat.not_lt, Rat.lt_div_iff hp]
  grind

theorem strict_attenuation (g t : Rat) (hg : 0 < g) (ht : 0 < t) :
    g/(g+t) < 1 := by
  have hp : 0 < g+t := by grind
  rw [Rat.div_lt_iff hp]
  grind

-- Component coefficient calculation for Rε = R₀ + εV + ε²V₂.
theorem second_coefficients (s θ r v w : Rat) :
    r-(1-s*(1-θ))*(r+(s*θ)*v+(s*θ)*(s*θ)*w)
      = s*((1-θ)*r-θ*v)
        + s*s*(θ*(1-θ)*v-θ*θ*w) + s*s*s*(1-θ)*θ*θ*w := by
  grind

theorem linear_cancel (b c s : Rat) : 2*(b+s/2*c)-(b+s*c)=b := by
  have h : (2 : Rat) ≠ 0 := by decide
  have hp := Rat.div_mul_cancel (a := s) h
  grind

#print axioms inv_cancel_scale
#print axioms split_components
#print axioms reconstruct_components
#print axioms border_eval
#print axioms output_eval
#print axioms left_projection
#print axioms disconnect_mass
#print axioms crossover_mass
#print axioms hazard_rate
#print axioms hazard_target
#print axioms hazard_compete
#print axioms different_rates
#print axioms denom_expand
#print axioms denom_singular
#print axioms normalized_denom
#print axioms denom_positive
#print axioms cycle_first
#print axioms cycle_second
#print axioms cycle_mass
#print axioms cycle_endpoint₁
#print axioms two_class_det
#print axioms two_class_det_pos
#print axioms rate_monotonic
#print axioms strict_attenuation
#print axioms second_coefficients
#print axioms linear_cancel

end KilledCrossover
