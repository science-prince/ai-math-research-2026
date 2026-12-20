import Std

namespace TransversalAveraging

def pos (r : Rat) : Rat := if 0 ≤ r then r else 0

theorem pos_nonneg (r : Rat) : 0 ≤ pos r := by
  unfold pos
  split <;> grind

theorem le_pos (r : Rat) : r ≤ pos r := by
  unfold pos
  split <;> grind

theorem positive_chord (T ell J : Rat)
    (hT : 1 ≤ T) (hJ : 0 ≤ J) (hcap : J ≤ ell) :
    ell * pos (1-T+J) ≤ pos (1-T+ell) * J := by
  by_cases h : 0 ≤ 1-T+J
  · have h' : 0 ≤ 1-T+ell := by grind
    simp only [pos, if_pos h, if_pos h']
    have H : 0 ≤ (T-1)*(ell-J) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · simp only [pos, if_neg h, Rat.mul_zero]
    exact Rat.mul_nonneg (pos_nonneg _) hJ

theorem pointwise_debit (ell alpha h u : Rat)
    (hell : 1 ≤ ell) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hua : u ≤ alpha) (huh : u ≤ h) :
    ell*(1-alpha)*h - (ell*h-(h-u))*(1-h) ≤ ell*(h-u) := by
  have cap : 0 ≤ ell := by grind
  have a : h*(h-alpha) ≤ h*(h-u) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hh0
  have aa : ell * (h*(h-alpha)) ≤ ell * (h*(h-u)) :=
    Rat.mul_le_mul_of_nonneg_left a cap
  have bb : ell*h+1-h ≤ ell := by
    have C : 0 ≤ (ell-1)*(1-h) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have cc : (ell*h+1-h)*(h-u) ≤ ell*(h-u) :=
    Rat.mul_le_mul_of_nonneg_right bb (by grind)
  grind

theorem scalar_discharge (alpha E delta K : Rat)
    (ha1 : alpha ≤ 1) (hE0 : 0 ≤ E) (hEa : E ≤ alpha)
    (hdel : 0 ≤ delta) (hK : E*(1-alpha)-delta ≤ K) :
    pos (1-(2-alpha)*(1-E)-delta) * (2-E-K) ≤ alpha := by
  let a := 1-(2-alpha)*(1-E)
  let b := 2-E-E*(1-alpha)
  have ha0 : 0 ≤ alpha := by grind
  have hE1 : E ≤ 1 := by grind
  have ha : a ≤ 1 := by
    have H : 0 ≤ (2-alpha)*(1-E) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hb : 1 ≤ b := by
    have H : 0 ≤ (1-E)*(1-alpha) := Rat.mul_nonneg (by grind) (by grind)
    grind
  change pos (a-delta) * (2-E-K) ≤ alpha
  by_cases hd : 0 ≤ a-delta
  · have hdiff : 2-E-K ≤ b+delta := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hdiff hd
    have hprod : (a-delta)*(b+delta) ≤ a*b := by
      have H : 0 ≤ (b-a)*delta := Rat.mul_nonneg (by grind) hdel
      have H' := Rat.mul_nonneg hdel hdel
      grind
    have hab : a*b ≤ alpha := by
      have H : 0 ≤ (1-E)*(2-alpha) :=
        Rat.mul_nonneg (by grind) (by grind)
      have H' : 0 ≤ (1-E)*(2-alpha)*(b-1) := Rat.mul_nonneg H (by grind)
      have eq : alpha-a*b = (1-E)*(2-alpha)*(b-1) := by
        dsimp [a, b]
        grind
      grind
    simp only [pos, if_pos hd]
    exact Rat.le_trans hmul (Rat.le_trans hprod hab)
  · simpa only [pos, if_neg hd, Rat.zero_mul] using ha0

theorem convex_positive_chord_scaled (base slope alpha E : Rat)
    (h0 : 0 ≤ alpha) (h1 : alpha ≤ E) :
    E * pos (base+slope*alpha)
      ≤ (E-alpha)*pos base+alpha*pos (base+slope*E) := by
  by_cases h : 0 ≤ base+slope*alpha
  · rw [show pos (base+slope*alpha) = base+slope*alpha by exact if_pos h]
    have A := Rat.mul_le_mul_of_nonneg_left (le_pos base) (show 0 ≤ E-alpha by grind)
    have B := Rat.mul_le_mul_of_nonneg_left (le_pos (base+slope*E)) h0
    calc
      _ = (E-alpha)*base + alpha*(base+slope*E) := by grind
      _ ≤ _ := by grind
  · rw [show pos (base+slope*alpha) = 0 by exact if_neg h, Rat.mul_zero]
    exact Rat.add_nonneg
      (Rat.mul_nonneg (by grind) (pos_nonneg _))
      (Rat.mul_nonneg h0 (pos_nonneg _))


variable {U V : Type}

def avg (space : List U) (mass : U → Rat) (f : U → Rat) : Rat :=
  (space.map fun x => mass x * f x).sum

theorem avg_congr (space : List U) (mass f g : U → Rat)
    (H : ∀ x, f x = g x) : avg space mass f = avg space mass g := by
  simp only [avg, H]

theorem avg_mono (space : List U) (mass f g : U → Rat)
    (hp : ∀ x, 0 ≤ mass x) (hfg : ∀ x, f x ≤ g x) :
    avg space mass f ≤ avg space mass g := by
  induction space with
  | nil => simp [avg]
  | cons x xs ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    have H := Rat.mul_le_mul_of_nonneg_left (hfg x) (hp x)
    grind

theorem avg_add (space : List U) (mass f g : U → Rat) :
    avg space mass (fun x => f x + g x) = avg space mass f + avg space mass g := by
  induction space with
  | nil => simp [avg, Rat.zero_add]
  | cons x xs ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem avg_sub (space : List U) (mass f g : U → Rat) :
    avg space mass (fun x => f x - g x) = avg space mass f - avg space mass g := by
  induction space with
  | nil => simp [avg, Rat.sub_self]
  | cons x xs ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem avg_scale (space : List U) (mass f : U → Rat) (c : Rat) :
    avg space mass (fun x => c * f x) = c * avg space mass f := by
  induction space with
  | nil => simp [avg, Rat.mul_zero]
  | cons x xs ih =>
    simp only [avg, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem avg_const (space : List U) (mass : U → Rat) (c : Rat) :
    avg space mass (fun _ => c) = c * avg space mass (fun _ => 1) := by
  rw [← avg_scale]
  exact avg_congr space mass _ _ (fun _ => by simp only [Rat.mul_one])

theorem avg_swap (xs : List U) (ys : List V) (p : U → Rat) (q : V → Rat) (f : U → V → Rat) :
    avg xs p (fun x => avg ys q (f x))
      = avg ys q (fun y => avg xs p (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [avg, List.map_nil, List.sum_nil, Rat.mul_zero]
    induction ys with
    | nil => simp
    | cons y ys ih => simpa only [List.map_cons, List.sum_cons, Rat.zero_add] using ih
  | cons x xs ih =>
    have recX : ∀ y, avg (x::xs) p (fun z => f z y) =
        p x * f x y + avg xs p (fun z => f z y) := by
      intro y
      rfl
    calc
      _ = p x * avg ys q (f x) + avg xs p (fun z => avg ys q (f z)) := rfl
      _ = avg ys q (fun y => p x * f x y) + avg ys q (fun y => avg xs p (fun z => f z y)) := by
        rw [ih, avg_scale]
      _ = avg ys q (fun y => p x * f x y + avg xs p (fun z => f z y)) := by
        rw [avg_add]
      _ = _ := avg_congr ys q _ _ (fun y => (recX y).symm)

/--
The high-input-degree branch of the light-arm averaging lemma, with a reduced
message on W already supplied. The branch hypotheses are precisely those
verified by clipping/interpolation and the weighted degree caps in the paper.
All weights, masses, and counts here are rational, and all integrations are
finite weighted sums.
-/
theorem light_high_averaged
    (W : List U) (Y : List V) (μ : U → Rat) (ν : V → Rat)
    (h u : U → Rat) (c : U → V → Rat) (alpha : Rat)
    (pW : ∀ z, 0 ≤ μ z) (pY : ∀ y, 0 ≤ ν y)
    (massW : avg W μ (fun _ => 1) = 2)
    (hh0 : ∀ z, 0 ≤ h z) (hh1 : ∀ z, h z ≤ 1)
    (hu0 : ∀ z, 0 ≤ u z) (huh : ∀ z, u z ≤ h z) (hua : ∀ z, u z ≤ alpha)
    (hc0 : ∀ z y, 0 ≤ c z y)
    (hcW : ∀ z, avg Y ν (c z) ≤ 1-h z)
    (hcY : ∀ y, avg W μ (fun z => c z y) ≤ 1)
    (ha1 : alpha ≤ 1) (hea : avg W μ h ≤ alpha) :
    avg Y ν (fun y => pos (1-avg W μ (fun z =>
      ((2-alpha)-((1-alpha)*h z+u z)) * (1-c z y)))) ≤ alpha := by
  let ell := 2-alpha
  let f := fun z => (1-alpha)*h z+u z
  let E := avg W μ h
  let delta := avg W μ (fun z => h z-u z)
  let K := avg W μ (fun z => f z*(1-h z))
  let T := avg W μ (fun z => ell-f z)
  let J := fun y => avg W μ (fun z => (ell-f z)*c z y)
  have W0 : avg W μ (fun _ => 0) = 0 := by
    rw [avg_const, Rat.zero_mul]
  have he0 : 0 ≤ E := by
    rw [← W0]
    exact avg_mono W μ _ _ pW hh0
  have hd0 : 0 ≤ delta := by
    rw [← W0]
    exact avg_mono W μ _ _ pW (fun z => by have H := huh z; grind)
  have he1 : E ≤ 1 := by grind
  have hl : 1 ≤ ell := by grind
  have hl0 : 0 ≤ ell := by grind
  have hlp : 0 < ell := by grind
  have fidentity : ∀ z, f z = ell*h z-(h z-u z) := by intro z; dsimp [f, ell]; grind
  have f0 (z) : 0 ≤ f z := Rat.add_nonneg (Rat.mul_nonneg (by grind) (hh0 z)) (hu0 z)
  have fle (z) : f z ≤ ell := by
    have M := Rat.mul_le_mul_of_nonneg_left (hh1 z) hl0
    have H := fidentity z
    have Z := huh z
    grind
  have avgf : avg W μ f = ell*E-delta := by
    rw [show avg W μ f = avg W μ (fun z => ell*h z-(h z-u z)) by exact avg_congr W μ _ _ fidentity]
    rw [avg_sub, avg_scale]
  have hT : T = ell*(2-E)+delta := by
    dsimp [T]
    rw [avg_sub, avg_const, massW, avgf]
    grind
  have hT1 : 1 ≤ T := by
    have M := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 2-E by grind) hl0
    grind
  have hJ0 (y) : 0 ≤ J y := by
    rw [← W0]
    exact avg_mono W μ _ _ pW (fun z => Rat.mul_nonneg (by have H := fle z; grind) (hc0 z y))
  have hJcap (y) : J y ≤ ell := by
    have M := avg_mono W μ (fun z => (ell-f z)*c z y)
      (fun z => ell*c z y) pW
      (fun z => Rat.mul_le_mul_of_nonneg_right (by have H := f0 z; grind) (hc0 z y))
    rw [avg_scale] at M
    exact Rat.le_trans M (by simpa only [Rat.mul_one] using
      Rat.mul_le_mul_of_nonneg_left (hcY y) hl0)
  have hDeb : ell*(E*(1-alpha)-delta) ≤ K := by
    have H := avg_mono W μ
      (fun z => ell*(1-alpha)*h z - f z*(1-h z))
      (fun z => ell*(h z-u z)) pW
      (fun z => by
        rw [fidentity]
        exact pointwise_debit ell alpha (h z) (u z) hl (hh0 z) (hh1 z) (hua z) (huh z))
    rw [avg_sub, avg_scale, avg_scale] at H
    change ell*(1-alpha)*E - K ≤ ell*delta at H
    grind
  have hJsum : avg Y ν J ≤ ell*(2-E)-K := by
    dsimp only [J]
    rw [avg_swap Y W]
    have sw : ∀ z, avg Y ν (fun y => (ell-f z)*c z y) =
        (ell-f z)*avg Y ν (c z) := by intro z; rw [avg_scale]
    rw [avg_congr W μ _ _ sw]
    have M := avg_mono W μ
      (fun z => (ell-f z)*avg Y ν (c z)) (fun z => (ell-f z)*(1-h z)) pW
      (fun z => Rat.mul_le_mul_of_nonneg_left (hcW z) (by have H := fle z; grind))
    have expand : ∀ z, (ell-f z)*(1-h z) = ell*(1-h z)-f z*(1-h z) := by
      intro z; grind
    rw [avg_congr W μ _ _ expand, avg_sub, avg_scale, avg_sub, massW] at M
    exact M
  have hTc : ∀ y, avg W μ (fun z => (ell-f z)*(1-c z y)) = T-J y := by
    intro y
    have H : ∀ z, (ell-f z)*(1-c z y) = (ell-f z)-(ell-f z)*c z y := by intro z; grind
    rw [avg_congr W μ _ _ H, avg_sub]
  let a := 1-ell*(1-E)-delta
  have ha : 1-T+ell = a := by grind
  have row :
      ell*avg Y ν (fun y => pos (1-avg W μ (fun z => (ell-f z)*(1-c z y))))
        ≤ pos a * avg Y ν J := by
    have I := avg_mono Y ν
      (fun y => ell*pos (1-avg W μ (fun z => (ell-f z)*(1-c z y))))
      (fun y => pos a*J y) pY (fun y => by
        rw [hTc, show 1-(T-J y) = 1-T+J y by grind, ← ha]
        exact positive_chord T ell (J y) hT1 (hJ0 y) (hJcap y))
    rwa [avg_scale, avg_scale] at I
  have row' := Rat.le_trans row (Rat.mul_le_mul_of_nonneg_left hJsum (pos_nonneg a))
  let k := K/ell
  have hk : k*ell = K := Rat.div_mul_cancel (show ell ≠ 0 by grind)
  have hK' : E*(1-alpha)-delta ≤ k := by
    apply Rat.le_of_mul_le_mul_left _ hlp
    have H : ell*k = K := by grind
    rwa [H]
  have H := scalar_discharge alpha E delta k ha1 he0 hea hd0 hK'
  have HH := Rat.mul_le_mul_of_nonneg_left H hl0
  have dist : ell * (pos a * (2-E-k)) = pos a * (ell*(2-E)-K) := by grind
  change ell*(pos a*(2-E-k)) ≤ ell*alpha at HH
  rw [dist] at HH
  exact Rat.le_of_mul_le_mul_left (Rat.le_trans row' HH) hlp


/-- Weighted interpolation within a pointwise lower and upper envelope. -/
theorem interpolate_message (space : List U) (mass lo hi : U → Rat) (target : Rat)
    (order : ∀ z, lo z ≤ hi z)
    (low : avg space mass lo ≤ target) (high : target ≤ avg space mass hi) :
    ∃ q : U → Rat, (∀ z, lo z ≤ q z ∧ q z ≤ hi z) ∧ avg space mass q = target := by
  let L := avg space mass lo
  let H := avg space mass hi
  by_cases heq : target = L
  · exact ⟨lo, fun z => ⟨by grind, order z⟩, heq.symm⟩
  · have hd : 0 < H-L := by grind
    let theta := (target-L)/(H-L)
    have mul : theta*(H-L) = target-L := Rat.div_mul_cancel (show H-L ≠ 0 by grind)
    have zeroTheta : 0 ≤ theta := by
      apply Rat.le_of_mul_le_mul_right _ hd
      grind
    have oneTheta : theta ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ hd
      grind
    refine ⟨fun z => lo z+theta*(hi z-lo z), ?_, ?_⟩
    · intro z
      have A : 0 ≤ hi z-lo z := by have O := order z; grind
      have B := Rat.mul_nonneg zeroTheta A
      have C := Rat.mul_le_mul_of_nonneg_right oneTheta A
      grind
    · rw [avg_add, avg_scale, avg_sub]
      change L + theta*(H-L) = target
      grind

/-- Integrate the convex low-input-degree envelope on a finite space. -/
theorem light_low_averaged_chord (space : List U) (mass base slope : U → Rat)
    (alpha E : Rat) (hp : ∀ y, 0 ≤ mass y)
    (ha0 : 0 ≤ alpha) (haE : alpha ≤ E) (hEp : 0 < E)
    (at0 : avg space mass (fun y => pos (base y)) = 0)
    (atE : avg space mass (fun y => pos (base y+slope y*E)) ≤ E) :
    avg space mass (fun y => pos (base y+slope y*alpha)) ≤ alpha := by
  have M := avg_mono space mass
    (fun y => E*pos (base y+slope y*alpha))
    (fun y => (E-alpha)*pos (base y)+alpha*pos (base y+slope y*E)) hp
    (fun y => convex_positive_chord_scaled (base y) (slope y) alpha E ha0 haE)
  rw [avg_scale, avg_add, avg_scale, avg_scale, at0, Rat.mul_zero, Rat.zero_add] at M
  have H := Rat.mul_le_mul_of_nonneg_left atE ha0
  have H' : alpha*avg space mass (fun y => pos (base y+slope y*E)) ≤ E*alpha := by
    exact Rat.le_trans H (by grind)
  exact Rat.le_of_mul_le_mul_left (Rat.le_trans M H') hEp


variable {W : Type}

theorem pos_mono {r t : Rat} (h : r ≤ t) : pos r ≤ pos t := by
  by_cases h' : 0 ≤ r
  · rw [show pos r = r by exact if_pos h']
    exact Rat.le_trans h (le_pos t)
  · rw [show pos r = 0 by exact if_neg h']
    exact pos_nonneg t

def propagate (xs : List U) (μ t : U → Rat) (w : U → V → Rat) : V → Rat :=
  fun y => avg xs μ (fun x => t x*(1-w x y))

theorem propagate_mono (xs : List U) (μ t t' : U → Rat) (w : U → V → Rat)
    (p : ∀ x, 0 ≤ μ x) (wt : ∀ x y, w x y ≤ 1) (ht : ∀ x, t x ≤ t' x) :
    ∀ y, propagate xs μ t w y ≤ propagate xs μ t' w y := by
  intro y
  exact avg_mono xs μ _ _ p (fun x =>
    Rat.mul_le_mul_of_nonneg_right (ht x) (by have H := wt x y; grind))

theorem propagate_sub_scale (xs : List U) (μ t t' : U → Rat) (w : U → V → Rat)
    (a : Rat) (y : V) :
    propagate xs μ (fun x => t x-a*t' x) w y =
      propagate xs μ t w y - a*propagate xs μ t' w y := by
  dsimp [propagate]
  have exp : ∀ x, (t x-a*t' x)*(1-w x y) =
      t x*(1-w x y)-a*(t' x*(1-w x y)) := by intro x; grind
  rw [avg_congr xs μ _ _ exp, avg_sub, avg_scale]

theorem propagate_ge_one (xs : List U) (μ t : U → Rat) (w : U → V → Rat)
    (p : ∀ x, 0 ≤ μ x) (mass : avg xs μ (fun _ => 1) = 2)
    (wt : ∀ x y, w x y ≤ 1) (hcol : ∀ y, avg xs μ (fun x => w x y) ≤ 1)
    (ht : ∀ x, 1 ≤ t x) :
    ∀ y, 1 ≤ propagate xs μ t w y := by
  intro y
  have H := propagate_mono xs μ (fun _ => 1) t w p wt ht y
  have low : 1 ≤ propagate xs μ (fun _ => 1) w y := by
    dsimp [propagate]
    have exp : ∀ x, (1:Rat)*(1-w x y) = 1-w x y := fun x => Rat.one_mul _
    rw [avg_congr xs μ _ _ exp, avg_sub, mass]
    have h := hcol y
    grind
  exact Rat.le_trans low H

/--
Light stage on actual rational kernels, starting from a message t satisfying
the preceding arm's one pointwise and one total lower bounds. The graph bridge
that gets these inequalities from the first two arms is not a hypothesis
about the omitted fixed transversal.
-/
theorem light_message_transfer
    (vs : List U) (ws : List V) (ys : List W)
    (μ : U → Rat) (ν : V → Rat) (ρ : W → Rat)
    (m : U → V → Rat) (b : V → W → Rat) (t : U → Rat) (alpha : Rat)
    (pV : ∀ v, 0 ≤ μ v) (pW : ∀ z, 0 ≤ ν z) (pY : ∀ y, 0 ≤ ρ y)
    (mv : avg vs μ (fun _ => 1) = 2) (mw : avg ws ν (fun _ => 1) = 2)
    (m0 : ∀ v z, 0 ≤ m v z) (m1 : ∀ v z, m v z ≤ 1)
    (b0 : ∀ z y, 0 ≤ b z y) (b1 : ∀ z y, b z y ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (rowm : ∀ v, avg ws ν (m v) ≤ 1)
    (caps : ∀ z, avg vs μ (fun v => m v z)+avg ys ρ (b z) ≤ 1)
    (colb : ∀ y, avg ws ν (fun z => b z y) ≤ 1)
    (light : avg vs μ (fun v => avg ws ν (m v)) ≤ 1)
    (tl : ∀ v, 1-alpha+avg ws ν (m v) ≤ t v)
    (tu : ∀ v, t v ≤ 2-alpha)
    (tm : 2-alpha ≤ avg vs μ t) :
    avg ys ρ (fun y => pos (1-propagate ws ν (propagate vs μ t m) b y)) ≤ alpha := by
  let k := fun v => avg ws ν (m v)
  let h := fun z => avg vs μ (fun v => m v z)
  let E := avg vs μ k
  let D := fun (t' : U → Rat) =>
    avg ys ρ (fun y => pos (1-propagate ws ν (propagate vs μ t' m) b y))
  have k0 (v) : 0 ≤ k v := by
    rw [← show avg ws ν (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
    exact avg_mono ws ν _ _ pW (m0 v)
  have h0 (z) : 0 ≤ h z := by
    rw [← show avg vs μ (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
    exact avg_mono vs μ _ _ pV (fun v => m0 v z)
  have hcap z : h z ≤ 1 := by
    have bb0 : 0 ≤ avg ys ρ (b z) := by
      rw [← show avg ys ρ (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
      exact avg_mono ys ρ _ _ pY (b0 z)
    have H := caps z
    change h z + avg ys ρ (b z) ≤ 1 at H
    grind
  have he0 : 0 ≤ E := by
    rw [← show avg vs μ (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
    exact avg_mono vs μ _ _ pV k0
  have eSwap : avg ws ν h = E := (avg_swap vs ws μ ν m).symm
  have anti {a a' : U → Rat} (ho : ∀ v, a v ≤ a' v) : D a' ≤ D a := by
    exact avg_mono ys ρ _ _ pY (fun y =>
      pos_mono (by
        have I := propagate_mono ws ν _ _ b pW b1 (propagate_mono vs μ a a' m pV m1 ho) y
        grind))
  have highCore (a : Rat) (q : U → Rat) (ha : a ≤ 1) (he : E ≤ a)
      (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (hqMass : avg vs μ q = a) :
      D (fun v => 1-a+q v) ≤ a := by
    let u := fun z => avg vs μ (fun v => q v*m v z)
    have hu0 (z) : 0 ≤ u z := by
      rw [← show avg vs μ (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
      exact avg_mono vs μ _ _ pV (fun v => Rat.mul_nonneg (hq0 v) (m0 v z))
    have huh (z) : u z ≤ h z :=
      avg_mono vs μ _ _ pV (fun v => by
        have H := Rat.mul_le_mul_of_nonneg_right (hq1 v) (m0 v z)
        simpa only [Rat.one_mul] using H)
    have hua (z) : u z ≤ a := by
      rw [← hqMass]
      exact avg_mono vs μ _ _ pV (fun v => by
        have H := Rat.mul_le_mul_of_nonneg_left (m1 v z) (hq0 v)
        simpa only [Rat.mul_one] using H)
    have msg (z) : propagate vs μ (fun v => 1-a+q v) m z =
        (2-a)-((1-a)*h z+u z) := by
      have exp : ∀ v, (1-a+q v)*(1-m v z) =
          (1-a+q v)-((1-a)*m v z+q v*m v z) := by intro v; grind
      dsimp only [propagate]
      rw [avg_congr vs μ _ _ exp, avg_sub, avg_add vs μ (fun _ => 1-a) q,
        avg_const, mv, hqMass, avg_add, avg_scale]
      change (1-a)*2+a-((1-a)*h z+u z) = _
      grind
    have M := light_high_averaged ws ys ν ρ h u b a pW pY mw h0 hcap hu0 huh hua b0
      (fun z => by
        have H := caps z
        change h z + avg ys ρ (b z) ≤ 1 at H
        grind) colb ha (by rwa [eSwap])
    dsimp only [D, propagate]
    dsimp only [propagate] at msg
    simpa only [msg] using M
  change D t ≤ alpha
  by_cases hE : E ≤ alpha
  · have T0 : avg vs μ (fun v => t v-(1-alpha)) ≥ alpha := by
      rw [avg_sub, avg_const, mv]
      grind
    obtain ⟨q, hq, hqM⟩ := interpolate_message vs μ k (fun v => t v-(1-alpha)) alpha
      (fun v => by have H := tl v; change 1-alpha+k v ≤ t v at H; grind) hE T0
    have Q0 (v) : 0 ≤ q v := Rat.le_trans (k0 v) (hq v).1
    have Q1 (v) : q v ≤ 1 := by have H := (hq v).2; have J := tu v; grind
    have H := highCore alpha q ha1 hE Q0 Q1 hqM
    exact Rat.le_trans (anti (fun v => by have H := (hq v).2; grind)) H
  · have hePos : 0 < E := by grind
    have he1 : E ≤ 1 := light
    let baseline := fun v => 1+k v
    let slope := fun y => propagate ws ν (propagate vs μ (fun _ => 1) m) b y
    let base := fun y => 1-propagate ws ν (propagate vs μ baseline m) b y
    have affine (a : Rat) (y : W) :
        1-propagate ws ν (propagate vs μ (fun v => 1-a+k v) m) b y =
        base y+slope y*a := by
      have replace : (fun v => 1-a+k v) = (fun v => baseline v-a*(fun _ : U => (1:Rat)) v) := by
        funext v
        dsimp [baseline]
        grind
      have part1 : propagate vs μ (fun v => baseline v-a*(fun _ : U => (1:Rat)) v) m =
          (fun z => propagate vs μ baseline m z-a*propagate vs μ (fun _ => 1) m z) := by
        funext z
        exact propagate_sub_scale vs μ baseline (fun _ => 1) m a z
      have part2 := propagate_sub_scale ws ν (propagate vs μ baseline m)
        (propagate vs μ (fun _ => 1) m) b a y
      rw [replace, part1, part2]
      dsimp only [base, slope]
      grind
    have hbase (y) : base y ≤ 0 := by
      have I := propagate_ge_one vs μ baseline m pV mv m1 hcap (fun v => by
        have H := k0 v
        dsimp [baseline]; grind)
      have H := propagate_ge_one ws ν (propagate vs μ baseline m) b pW mw b1 colb I y
      dsimp [base]; grind
    have at0 : avg ys ρ (fun y => pos (base y)) = 0 := by
      have hh : ∀ y, pos (base y) = 0 := by
        intro y
        unfold pos
        split <;> have H := hbase y <;> grind
      rw [avg_congr ys ρ _ _ hh, avg_const, Rat.zero_mul]
    have atE : avg ys ρ (fun y => pos (base y+slope y*E)) ≤ E := by
      have M := highCore E k he1 (by grind) k0 rowm (by rfl)
      dsimp only [D] at M
      simpa only [affine] using M
    have last := light_low_averaged_chord ys ρ base slope alpha E pY ha0 (by grind) hePos at0 atE
    have hl : D (fun v => 1-alpha+k v) ≤ alpha := by
      simpa only [D, affine] using last
    exact Rat.le_trans (anti tl) hl


theorem avg_nonneg (xs : List U) (μ f : U → Rat)
    (hp : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg xs μ f := by
  rw [← show avg xs μ (fun _ => 0) = 0 by rw [avg_const, Rat.zero_mul]]
  exact avg_mono xs μ _ _ hp hf

theorem union_lb (xs : List U) (μ p q : U → Rat)
    (hp : ∀ x, 0 ≤ μ x) (mass : avg xs μ (fun _ => 1) = 2)
    (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x) :
    2-avg xs μ p-avg xs μ q ≤ avg xs μ (fun x => (1-p x)*(1-q x)) := by
  have H := avg_mono xs μ (fun x => 1-p x-q x) (fun x => (1-p x)*(1-q x)) hp
    (fun x => by have Z := Rat.mul_nonneg (p0 x) (q0 x); grind)
  rwa [avg_sub, avg_sub, mass] at H

/-- The preceding arm supplies exactly the three bounds needed by light transfer. -/
theorem first_message_bounds (us : List U) (vs : List V)
    (μ : U → Rat) (ν : V → Rat) (p : U → Rat) (w : U → V → Rat)
    (pU : ∀ u, 0 ≤ μ u)
    (mu : avg us μ (fun _ => 1) = 2) (mv : avg vs ν (fun _ => 1) = 2)
    (p0 : ∀ u, 0 ≤ p u) (p1 : ∀ u, p u ≤ 1) (w0 : ∀ u v, 0 ≤ w u v)
    (row : ∀ u, avg vs ν (w u) ≤ 1) :
    let a := avg us μ p
    let t := propagate us μ (fun u => 1-p u) w
    (∀ v, 2-a-avg us μ (fun u => w u v) ≤ t v ∧ t v ≤ 2-a) ∧
      2-a ≤ avg vs ν t := by
  dsimp only
  have base : avg us μ (fun u => 1-p u) = 2-avg us μ p := by
    rw [avg_sub, mu]
  refine ⟨?_, ?_⟩
  · intro v
    refine ⟨union_lb us μ p (fun u => w u v) pU mu p0 (fun u => w0 u v), ?_⟩
    rw [← base]
    exact avg_mono us μ _ _ pU (fun u => by
      have W := w0 u v
      have P := p1 u
      have H := Rat.mul_nonneg (show 0 ≤ 1-p u by grind) W
      grind)
  · change 2-avg us μ p ≤ avg vs ν (fun v => avg us μ (fun u => (1-p u)*(1-w u v)))
    rw [avg_swap vs us, ← base]
    apply avg_mono us μ _ _ pU
    intro u
    rw [avg_scale, avg_sub, mv]
    have M := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ 2-avg vs ν (w u) by
      have H := row u
      grind) (show 0 ≤ 1-p u by have H := p1 u; grind)
    simpa only [Rat.mul_one] using M

theorem clipped_released_row (a r t : Rat) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 2-a-r ≤ t) :
    pos (1-t) ≤ a*r := by
  by_cases H : 0 ≤ 1-t
  · rw [show pos (1-t) = 1-t by exact if_pos H]
    have M := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 1-r by grind)
    grind
  · rw [show pos (1-t) = 0 by exact if_neg H]
    exact Rat.mul_nonneg ha hr

theorem heavy_pointwise_scaled (A B beta F : Rat)
    (a0 : 0 ≤ A) (a1 : A ≤ 1) (b0 : 0 < B) (b1 : B ≤ 1)
    (y0 : 0 ≤ beta) (y1 : beta ≤ 1)
    (f1 : (1-A)*(2-beta)+B-beta ≤ F)
    (f2 : (1-A)*(2-beta) ≤ F)
    (f3 : (2-A)*(1-beta) ≤ F) :
    B*pos (1-F) ≤ A*beta := by
  by_cases hp : 0 ≤ 1-F
  · rw [show pos (1-F) = 1-F by exact if_pos hp]
    have nB : 0 ≤ B := by grind
    by_cases hy : beta ≤ B
    · let c := if A ≤ B then 2*A-B-1 else A-1
      have l0 : 1-F ≤ c+(2-A)*beta := by
        by_cases h : A ≤ B
        · dsimp [c]
          rw [if_pos h]
          grind
        · dsimp [c]
          rw [if_neg h]
          grind
      have c0 : c ≤ 0 := by
        by_cases h : A ≤ B
        · dsimp [c]
          rw [if_pos h]
          grind
        · dsimp [c]
          rw [if_neg h]
          grind
      have cB : c+(2-A)*B ≤ A := by
        have P := Rat.mul_nonneg (show 0 ≤ 1-A by grind) (show 0 ≤ 1-B by grind)
        have H : (2*A-B-1)+(2-A)*B ≤ A := by grind
        by_cases h : A ≤ B
        · rw [show c = 2*A-B-1 by exact if_pos h]
          exact H
        · have hc : c = A-1 := if_neg h
          rw [hc]
          grind
      have Cs := Rat.mul_le_mul_of_nonneg_left l0 nB
      have P := Rat.mul_nonneg (show 0 ≤ B-beta by grind) (show 0 ≤ -c by grind)
      have S := Rat.mul_le_mul_of_nonneg_left cB y0
      grind
    · have Z := Rat.mul_nonneg (show 0 ≤ 1-A by grind) (show 0 ≤ 1-beta by grind)
      have H : 1-F ≤ A := by grind
      have M := Rat.mul_le_mul_of_nonneg_left H nB
      have N := Rat.mul_le_mul_of_nonneg_right (show B ≤ beta by grind) a0
      grind
  · rw [show pos (1-F) = 0 by exact if_neg hp, Rat.mul_zero]
    exact Rat.mul_nonneg a0 y0


/-- The E > 1 branch of the two-intermediate-part row budget. -/
theorem two_heavy_transfer
    (vs : List U) (ws : List V) (ys : List W)
    (μ : U → Rat) (ν : V → Rat) (ρ : W → Rat)
    (m : U → V → Rat) (b : V → W → Rat) (p : U → Rat)
    (pV : ∀ v, 0 ≤ μ v) (pW : ∀ z, 0 ≤ ν z) (pY : ∀ y, 0 ≤ ρ y)
    (mv : avg vs μ (fun _ => 1) = 2) (mw : avg ws ν (fun _ => 1) = 2)
    (m0 : ∀ v z, 0 ≤ m v z) (b0 : ∀ z y, 0 ≤ b z y) (b1 : ∀ z y, b z y ≤ 1)
    (p0 : ∀ v, 0 ≤ p v) (p1 : ∀ v, p v ≤ 1)
    (pa : avg vs μ p ≤ 1)
    (rowm : ∀ v, avg ws ν (m v) ≤ 1)
    (caps : ∀ z, avg vs μ (fun v => m v z)+avg ys ρ (b z) ≤ 1)
    (colb : ∀ y, avg ws ν (fun z => b z y) ≤ 1)
    (heavy : 1 < avg vs μ (fun v => avg ws ν (m v))) :
    avg ys ρ (fun y => pos (1-propagate ws ν (propagate vs μ (fun v => 1-p v) m) b y))
      ≤ avg vs μ p := by
  let a := avg vs μ p
  let h := fun z => avg vs μ (fun v => m v z)
  let r := fun z => avg ys ρ (b z)
  let beta := fun y => avg ws ν (fun z => b z y)
  let B := avg ws ν r
  let t := propagate vs μ (fun v => 1-p v) m
  let F := propagate ws ν t b
  have ha : 0 ≤ a := avg_nonneg vs μ p pV p0
  have r0 (z) : 0 ≤ r z := avg_nonneg ys ρ (b z) pY (b0 z)
  have r1 (z) : r z ≤ 1 := by
    have h0 : 0 ≤ h z := avg_nonneg vs μ _ pV (fun v => m0 v z)
    have H := caps z
    change h z + r z ≤ 1 at H
    grind
  have bta0 (y) : 0 ≤ beta y := avg_nonneg ws ν _ pW (fun z => b0 z y)
  have betaSum : avg ys ρ beta = B := (avg_swap ws ys ν ρ b).symm
  have B0 : 0 ≤ B := avg_nonneg ws ν r pW r0
  have B1 : B ≤ 1 := by
    have H := avg_mono ws ν (fun z => h z+r z) (fun _ => 1) pW caps
    rw [avg_add, mw, ← avg_swap vs ws μ ν m] at H
    change avg vs μ (fun v => avg ws ν (m v)) + B ≤ 2 at H
    grind
  have tBound (z) : 1-a+r z ≤ t z := by
    have H := union_lb vs μ p (fun v => m v z) pV mv p0 (fun v => m0 v z)
    have I := caps z
    change 2-a-h z ≤ t z at H
    change h z + r z ≤ 1 at I
    grind
  have rightBound (y) :
      (1-a)*(2-beta y)+B-avg ws ν (fun z => r z*b z y) ≤ F y := by
    have H := avg_mono ws ν (fun z => (1-a+r z)*(1-b z y))
      (fun z => t z*(1-b z y)) pW (fun z =>
        Rat.mul_le_mul_of_nonneg_right (tBound z) (by have B' := b1 z y; grind))
    have expand : ∀ z, (1-a+r z)*(1-b z y) =
        (1-a)*(1-b z y)+(r z-r z*b z y) := by intro z; grind
    rw [avg_congr ws ν _ _ expand, avg_add, avg_scale, avg_sub ws ν (fun _ => 1),
      mw, avg_sub] at H
    change (1-a)*(2-beta y)+(B-avg ws ν (fun z => r z*b z y)) ≤ F y at H
    grind
  have f1 (y) : (1-a)*(2-beta y)+B-beta y ≤ F y := by
    have H := rightBound y
    have Z := avg_mono ws ν (fun z => r z*b z y) (fun z => b z y) pW
      (fun z => by
        have H := Rat.mul_le_mul_of_nonneg_right (r1 z) (b0 z y)
        simpa only [Rat.one_mul] using H)
    change avg ws ν (fun z => r z*b z y) ≤ beta y at Z
    grind
  have f2 (y) : (1-a)*(2-beta y) ≤ F y := by
    have H := rightBound y
    have Z := avg_mono ws ν (fun z => r z*b z y) r pW
      (fun z => by
        have H := Rat.mul_le_mul_of_nonneg_left (b1 z y) (r0 z)
        simpa only [Rat.mul_one] using H)
    change avg ws ν (fun z => r z*b z y) ≤ B at Z
    grind
  have fa : avg vs μ (fun v => 1-p v) = 2-a := by rw [avg_sub, mv]
  have f3 (y) : (2-a)*(1-beta y) ≤ F y := by
    have expand (z : V) : t z*(1-b z y) =
        avg vs μ (fun v => (1-p v)*((1-m v z)*(1-b z y))) := by
      dsimp [t, propagate]
      have R := avg_scale vs μ (fun v => (1-p v)*(1-m v z)) (1-b z y)
      rw [show (avg vs μ fun v => (1-p v)*(1-m v z))*(1-b z y) =
        (1-b z y)*(avg vs μ fun v => (1-p v)*(1-m v z)) by grind, ← R]
      exact avg_congr vs μ _ _ (fun v => by grind)
    have expandedF : F y = avg vs μ (fun v =>
        avg ws ν (fun z => (1-p v)*((1-m v z)*(1-b z y)))) := by
      dsimp [F, propagate]
      rw [avg_congr ws ν _ _ expand, avg_swap ws vs]
    rw [expandedF]
    have M := avg_mono vs μ (fun v => (1-p v)*(1-beta y))
      (fun v => avg ws ν (fun z => (1-p v)*((1-m v z)*(1-b z y)))) pV
      (fun v => by
        rw [avg_scale]
        have H := union_lb ws ν (m v) (fun z => b z y) pW mw (m0 v) (fun z => b0 z y)
        have I := rowm v
        have J : 1-beta y ≤ avg ws ν (fun z => (1-m v z)*(1-b z y)) := by
          change 2-avg ws ν (m v)-beta y ≤ _ at H
          grind
        exact Rat.mul_le_mul_of_nonneg_left J (by have K := p1 v; grind))
    have HH : avg vs μ (fun v => (1-p v)*(1-beta y)) = (2-a)*(1-beta y) := by
      rw [avg_congr vs μ _ (fun v => (1-beta y)*(1-p v)) (fun v => by grind), avg_scale, fa]
      grind
    rwa [HH] at M
  change avg ys ρ (fun y => pos (1-F y)) ≤ a
  by_cases hb : B = 0
  · have H := avg_mono ys ρ (fun y => pos (1-F y)) (fun y => (2-a)*beta y) pY
      (fun y => by
        have Z := f3 y
        have V := bta0 y
        have M := Rat.mul_nonneg (show 0 ≤ 2-a by grind) V
        unfold pos
        split <;> grind)
    rw [avg_scale, betaSum, hb, Rat.mul_zero] at H
    exact Rat.le_trans H ha
  · have hp : 0 < B := by grind
    have H := avg_mono ys ρ (fun y => B*pos (1-F y)) (fun y => a*beta y) pY
      (fun y => heavy_pointwise_scaled a B (beta y) (F y) ha pa hp B1 (bta0 y) (colb y)
        (f1 y) (f2 y) (f3 y))
    rw [avg_scale, avg_scale, betaSum, Rat.mul_comm a B] at H
    exact Rat.le_of_mul_le_mul_left H hp


variable {Y : Type}

/--
Full rational three-internal-part row degree budget. The first input p is
the incident kernel row of the fixed external vertex. An identical
application to the reversed path gives the column estimate.
-/
theorem three_internal_row
    (us : List U) (vs : List V) (ws : List W) (ys : List Y)
    (μ : U → Rat) (ν : V → Rat) (ρ : W → Rat) (σ : Y → Rat)
    (p : U → Rat) (w : U → V → Rat) (m : V → W → Rat) (b : W → Y → Rat)
    (pU : ∀ u, 0 ≤ μ u) (pV : ∀ v, 0 ≤ ν v) (pW : ∀ z, 0 ≤ ρ z) (pY : ∀ y, 0 ≤ σ y)
    (mu : avg us μ (fun _ => 1) = 2) (mv : avg vs ν (fun _ => 1) = 2)
    (mw : avg ws ρ (fun _ => 1) = 2)
    (p0 : ∀ u, 0 ≤ p u) (p1 : ∀ u, p u ≤ 1)
    (w0 : ∀ u v, 0 ≤ w u v)
    (m0 : ∀ v z, 0 ≤ m v z) (m1 : ∀ v z, m v z ≤ 1)
    (b0 : ∀ z y, 0 ≤ b z y) (b1 : ∀ z y, b z y ≤ 1)
    (pDeg : avg us μ p ≤ 1)
    (roww : ∀ u, avg vs ν (w u) ≤ 1)
    (capsV : ∀ v, avg us μ (fun u => w u v)+avg ws ρ (m v) ≤ 1)
    (capsW : ∀ z, avg vs ν (fun v => m v z)+avg ys σ (b z) ≤ 1)
    (colb : ∀ y, avg ws ρ (fun z => b z y) ≤ 1) :
    avg ys σ (fun y => pos (1-
      propagate ws ρ
        (propagate vs ν (propagate us μ (fun u => 1-p u) w) m) b y))
      ≤ avg us μ p := by
  let alpha := avg us μ p
  let t := propagate us μ (fun u => 1-p u) w
  let k := fun v => avg ws ρ (m v)
  let r := fun v => avg us μ (fun u => w u v)
  let E := avg vs ν k
  have ha0 : 0 ≤ alpha := avg_nonneg us μ p pU p0
  have k0 (v) : 0 ≤ k v := avg_nonneg ws ρ (m v) pW (m0 v)
  have r0 (v) : 0 ≤ r v := avg_nonneg us μ _ pU (fun u => w0 u v)
  have rowm (v) : k v ≤ 1 := by
    have H := capsV v
    change r v + k v ≤ 1 at H
    have R := r0 v
    grind
  have r1 (v) : r v ≤ 1 := by
    have H := capsV v
    change r v + k v ≤ 1 at H
    have K := k0 v
    grind
  have M := first_message_bounds us vs μ ν p w pU mu mv p0 p1 w0 roww
  change (∀ v, 2-alpha-r v ≤ t v ∧ t v ≤ 2-alpha) ∧ 2-alpha ≤ avg vs ν t at M
  change avg ys σ (fun y => pos (1-propagate ws ρ (propagate vs ν t m) b y)) ≤ alpha
  by_cases lh : E ≤ 1
  · have tl (v) : 1-alpha+k v ≤ t v := by
      have H := (M.1 v).1
      have K := capsV v
      change r v+k v ≤ 1 at K
      grind
    exact light_message_transfer vs ws ys ν ρ σ m b t alpha pV pW pY mv mw
      m0 m1 b0 b1 ha0 pDeg rowm capsW colb lh tl (fun v => (M.1 v).2) M.2
  · have hh : 1 < E := by grind
    let p' := fun v => pos (1-t v)
    have nn (v) : 0 ≤ p' v := pos_nonneg _
    have cp (v) : p' v ≤ alpha*r v :=
      clipped_released_row alpha (r v) (t v) ha0 pDeg (r0 v) (r1 v) (M.1 v).1
    have pp1 (v) : p' v ≤ 1 := by
      have H := cp v
      have L := Rat.mul_le_mul_of_nonneg_right pDeg (r0 v)
      have K := r1 v
      change alpha ≤ 1 at pDeg
      grind
    have sumr : avg vs ν r+E ≤ 2 := by
      have H := avg_mono vs ν (fun v => r v+k v) (fun _ => 1) pV capsV
      rwa [avg_add, mv] at H
    have ap : avg vs ν p' ≤ alpha := by
      have H := avg_mono vs ν p' (fun v => alpha*r v) pV cp
      rw [avg_scale] at H
      have Q := Rat.mul_le_mul_of_nonneg_left (show avg vs ν r ≤ 1 by grind) ha0
      exact Rat.le_trans H (by simpa only [Rat.mul_one] using Q)
    have S := two_heavy_transfer vs ws ys ν ρ σ m b p' pV pW pY mv mw m0 b0 b1 nn pp1
      (Rat.le_trans ap pDeg) rowm capsW colb hh
    have mono : ∀ v, 1-p' v ≤ t v := by intro v; have H := le_pos (1-t v); grind
    have R := avg_mono ys σ
      (fun y => pos (1-propagate ws ρ (propagate vs ν t m) b y))
      (fun y => pos (1-propagate ws ρ (propagate vs ν (fun v => 1-p' v) m) b y)) pY
      (fun y => pos_mono (by
        have H := propagate_mono ws ρ _ _ b pW b1
          (propagate_mono vs ν (fun v => 1-p' v) t m pV m1 mono) y
        grind))
    exact Rat.le_trans R (Rat.le_trans S ap)


/-- Finite Fubini, with the compatibility factor moved to the other side. -/
theorem propagate_adjoint (xs : List U) (ys : List V) (μ p : U → Rat) (ν q : V → Rat)
    (w : U → V → Rat) :
    avg ys ν (fun y => propagate xs μ p w y*q y) =
      avg xs μ (fun x => p x*propagate ys ν q (fun y u => w u y) x) := by
  have l (y) : propagate xs μ p w y*q y =
      avg xs μ (fun x => p x*(q y*(1-w x y))) := by
    dsimp only [propagate]
    rw [show (avg xs μ fun x => p x*(1-w x y))*q y =
      q y*(avg xs μ fun x => p x*(1-w x y)) by grind, ← avg_scale]
    exact avg_congr xs μ _ _ (fun x => by grind)
  have r (x) : avg ys ν (fun y => p x*(q y*(1-w x y))) =
      p x*propagate ys ν q (fun y u => w u y) x := by
    dsimp [propagate]
    rw [avg_scale]
  rw [avg_congr ys ν _ _ l, avg_swap ys xs, avg_congr xs μ _ _ r]

/-- Reverse the four-arm completion in the row theorem. -/
theorem reverse_completion (us : List U) (vs : List V) (ws : List W)
    (μ pa : U → Rat) (ν : V → Rat) (ρ pb : W → Rat)
    (w : U → V → Rat) (m : V → W → Rat) :
    avg ws ρ (fun z => propagate vs ν (propagate us μ pa w) m z*pb z) =
      avg us μ (fun u => propagate vs ν
        (propagate ws ρ pb (fun z v => m v z)) (fun v u => w u v) u*pa u) := by
  rw [propagate_adjoint vs ws ν (propagate us μ pa w) ρ pb m]
  rw [propagate_adjoint us vs μ pa ν (propagate ws ρ pb (fun z v => m v z)) w]
  exact avg_congr us μ _ _ (fun u => by grind)

/-- Pointwise replacement and the exact remaining edge budget debit. -/
theorem replacement_pointwise (w C : Rat)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (c0 : 0 ≤ C) :
    let z := pos (1-C)
    let w' := w+(1-w)*z
    0 ≤ w' ∧ w' ≤ 1 ∧ w'-w ≤ z ∧ 1-w' ≤ (1-w)*C := by
  dsimp only
  let z := pos (1-C)
  have z0 : 0 ≤ z := pos_nonneg _
  have z1 : z ≤ 1 := by
    change pos (1-C) ≤ 1
    unfold pos
    split <;> grind
  have zC : 1-C ≤ z := le_pos _
  have s : 0 ≤ 1-w := by grind
  have P := Rat.mul_nonneg s z0
  have A := Rat.mul_le_mul_of_nonneg_left z1 s
  have B := Rat.mul_le_mul_of_nonneg_right (show 1-w ≤ 1 by grind) z0
  have F := Rat.mul_le_mul_of_nonneg_left (show 1-z ≤ C by grind) s
  grind

end TransversalAveraging

#print axioms TransversalAveraging.positive_chord
#print axioms TransversalAveraging.pointwise_debit
#print axioms TransversalAveraging.scalar_discharge
#print axioms TransversalAveraging.convex_positive_chord_scaled

#print axioms TransversalAveraging.light_high_averaged

#print axioms TransversalAveraging.interpolate_message
#print axioms TransversalAveraging.light_low_averaged_chord

#print axioms TransversalAveraging.light_message_transfer

#print axioms TransversalAveraging.first_message_bounds
#print axioms TransversalAveraging.heavy_pointwise_scaled

#print axioms TransversalAveraging.two_heavy_transfer

#print axioms TransversalAveraging.three_internal_row

#print axioms TransversalAveraging.reverse_completion
#print axioms TransversalAveraging.replacement_pointwise
