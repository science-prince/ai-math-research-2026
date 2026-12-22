import Lean

namespace PilotAR

def den (p u : Rat) : Rat := 1 + u * p

def step (a b u p : Rat) : Rat := b + a * (p / den p u)

def lip (a b u : Rat) : Rat := a / (den b u * den b u)

theorem den_ge_one {p u : Rat} (hp : 0 ≤ p) (hu : 0 ≤ u) : 1 ≤ den p u := by
  unfold den
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (a := 0) (c := 1)).2 (Rat.mul_nonneg hu hp)

theorem den_pos {p u : Rat} (hp : 0 ≤ p) (hu : 0 ≤ u) : 0 < den p u := by
  have h := den_ge_one hp hu
  grind

theorem den_mono {p q u : Rat} (hpq : p ≤ q) (hu : 0 ≤ u) : den p u ≤ den q u := by
  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left hpq hu)

theorem div_nonnegative {x y : Rat} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hy))

theorem le_div_iff_pos {x y z : Rat} (hz : 0 < z) : x ≤ y / z ↔ x*z ≤ y := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hz]

theorem div_le_iff_pos {x y z : Rat} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y*z := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff hz]

theorem quot_diff {p q u : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    p / den p u - q / den q u = (p - q) / (den p u * den q u) := by
  have hpd : den p u ≠ 0 := Rat.ne_of_gt (den_pos hp hu)
  have hqd : den q u ≠ 0 := Rat.ne_of_gt (den_pos hq hu)
  have hpos : 0 < den p u * den q u := Rat.mul_pos (den_pos hp hu) (den_pos hq hu)
  have h := calc
    (p / den p u - q / den q u) * (den p u * den q u)
      = (p / den p u * den p u) * den q u - (q / den q u * den q u) * den p u := by grind
    _ = p * den q u - q * den p u := by rw [Rat.div_mul_cancel hpd, Rat.div_mul_cancel hqd]
    _ = p-q := by unfold den; grind
  apply Rat.le_antisymm
  · exact (le_div_iff_pos hpos).mpr (h ▸ Rat.le_refl)
  · exact (div_le_iff_pos hpos).mpr (h ▸ Rat.le_refl)

theorem step_diff {a b p q u : Rat} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    step a b u p - step a b u q = a * ((p - q) / (den p u * den q u)) := by
  unfold step
  rw [← quot_diff hp hq hu]
  grind

theorem step_mono {a b p q u : Rat} (ha : 0 ≤ a) (hq : 0 ≤ q) (hqp : q ≤ p) (hu : 0 ≤ u) :
    step a b u q ≤ step a b u p := by
  rw [Rat.le_iff_sub_nonneg]
  rw [step_diff (Rat.le_trans hq hqp) hq hu]
  exact Rat.mul_nonneg ha (div_nonnegative ((Rat.le_iff_sub_nonneg q p).mp hqp)
    (Rat.mul_pos (den_pos (Rat.le_trans hq hqp) hu) (den_pos hq hu)))

theorem lip_nonneg {a b u : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    0 ≤ lip a b u := div_nonnegative ha (Rat.mul_pos (den_pos hb hu) (den_pos hb hu))

theorem step_lower {a b p u : Rat} (ha : 0 ≤ a) (hp : 0 ≤ p) (hu : 0 ≤ u) :
    b ≤ step a b u p := by
  have h := Rat.mul_nonneg ha (div_nonnegative hp (den_pos hp hu))
  unfold step
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (a := 0) (c := b)).2 h

theorem step_upper {a b p u : Rat} (ha : 0 ≤ a) (hp : 0 ≤ p) (hu : 0 ≤ u) :
    step a b u p ≤ b + a * p := by
  apply Rat.add_le_add_left.mpr
  apply Rat.mul_le_mul_of_nonneg_left _ ha
  apply (div_le_iff_pos (den_pos hp hu)).mpr
  have h := Rat.mul_le_mul_of_nonneg_left (den_ge_one hp hu) hp
  simpa using h

theorem step_unit {a b p u : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : b ≤ p)
    (h1 : p ≤ 1) (hu : 0 ≤ u) (hab : b + a = 1) :
    b ≤ step a b u p ∧ step a b u p ≤ 1 := by
  have hpn := Rat.le_trans hb hp
  refine ⟨step_lower ha hpn hu, Rat.le_trans (step_upper ha hpn hu) ?_⟩
  have h := Rat.mul_le_mul_of_nonneg_left h1 ha
  have h' := (Rat.add_le_add_left (c := b)).mpr h
  simpa only [Rat.mul_one, hab] using h'

theorem mul_div_reassoc {x y z : Rat} : x * (y / z) = (x*y)/z := by
  simp only [Rat.div_def, Rat.mul_assoc]

theorem div_le_same_num {x c d : Rat} (hx : 0 ≤ x) (hc : 0 < c) (hcd : c ≤ d) :
    x / d ≤ x / c := by
  have hd : 0 < d := by grind
  apply (div_le_iff_pos hd).mpr
  calc
    x = (x/c)*c := (Rat.div_mul_cancel (Rat.ne_of_gt hc)).symm
    _ ≤ (x/c)*d := Rat.mul_le_mul_of_nonneg_left hcd (div_nonnegative hx hc)

theorem step_lip {a b p q u : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbq : b ≤ q)
    (hqp : q ≤ p) (hu : 0 ≤ u) :
    step a b u p - step a b u q ≤ lip a b u * (p - q) := by
  have hq := Rat.le_trans hb hbq
  have hp := Rat.le_trans hq hqp
  have hbp := Rat.le_trans hbq hqp
  have hden := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (den_mono hbp hu) (Rat.le_of_lt (den_pos hb hu)))
    (Rat.mul_le_mul_of_nonneg_left (den_mono hbq hu) (Rat.le_of_lt (den_pos hp hu)))
  have hpos := Rat.mul_pos (den_pos hb hu) (den_pos hb hu)
  have hn := (Rat.le_iff_sub_nonneg q p).mp hqp
  rw [step_diff hp hq hu, mul_div_reassoc]
  calc
    (a * (p-q)) / (den p u * den q u) ≤ (a * (p-q)) / (den b u * den b u) :=
      div_le_same_num (Rat.mul_nonneg ha hn) hpos hden
    _ = lip a b u * (p-q) := by unfold lip; simp only [Rat.div_def]; grind

theorem lip_le {a b u : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    lip a b u ≤ a := by
  have h := den_ge_one hb hu
  have h' := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right h (by decide : (0 : Rat) ≤ 1))
    (Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (den_pos hb hu)))
  have h1 : (1 : Rat) ≤ den b u * den b u := by simpa using h'
  have ht := Rat.mul_le_mul_of_nonneg_left h1 ha
  exact (div_le_iff_pos (Rat.mul_pos (den_pos hb hu) (den_pos hb hu))).mpr (by simpa using ht)

def orbit (a b : Rat) (us : List Rat) (p : Rat) : Rat :=
  us.foldr (step a b) p

def envelope (a b : Rat) : List Rat → Rat
  | [] => 1
  | u :: us => lip a b u * envelope a b us

theorem orbit_bounds {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b+a=1)
    (us : List Rat) (hu : ∀ u ∈ us, 0 ≤ u) {p q : Rat}
    (hbq : b ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    b ≤ orbit a b us q ∧ orbit a b us q ≤ orbit a b us p ∧ orbit a b us p ≤ 1 ∧
    orbit a b us p - orbit a b us q ≤ envelope a b us * (p-q) := by
  induction us with
  | nil =>
      simp only [orbit, List.foldr_nil, envelope, Rat.one_mul]
      exact ⟨hbq, hqp, hp, Rat.le_refl⟩
  | cons u us ih =>
      have huu : 0 ≤ u := hu u (List.mem_cons_self ..)
      have htail := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      obtain ⟨hq0, hbre, hp1, hg⟩ := htail
      change b ≤ step a b u (orbit a b us q) ∧
        step a b u (orbit a b us q) ≤ step a b u (orbit a b us p) ∧
        step a b u (orbit a b us p) ≤ 1 ∧
        step a b u (orbit a b us p) - step a b u (orbit a b us q) ≤
          (lip a b u * envelope a b us) * (p-q)
      refine ⟨step_lower ha (Rat.le_trans hb hq0) huu,
        step_mono ha (Rat.le_trans hb hq0) hbre huu,
        (step_unit ha hb (Rat.le_trans hq0 hbre) hp1 huu hab).2, ?_⟩
      rw [Rat.mul_assoc]
      exact Rat.le_trans (step_lip ha hb hq0 hbre huu)
        (Rat.mul_le_mul_of_nonneg_left hg (lip_nonneg ha hb huu))

theorem envelope_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ us : List Rat, (∀ u ∈ us, 0 ≤ u) → 0 ≤ envelope a b us := by
  intro us
  induction us with
  | nil => intro _; change (0 : Rat) ≤ 1; decide
  | cons u us ih =>
      intro hu
      exact Rat.mul_nonneg (lip_nonneg ha hb (hu u (List.mem_cons_self ..)))
        (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)))

-- The switch from nonnegative state enclosure to over-exposure ≤ 1 is exact.
theorem scaled_event {p u z : Rat} (hp : 0 < p) (hu : 0 ≤ u) (hz : 0 < z) :
    p / den p u ≤ z ↔ 1/z - 1/p ≤ u := by
  have hnz : z ≠ 0 := Rat.ne_of_gt hz
  have hnp : p ≠ 0 := Rat.ne_of_gt hp
  rw [div_le_iff_pos (den_pos (Rat.le_of_lt hp) hu), Rat.sub_right_le_iff_le_add]
  have hzp := Rat.mul_pos hz hp
  constructor
  · intro h
    apply Rat.le_of_mul_le_mul_right (c := z*p) _ hzp
    calc
      (1/z)*(z*p) = (1/z*z)*p := by grind
      _ = p := by rw [Rat.div_mul_cancel hnz, Rat.one_mul]
      _ ≤ z * den p u := h
      _ = (u+1/p)*(z*p) := by
        have he : 1/p*p = 1 := Rat.div_mul_cancel hnp
        unfold den
        grind
  · intro h
    have h' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hzp)
    calc
      p = (1/z)*(z*p) := by have he : 1/z*z = 1 := Rat.div_mul_cancel hnz; grind
      _ ≤ (u+1/p)*(z*p) := h'
      _ = z*den p u := by have he : 1/p*p = 1 := Rat.div_mul_cancel hnp; unfold den; grind

theorem step_anti_pilot {a b p u v : Rat} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    step a b v p ≤ step a b u p := by
  apply Rat.add_le_add_left.mpr
  apply Rat.mul_le_mul_of_nonneg_left _ ha
  apply div_le_same_num hp (den_pos hp hu)
  apply Rat.add_le_add_left.mpr
  exact Rat.mul_le_mul_of_nonneg_right huv hp

theorem one_step_strict {a b p q u : Rat} (ha : 0 < a) (hq : 0 ≤ q)
    (hqp : q < p) (hu : 0 ≤ u) : step a b u q < step a b u p := by
  apply (Rat.lt_iff_sub_pos _ _).mpr
  rw [step_diff (Rat.le_trans hq (Rat.le_of_lt hqp)) hq hu, Rat.div_def]
  exact Rat.mul_pos ha (Rat.mul_pos ((Rat.lt_iff_sub_pos q p).mp hqp)
    (Rat.inv_pos.mpr (Rat.mul_pos (den_pos (Rat.le_trans hq (Rat.le_of_lt hqp)) hu) (den_pos hq hu))))

-- Affine algebra when comparing exact and rounded steps.
theorem rounded_bracket {x y z h d e w : Rat} (hz : z - y ≤ h) (hzx : x ≤ z)
    (hd : 0 ≤ d) (hw : w ≤ d * (x-y) + e) :
    w ≤ d*h+e := by
  have hn : x-y ≤ z-y := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hn hz) hd
  exact Rat.le_trans hw ((Rat.add_le_add_right (c := e)).mpr hm)

end PilotAR
