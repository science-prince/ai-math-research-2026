import Init

namespace A033188SingleSurvivor

def ray (q₁ q₂ s₁ s₂ r₁ r₂ : Int) :=
    s₂*r₁*q₂-s₁*r₂*q₁

def speed (q₁ q₂ s₁ s₂ : Int) :=
    s₁*s₂*(q₂-q₁)

theorem difference (q₁ q₂ s₁ s₂ r₁ r₂ j : Int) :
    ray q₁ q₂ s₁ s₂ r₁ r₂ - speed q₁ q₂ s₁ s₂*j =
      (s₁*q₁)*(s₂*j-r₂) - (s₂*q₂)*(s₁*j-r₁) := by
  simp only [ray,speed,Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
  omega

theorem joint_modular_ray {q₁ q₂ s₁ s₂ r₁ r₂ j : Int}
    (h₁ : q₁ ∣ s₁*j-r₁) (h₂ : q₂ ∣ s₂*j-r₂) :
    (q₁*q₂) ∣ ray q₁ q₂ s₁ s₂ r₁ r₂ - speed q₁ q₂ s₁ s₂*j := by
  obtain ⟨c₁,h₁⟩ := h₁
  obtain ⟨c₂,h₂⟩ := h₂
  refine ⟨s₁*c₂-s₂*c₁,?_⟩
  rw [difference,h₁,h₂]
  simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]

theorem ray_modular_joint {q₁ q₂ s₁ s₂ r₁ r₂ j : Int}
    (Q₁ : ∀ u v, q₁ ∣ u*v → q₁ ∣ u ∨ q₁ ∣ v)
    (Q₂ : ∀ u v, q₂ ∣ u*v → q₂ ∣ u ∨ q₂ ∣ v)
    (U₁ : ¬q₁ ∣ s₂*q₂) (U₂ : ¬q₂ ∣ s₁*q₁)
    (m : (q₁*q₂) ∣ ray q₁ q₂ s₁ s₂ r₁ r₂ - speed q₁ q₂ s₁ s₂*j) :
    q₁ ∣ s₁*j-r₁ ∧ q₂ ∣ s₂*j-r₂ := by
  let A := (s₁*q₁)*(s₂*j-r₂)
  let B := (s₂*q₂)*(s₁*j-r₁)
  have dab : (q₁*q₂) ∣ A-B := by rwa [difference] at m
  have ab1 := Int.dvd_trans (Int.dvd_mul_right q₁ q₂) dab
  have ab2 := Int.dvd_trans (Int.dvd_mul_left q₁ q₂) dab
  have ha : q₁ ∣ A := Int.dvd_trans (Int.dvd_mul_left s₁ q₁) (Int.dvd_mul_right _ _)
  have hb : q₂ ∣ B := Int.dvd_trans (Int.dvd_mul_left s₂ q₂) (Int.dvd_mul_right _ _)
  have b1 : q₁ ∣ B := by simpa only [Int.sub_sub_self] using (Int.dvd_sub ha ab1)
  have a2 : q₂ ∣ A := by simpa only [Int.sub_add_cancel] using (Int.dvd_add ab2 hb)
  exact ⟨(Q₁ _ _ b1).resolve_left U₁,(Q₂ _ _ a2).resolve_left U₂⟩

/-- An exact single-multiplier CRT ray, conditional only on the computed speed times j
    lying below q₁q₂. Unlike the transverse-pair criterion this needs only one j. -/
theorem joint_fail_iff_short_ray {q₁ q₂ s₁ s₂ r₁ r₂ p j : Int}
    (Q₁ : ∀ u v, q₁ ∣ u*v → q₁ ∣ u ∨ q₁ ∣ v)
    (Q₂ : ∀ u v, q₂ ∣ u*v → q₂ ∣ u ∨ q₂ ∣ v)
    (U₁ : ¬q₁ ∣ s₂*q₂) (U₂ : ¬q₂ ∣ s₁*q₁)
    (sp : 0<speed q₁ q₂ s₁ s₂) (jl : 0<j) (jlt : j<p)
    (short : speed q₁ q₂ s₁ s₂*(p-1)<q₁*q₂) :
    (q₁ ∣ s₁*j-r₁ ∧ q₂ ∣ s₂*j-r₂) ↔
      ray q₁ q₂ s₁ s₂ r₁ r₂ % (q₁*q₂) = speed q₁ q₂ s₁ s₂*j := by
  have lo := Int.mul_nonneg (Int.le_of_lt sp) (Int.le_of_lt jl)
  have u := Int.mul_le_mul_of_nonneg_left (show j≤p-1 by omega) (Int.le_of_lt sp)
  have hi := Int.lt_of_le_of_lt u short
  have mod_eq := Int.emod_eq_of_lt lo hi
  constructor
  · rintro ⟨h₁,h₂⟩
    have z := Int.dvd_iff_emod_eq_zero.mp (joint_modular_ray h₁ h₂)
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr z).trans mod_eq
  · intro eq
    have z := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (eq.trans mod_eq.symm)
    exact ray_modular_joint Q₁ Q₂ U₁ U₂ (Int.dvd_iff_emod_eq_zero.mpr z)

theorem ray_value_is_unique {C R j₁ j₂ : Int} (pos : 0<C)
    (h₁ : C*j₁=R) (h₂ : C*j₂=R) : j₁=j₂ := by
  by_cases lt : j₁<j₂
  · have h := Int.mul_lt_mul_of_pos_left lt pos
    omega
  · by_cases gt : j₂<j₁
    · have h := Int.mul_lt_mul_of_pos_left gt pos
      omega
    · omega

theorem no_wrap_from_gap_cube {p q₁ q₂ s₁ s₂ H : Int}
    (pPos : 0<p) (a₁ : p<q₁) (a₂ : q₁<q₂)
    (d : q₂-q₁≤H) (p₂ : 0<s₂)
    (s₁H : s₁≤H) (s₂H : s₂≤H) (big : H*H*H<p) :
    speed q₁ q₂ s₁ s₂*(p-1)<q₁*q₂ := by
  have ds : 0≤q₂-q₁ := by omega
  have cap : s₁*s₂≤H*H := Int.mul_le_mul s₁H s₂H (Int.le_of_lt p₂) (by omega)
  have cap' : (s₁*s₂)*(q₂-q₁)≤(H*H)*H := Int.mul_le_mul cap d ds
    (Int.mul_nonneg (by omega) (by omega))
  have p2 : (H*H*H)*p<p*p := Int.mul_lt_mul_of_pos_right big pPos
  have pl : p*p<q₁*q₂ := by
    have h₁ := Int.mul_lt_mul_of_pos_left (show p<q₂ by omega) pPos
    have h₂ := Int.mul_lt_mul_of_pos_right a₁ (show 0<q₂ by omega)
    exact Int.lt_trans h₁ h₂
  have x : speed q₁ q₂ s₁ s₂*(p-1) ≤ (H*H*H)*p := by
    have z := Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤H) (by omega : 0≤H)) (by omega : 0≤H)
    exact Int.mul_le_mul cap' (by omega) (by omega) z
  exact Int.lt_of_le_of_lt x (Int.lt_trans p2 pl)

end A033188SingleSurvivor
#print axioms A033188SingleSurvivor.difference
#print axioms A033188SingleSurvivor.joint_modular_ray
#print axioms A033188SingleSurvivor.ray_modular_joint
#print axioms A033188SingleSurvivor.joint_fail_iff_short_ray
#print axioms A033188SingleSurvivor.ray_value_is_unique
#print axioms A033188SingleSurvivor.no_wrap_from_gap_cube
