import V842BoxFourteen
import V838ClosedLowestProxy

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5
open A023393EarlyTrace

def RegisteredLowestH1 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    r 6 < (3500/1000:ℝ) → False

private theorem second_floor {r θ : Fin 14 → ℝ} (P : Rays r θ) : rad 1414 ≤ r 1 := by
  by_contra! H
  exact two_small_absurd P (by decide : (0:Fin 14) ≠ 1)
    ((P.ru (by decide : (0:Fin 14) ≤ 1)).trans H.le) H.le (by norm_num [rad])

private theorem original_pose_box {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : r 6 < rad 3500)
    (out : ∀ i : Fin 14, 7 ≤ i → r i=rad 5013)
    {a b : Nat} (lower : rad a ≤ r 6) (upper : r 6 ≤ rad b) :
    Within (mkBox [1000,1414,2358,2586,2828,3113,a,5013,5013,5013,5013,5013,5013,5013]
       [2358,2358,b,b,b,b,b,5013,5013,5013,5013,5013,5013,5013]) r := by
  have N := exact_lowest_band_restrictions P H
  have F := V815A023393PriorLowSeven.prefix_lower_normalized P
  intro i
  fin_cases i
  · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (P.unit 0),
      ((P.ru (by decide : (0:Fin 14) ≤ 1)).trans N.2.1.le)⟩
  · exact ⟨second_floor P,N.2.1.le⟩
  · exact ⟨N.2.2,(P.ru (by decide : (2:Fin 14) ≤ 6)).trans upper⟩
  · exact ⟨F.1,(P.ru (by decide : (3:Fin 14) ≤ 6)).trans upper⟩
  · exact ⟨F.2.1,(P.ru (by decide : (4:Fin 14) ≤ 6)).trans upper⟩
  · exact ⟨F.2.2,(P.ru (by decide : (5:Fin 14) ≤ 6)).trans upper⟩
  · exact ⟨lower,upper⟩
  all_goals
    rw [out _ (by decide)]
    exact ⟨le_rfl,le_rfl⟩

def LowestBandClosed (a b : Nat) : Prop :=
  ∀ {r θ : Fin 14 → ℝ}, Rays r θ →
    Within (mkBox [1000,1414,2358,2586,2828,3113,a,5013,5013,5013,5013,5013,5013,5013]
       [2358,2358,b,b,b,b,b,5013,5013,5013,5013,5013,5013,5013]) r → False

theorem exact_registered_lowest_of_five
    (cover_3330 : LowestBandClosed 3330 3360)
    (cover_3360 : LowestBandClosed 3360 3400)
    (cover_3400 : LowestBandClosed 3400 3440)
    (cover_3440 : LowestBandClosed 3440 3470)
    (cover_3470 : LowestBandClosed 3470 3500) : RegisteredLowestH1 := by
  intro r θ hm hu ho ht hd hb
  have P : Rays r θ := ⟨hm,hu,ht,hd⟩
  have H : r 6 < rad 3500 := hb
  have N := exact_lowest_band_restrictions P H
  by_cases h₁ : r 6 ≤ rad 3360
  · exact cover_3330 P (original_pose_box P H ho N.1.le h₁)
  by_cases h₂ : r 6 ≤ rad 3400
  · exact cover_3360 P (original_pose_box P H ho (le_of_lt (lt_of_not_ge h₁)) h₂)
  by_cases h₃ : r 6 ≤ rad 3440
  · exact cover_3400 P (original_pose_box P H ho (le_of_lt (lt_of_not_ge h₂)) h₃)
  by_cases h₄ : r 6 ≤ rad 3470
  · exact cover_3440 P (original_pose_box P H ho (le_of_lt (lt_of_not_ge h₃)) h₄)
  exact cover_3470 P (original_pose_box P H ho (le_of_lt (lt_of_not_ge h₄)) H.le)

end A023393LowCert14
#print axioms A023393LowCert14.exact_registered_lowest_of_five
