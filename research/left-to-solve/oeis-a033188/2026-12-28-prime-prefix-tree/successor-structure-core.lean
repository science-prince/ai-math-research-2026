import Init
namespace A033188SuccessorStructure

/-- Two short-hit multipliers. Each exact divided row has s*j-t*k=(p+a)*c. -/
theorem cramer {s₁ t₁ s₂ t₂ j k p a₁ a₂ c₁ c₂ : Int}
    (h₁ : s₁*j-t₁*k=(p+a₁)*c₁) (h₂ : s₂*j-t₂*k=(p+a₂)*c₂) :
    (s₂*t₁-s₁*t₂)*j = (t₁*c₂-t₂*c₁)*p + (t₁*a₂*c₂-t₂*a₁*c₁) := by
  calc
    _ = t₁*(s₂*j-t₂*k)-t₂*(s₁*j-t₁*k) := by
      simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
      omega
    _ = _ := by
      rw [h₁,h₂]
      simp only [Int.mul_sub,Int.mul_add,Int.mul_comm,Int.mul_left_comm]
      omega

/-- For any additional prime position, expose the exact small fraction congruence.
    The hit hypothesis is the registered congruence after p is replaced by -a. -/
theorem rational_congruence {p a q D j s w K K₀ : Int}
    (q0 : q=p+a) (aff : w*j=K*p+K₀) (hit : q ∣ s*D*j+a) :
    q ∣ (s*(K₀-a*K))*D+a*w := by
  obtain ⟨z,hz⟩ := hit
  have hh : (s*(K₀-a*K))*D+a*w = q*(w*z-s*D*K) := by
    have h1 : w*(s*D*j+a) = w*(q*z) := congrArg (w*·) hz
    have h2 : s*D*(w*j)=s*D*(K*p+K₀) := congrArg (s*D*·) aff
    rw [q0] at h1 ⊢
    simp only [Int.mul_add,Int.mul_sub,Int.mul_comm,Int.mul_left_comm] at h1 h2 ⊢
    omega
  exact ⟨_,hh⟩

/-- If two complement vectors are parallel, their original cross-product
    congruences can both be reduced to one small integer. -/
theorem proportional_second {s₁ t₁ s₂ t₂ j k q : Int}
    (h : s₂*t₁=s₁*t₂) (h₂ : q ∣ s₂*j-t₂*k) :
    q ∣ s₂*(s₁*j-t₁*k) := by
  have hh : s₂*(s₁*j-t₁*k)=s₁*(s₂*j-t₂*k) := by
    calc
      _ = (s₁*s₂)*j-(s₂*t₁)*k := by
        simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
      _ = _ := by
        rw [h]
        simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
  rw [hh]
  exact Int.dvd_trans h₂ (Int.dvd_mul_left _ _)

/-- A basic bound on the Cramer numerator. -/
theorem K_bounds {t₁ t₂ a₁ a₂ c₁ c₂ : Int} {H : Nat}
    (ht₁ : t₁.natAbs≤H) (ht₂ : t₂.natAbs≤H)
    (ha₁ : a₁.natAbs≤H) (ha₂ : a₂.natAbs≤H)
    (hc₁ : c₁.natAbs≤H) (hc₂ : c₂.natAbs≤H) :
    (t₁*c₂-t₂*c₁).natAbs≤2*(H*H) ∧
    (t₁*a₂*c₂-t₂*a₁*c₁).natAbs≤2*(H*H*H) := by
  constructor
  · have h₁ := Nat.mul_le_mul ht₁ hc₂
    have h₂ := Nat.mul_le_mul ht₂ hc₁
    have h := Int.natAbs_sub_le (t₁*c₂) (t₂*c₁)
    simp only [Int.natAbs_mul] at h
    omega
  · have h₁ := Nat.mul_le_mul (Nat.mul_le_mul ht₁ ha₂) hc₂
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul ht₂ ha₁) hc₁
    have h := Int.natAbs_sub_le (t₁*a₂*c₂) (t₂*a₁*c₁)
    simp only [Int.natAbs_mul] at h
    omega

theorem det_bound {s₁ t₁ s₂ t₂ : Int} {H : Nat}
    (hs₁ : s₁.natAbs≤H) (hs₂ : s₂.natAbs≤H)
    (ht₁ : t₁.natAbs≤H) (ht₂ : t₂.natAbs≤H)
    (h₁ : 0≤s₁*t₂) (h₂ : 0≤s₂*t₁) :
    (s₂*t₁-s₁*t₂).natAbs≤H*H := by
  have L := Nat.mul_le_mul hs₂ ht₁
  have R := Nat.mul_le_mul hs₁ ht₂
  rw [←Int.natAbs_mul] at L R
  omega

theorem quotient_height {s a w K K₀ : Int} {H : Nat}
    (hs : s.natAbs≤H) (ha : a.natAbs≤H) (hw : w.natAbs≤H*H)
    (hk : K.natAbs≤2*(H*H)) (hk0 : K₀.natAbs≤2*(H*H*H)) :
    (a*w).natAbs≤H*(H*H) ∧ (s*(K₀-a*K)).natAbs≤H*(4*(H*H*H)) := by
  refine ⟨?_,?_⟩
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul ha hw
  · rw [Int.natAbs_mul]
    apply Nat.mul_le_mul hs
    have m := Nat.mul_le_mul ha hk
    have q := Int.natAbs_sub_le K₀ (a*K)
    simp only [Int.natAbs_mul] at q
    rw [show H*(2*(H*H))=2*(H*H*H) by ac_rfl] at m
    omega

end A033188SuccessorStructure
#print axioms A033188SuccessorStructure.cramer
#print axioms A033188SuccessorStructure.rational_congruence
#print axioms A033188SuccessorStructure.proportional_second
#print axioms A033188SuccessorStructure.K_bounds
#print axioms A033188SuccessorStructure.det_bound
#print axioms A033188SuccessorStructure.quotient_height

namespace A033188SuccessorStructure

theorem transverse_small_fraction {p a q D j k s a₁ a₂ s₁ t₁ s₂ t₂ c₁ c₂ : Int}
    {H : Nat} (h₁ : s₁*j-t₁*k=(p+a₁)*c₁) (h₂ : s₂*j-t₂*k=(p+a₂)*c₂)
    (q0 : q=p+a) (hit : q ∣ s*D*j+a)
    (hs₁ : s₁.natAbs≤H) (hs₂ : s₂.natAbs≤H)
    (ht₁ : t₁.natAbs≤H) (ht₂ : t₂.natAbs≤H)
    (ha₁ : a₁.natAbs≤H) (ha₂ : a₂.natAbs≤H)
    (hc₁ : c₁.natAbs≤H) (hc₂ : c₂.natAbs≤H)
    (hp₁ : 0≤s₁*t₂) (hp₂ : 0≤s₂*t₁) (hs : s.natAbs≤H) (ha : a.natAbs≤H)
    (primeLaw : ∀ x y : Int, q ∣ x*y → q ∣ x ∨ q ∣ y)
    (ano : ¬q ∣ a) (wno : ¬q ∣ (s₂*t₁-s₁*t₂)) :
    ∃ U V : Int, U.natAbs≤H*(H*H) ∧ V.natAbs≤H*(4*(H*H*H)) ∧
      (¬q ∣ U) ∧ (¬q ∣ V) ∧ q ∣ V*D+U := by
  let w := s₂*t₁-s₁*t₂
  let K := t₁*c₂-t₂*c₁
  let K₀ := t₁*a₂*c₂-t₂*a₁*c₁
  let U := a*w
  let V := s*(K₀-a*K)
  have aff : w*j=K*p+K₀ := cramer h₁ h₂
  have div : q ∣ V*D+U := rational_congruence q0 aff hit
  have wk := det_bound hs₁ hs₂ ht₁ ht₂ hp₁ hp₂
  have ⟨hi,hi'⟩ := K_bounds ht₁ ht₂ ha₁ ha₂ hc₁ hc₂
  have ⟨Ubd,Vbd⟩ : U.natAbs≤H*(H*H) ∧ V.natAbs≤H*(4*(H*H*H)) :=
    quotient_height hs ha wk hi hi'
  have nu : ¬q ∣ U := fun d => (primeLaw a w d).elim ano wno
  have nv : ¬q ∣ V := by
    intro hd
    have hv : q ∣ V*D := Int.dvd_trans hd (Int.dvd_mul_right _ _)
    obtain ⟨x,hx⟩ := Int.dvd_sub div hv
    exact nu ⟨x,by omega⟩
  exact ⟨U,V,Ubd,Vbd,nu,nv,div⟩

end A033188SuccessorStructure
#print axioms A033188SuccessorStructure.transverse_small_fraction

namespace A033188SuccessorStructure

theorem cramer_other {s₁ t₁ s₂ t₂ j k p a₁ a₂ c₁ c₂ : Int}
    (h₁ : s₁*j-t₁*k=(p+a₁)*c₁) (h₂ : s₂*j-t₂*k=(p+a₂)*c₂) :
    (s₂*t₁-s₁*t₂)*k = (s₁*c₂-s₂*c₁)*p + (s₁*a₂*c₂-s₂*a₁*c₁) := by
  calc
    _ = s₁*(s₂*j-t₂*k)-s₂*(s₁*j-t₁*k) := by
      simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
      omega
    _ = _ := by
      rw [h₁,h₂]
      simp only [Int.mul_sub,Int.mul_add,Int.mul_comm,Int.mul_left_comm]
      omega

theorem small_remainder {x p y : Int} (hp : 0<p) (h : x*p+y=0)
    (lo : -p<y) (hi : y<p) : x=0 ∧ y=0 := by
  have x0 : x=0 := by
    by_cases negx : x<0
    · have e := Int.mul_le_mul_of_nonneg_right (show x≤-1 by omega) (show 0≤p by omega)
      rw [Int.neg_mul,Int.one_mul] at e
      omega
    · by_cases posx : 0<x
      · have e := Int.mul_le_mul_of_nonneg_right (show 1≤x by omega) (show 0≤p by omega)
        rw [Int.one_mul] at e
        omega
      · omega
  rw [x0,Int.zero_mul,Int.zero_add] at h
  exact ⟨x0,h⟩

theorem nonwrap_prediction {p a j k s t c w K K₀ L L₀ : Int}
    (H : Nat) (big : ((5*(H*H*H*H) : Nat) : Int)<p)
    (hJ : w*j=K*p+K₀) (hK : w*k=L*p+L₀) (row : s*j-t*k=(p+a)*c)
    (hs : s.natAbs≤H) (ht : t.natAbs≤H) (ha : a.natAbs≤H) (hc : c.natAbs≤H)
    (hw : w.natAbs≤H*H) (hk0 : K₀.natAbs≤2*(H*H*H))
    (hl0 : L₀.natAbs≤2*(H*H*H)) :
    s*(K₀-a*K)=t*(L₀-a*L) := by
  let X := s*K-t*L-w*c
  let Y := s*K₀-t*L₀-a*w*c
  have Hrow : X*p+Y=0 := by
    have h1 := congrArg (s*·) hJ
    have h2 := congrArg (t*·) hK
    have h3 := congrArg (w*·) row
    dsimp only [X,Y]
    simp only [Int.mul_sub,Int.mul_add,Int.mul_comm,Int.mul_left_comm] at h1 h2 h3 ⊢
    omega
  have Ybound : Y.natAbs ≤ 5*(H*H*H*H) := by
    have v₁ := Nat.mul_le_mul hs hk0
    have v₂ := Nat.mul_le_mul ht hl0
    have v₃ := Nat.mul_le_mul (Nat.mul_le_mul ha hw) hc
    have b₁ := Int.natAbs_sub_le (s*K₀-t*L₀) (a*w*c)
    have b₂ := Int.natAbs_sub_le (s*K₀) (t*L₀)
    change Y.natAbs ≤ (s*K₀-t*L₀).natAbs+(a*w*c).natAbs at b₁
    simp only [Int.natAbs_mul] at b₁ b₂
    rw [show H*(2*(H*H*H)) = 2*(H*H*H*H) by ac_rfl] at v₁ v₂
    rw [show H*(H*H)*H = H*H*H*H by ac_rfl] at v₃
    omega
  have yn : Y ≤ (Y.natAbs : Int) := Int.le_natAbs
  have ny : -Y ≤ (Y.natAbs : Int) := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -Y))
  have lim := Int.ofNat_le.mpr Ybound
  have up : Y<p := Int.lt_of_le_of_lt (Int.le_trans yn lim) big
  have low : -Y<p := Int.lt_of_le_of_lt (Int.le_trans ny lim) big
  have pos : 0<p := Int.lt_of_le_of_lt (Int.natCast_nonneg _) big
  have ⟨x0,y0⟩ := small_remainder pos Hrow (by omega) up
  have x0' := congrArg (a*·) x0
  dsimp only [X,Y] at x0' y0
  simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_zero] at x0' ⊢
  simp only [Int.mul_comm,Int.mul_left_comm] at y0
  omega

theorem resultant (s₁ t₁ s₂ t₂ a₁ a₂ c₁ c₂ : Int) :
   (t₁*c₂-t₂*c₁)*(s₁*a₂*c₂-s₂*a₁*c₁)
     -(s₁*c₂-s₂*c₁)*(t₁*a₂*c₂-t₂*a₁*c₁) =
     (s₂*t₁-s₁*t₂)*(a₂-a₁)*c₁*c₂ := by
  simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
  omega

end A033188SuccessorStructure
#print axioms A033188SuccessorStructure.cramer_other
#print axioms A033188SuccessorStructure.nonwrap_prediction
#print axioms A033188SuccessorStructure.resultant
