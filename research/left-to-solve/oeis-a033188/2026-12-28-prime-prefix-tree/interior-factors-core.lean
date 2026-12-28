import Init

namespace A033188InteriorFactors

def factors (a : Int) (roots : List Int) : Int :=
  (roots.map (fun b => a-b)).prod

theorem evaluation_factor (a b Δ K K₀ : Int) :
    (b-Δ)*(K₀-b*K) = (a-Δ)*(K₀-a*K) +
      (a-b)*((b-Δ)*K-(K₀-a*K)) := by
  simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
  omega

/-- Scalar evaluation of the integral resultant identity. The list need not
    be distinct, and the shifted factors need not be pairwise coprime. -/
theorem product_remainder (a : Int) (F : Int → Int) (roots : List Int)
    (decomp : ∀ b ∈ roots, ∃ c : Int, F b=F a+(a-b)*c) :
    ∃ A T : Int, (roots.map F).prod = F a*A+factors a roots*T := by
  induction roots with
  | nil => exact ⟨0,1,by simp [factors]⟩
  | cons b bs ih =>
    obtain ⟨c,eq⟩ := decomp b List.mem_cons_self
    obtain ⟨A,T,old⟩ := ih (fun r hr => decomp r (List.mem_cons_of_mem _ hr))
    refine ⟨F b*A+factors a bs*T,c*T,?_⟩
    rw [List.map_cons,List.prod_cons,old]
    have factor_cons : factors a (b::bs)=(a-b)*factors a bs := rfl
    rw [factor_cons]
    calc
      _ = F b*(F a*A)+F b*(factors a bs*T) := Int.mul_add _ _ _
      _ = F b*(F a*A)+(F a+(a-b)*c)*(factors a bs*T) := by rw [←eq]
      _ = F b*(F a*A)+(F a*(factors a bs*T)+((a-b)*c)*(factors a bs*T)) := by
        rw [Int.add_mul]
      _ = (F a*(F b*A)+F a*(factors a bs*T))+((a-b)*factors a bs)*(c*T) := by ac_rfl
      _ = _ := by rw [Int.mul_add]

theorem truncated_product_divides (a s Δ K K₀ : Int) (roots : List Int)
    (d : factors a roots ∣ s*((a-Δ)*(K₀-a*K))) :
    factors a roots ∣ s*(roots.map (fun b => (b-Δ)*(K₀-b*K))).prod := by
  let F b := (b-Δ)*(K₀-b*K)
  obtain ⟨A,T,h⟩ := product_remainder a F roots (fun b _ => ⟨_,evaluation_factor a b Δ K K₀⟩)
  have iden : s*(roots.map F).prod=(s*F a)*A+(factors a roots)*(s*T) := by
    rw [h,Int.mul_add]
    congr 1 <;> ac_rfl
  change factors a roots ∣ s*(roots.map F).prod
  rw [iden]
  exact Int.dvd_add (Int.dvd_trans d (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)

/-- In particular the root 0 is used twice, so the factor a^2 is preserved.
    This proof does not separate a^2 and the other factors by coprimality. -/
theorem square_and_shifts_divide (a s Δ K K₀ : Int) (shifts : List Int)
    (d : a*a*factors a shifts ∣ s*((a-Δ)*(K₀-a*K))) :
    a*a*factors a shifts ∣ s*(((-Δ)*K₀)^2)*
      (shifts.map (fun b => (b-Δ)*(K₀-b*K))).prod := by
  have xd : factors a (0::0::shifts) = a*a*factors a shifts := by
    simp only [factors,List.map_cons,List.prod_cons,Int.sub_zero,Int.mul_assoc]
  have e := truncated_product_divides a s Δ K K₀ (0::0::shifts) (xd.symm ▸ d)
  rw [xd] at e
  simp only [List.map_cons,List.prod_cons,Int.zero_mul,Int.sub_zero,Int.zero_sub,
    Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc] at e ⊢
  exact e

end A033188InteriorFactors
#print axioms A033188InteriorFactors.evaluation_factor
#print axioms A033188InteriorFactors.product_remainder
#print axioms A033188InteriorFactors.truncated_product_divides
#print axioms A033188InteriorFactors.square_and_shifts_divide
