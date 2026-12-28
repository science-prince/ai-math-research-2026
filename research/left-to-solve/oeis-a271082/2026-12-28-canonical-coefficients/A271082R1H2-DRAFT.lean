import OMAReductions.R_oeis_a271082_R1

-- Source: https://oeis.org/A271082. Exact conditionally terminating trail coefficient identity.
namespace A271082Coeff
open OMA.S_oeis_a271082

theorem twoAdic_pow_dvd (n : Nat) : 2 ^ twoAdicExponent n ∣ n := by
  unfold twoAdicExponent
  exact Nat.findGreatest_spec (m:=0) (Nat.zero_le n) (by simp)

theorem product_step (x : Nat) :
    2 ^ twoAdicExponent (3*x+1) * compressedOddStep x = 3*x+1 :=
  Nat.mul_div_cancel' (twoAdic_pow_dvd (3*x+1))

def tailCoeffs (s : Nat) : List Nat → List Int
  | [] => []
  | [e] => [2^s - 2^(s+e)]
  | e::f::es => 2^s :: tailCoeffs (s+e) (f::es)

theorem tailCoeffs_eq (s : Nat) (es : List Nat) :
    tailCoeffs s es = (List.range es.length).map (fun j =>
      if j+1 = es.length
      then (2 : Int)^(s+es.dropLast.sum) - (2 : Int)^(s+es.sum)
      else (2 : Int) ^ (s+(es.take j).sum)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases es with
    | nil => simp [tailCoeffs,List.range_succ_eq_map]
    | cons f es =>
      rw [tailCoeffs,List.length_cons,List.range_succ_eq_map]
      simp only [List.map_cons, List.take_zero, List.sum_nil,
        Nat.add_zero, List.length_cons, Nat.succ.injEq,
        Nat.zero_ne_add_one, ↓reduceIte, List.map_map]
      congr 1
      rw [ih]
      apply List.map_congr_left
      intro j hj
      simp [List.take_succ_cons, List.dropLast, Nat.add_assoc]

theorem official_coeffs {x : Nat} {es : List Nat} (hx : x≠1) :
    coefficientsFromTrail x es = (x:Int) :: tailCoeffs 0 es := by
  rw [coefficientsFromTrail, if_neg hx]
  dsimp only
  rw [List.range_succ_eq_map]
  simp [tailCoeffs_eq,Function.comp_def]

theorem factor_aux {x : Nat} {es : List Nat} (h : IsExponentTrail x es) (hne : es ≠ []) (s : Nat) :
    evalHighToLowAux 3 (tailCoeffs s es) ((2:Int)^s*(x:Int)) = 0 := by
  induction es generalizing x s with
  | nil => exact (hne rfl).elim
  | cons e es ih =>
    obtain ⟨_,he,ht⟩ := h
    have step : (2:Int)^(s+e)*(compressedOddStep x:Int) =
        (2:Int)^s*(x:Int)*3 + (2:Int)^s := by
      have hm : (2:Int)^e*(compressedOddStep x:Int) = 3*(x:Int)+1 := by
        rw [he]
        have k := congrArg Int.ofNat (product_step x)
        simpa using k
      rw [Int.pow_add, Int.mul_assoc, hm, Int.mul_add]
      grind
    cases es with
    | nil =>
      simp only [IsExponentTrail] at ht
      simp only [tailCoeffs,evalHighToLowAux]
      rw [ht, Int.natCast_one, Int.mul_one] at step
      omega
    | cons f es =>
      simp only [tailCoeffs,evalHighToLowAux]
      rw [←step]
      exact ih ht (by simp) (s+e)

theorem canonical_root {x : Nat} {es : List Nat} (ht : IsExponentTrail x es) :
    evalHighToLow (coefficientsFromTrail x es) 3 = 0 := by
  by_cases hx : x=1
  · simp [hx, coefficientsFromTrail, evalHighToLow, evalHighToLowAux]
  · have hne : es ≠ [] := by
      intro he
      subst es
      exact hx ht
    rw [official_coeffs hx]
    simpa [evalHighToLow,evalHighToLowAux] using factor_aux ht hne 0

end A271082Coeff

theorem OMA.solution : OMA.R_oeis_a271082_R1.H2 := by
  intro x es h
  exact A271082Coeff.canonical_root h
