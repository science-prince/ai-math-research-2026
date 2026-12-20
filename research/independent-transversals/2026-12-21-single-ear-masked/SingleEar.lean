import Std
namespace SingleEar

theorem maskedOne (u z : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    max 0 (u+z-1) ≤ u*z := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-u by grind) (show 0 ≤ 1-z by grind)
  by_cases g : 0 ≤ u+z-1
  · rw [Rat.max_def, if_pos g]
    grind
  · rw [Rat.max_def, if_neg g]
    exact Rat.mul_nonneg hu0 hz0

theorem axisChord (x X b : Rat) (hx : 0≤x) (hX : x≤X) (hb : b≤0) :
    X*max 0 (b+x) ≤ x*max 0 (b+X) := by
  by_cases h : 0 ≤ b+x
  · have h' : 0 ≤ b+X := by grind
    have e := Rat.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ X-x by grind)
    rw [Rat.max_def, if_pos h, Rat.max_def, if_pos h']
    grind
  · rw [Rat.max_def, if_neg h, Rat.mul_zero]
    apply Rat.mul_nonneg hx
    by_cases h' : 0 ≤ b+X
    · rw [Rat.max_def, if_pos h']
      exact h'
    · rw [Rat.max_def, if_neg h']
      decide

theorem biChord (u v U V l : Rat) (hu : 0≤u) (hv : 0≤v)
    (hU : u≤U) (hV : v≤V) (hlU : l≤2-U) (hlV : l≤2-V) :
    U*V*max 0 (l-2+u+v) ≤ u*v*max 0 (l-2+U+V) := by
  have m1 := axisChord u U (l-2+v) hu hU (by grind)
  have m2 := axisChord v V (l-2+U) hv hV (by grind)
  have e1 : l-2+v+u = l-2+u+v := by grind
  have e2 : l-2+v+U = l-2+U+v := by grind
  rw [e1,e2] at m1
  have A := Rat.mul_le_mul_of_nonneg_right m1 (show 0≤V by grind)
  have B := Rat.mul_le_mul_of_nonneg_left m2 hu
  have e3 : U*V*max 0 (l-2+u+v) = U*max 0 (l-2+u+v)*V := by grind
  have e4 : u*max 0 (l-2+U+v)*V = u*(V*max 0 (l-2+U+v)) := by grind
  have e5 : u*(v*max 0 (l-2+U+V)) = u*v*max 0 (l-2+U+V) := by grind
  rw [←e3, e4] at A
  rw [e5] at B
  exact Rat.le_trans A B

theorem factorChoice (X Y l : Rat) (hX : X≤1) (hY : 0≤Y) (hYX : Y≤X)
    (hcap : 2*X+Y≤2) (e : (2-Y)*l=2*(2-X-Y)) :
    1≤l ∧ l≤2-X ∧ 0≤l-2+X+Y ∧
      2*X*max 0 (l-2+X+Y)=l*X*Y := by
  have pos : 0<2-Y := by grind
  have hc : 0≤X*Y := Rat.mul_nonneg (by grind) hY
  have hlo : 1≤l := Rat.le_of_mul_le_mul_left (show (2-Y)*1 ≤ (2-Y)*l by grind) pos
  have hhi : l≤2-X :=
    Rat.le_of_mul_le_mul_left (show (2-Y)*l ≤ (2-Y)*(2-X) by grind) pos
  have eq : 2*(l-2+X+Y)=Y*l := by grind
  have hnon : 0≤l-2+X+Y := by
    have h := Rat.mul_nonneg hY (show 0≤l by grind)
    grind
  refine ⟨hlo,hhi,hnon,?_⟩
  rw [Rat.max_def, if_pos hnon]
  have m := congrArg (fun a : Rat => X*a) eq
  grind

theorem compose (f k:Rat) (hf : 0≤f) (hf1 : f≤1) (hk : 0≤k) (hk1 : k≤1) :
  0≤f+(1-f)*k ∧ f+(1-f)*k≤1 ∧
    1-(f+(1-f)*k)=(1-f)*(1-k) := by
  have hp := Rat.mul_nonneg (show 0≤1-f by grind) hk
  have hq := Rat.mul_nonneg (show 0≤1-f by grind) (show 0≤1-k by grind)
  grind

#print axioms maskedOne
#print axioms axisChord
#print axioms biChord
#print axioms factorChoice
#print axioms compose
end SingleEar
