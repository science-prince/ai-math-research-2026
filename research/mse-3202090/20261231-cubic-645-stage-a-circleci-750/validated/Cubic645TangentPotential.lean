import Cubic645RealScalars
import Cubic645SymbolicTangent
import Cubic645Barycentric
import Cubic645PortablePotential
import Mathlib.Tactic

/- V4: only the Mathlib bridge remains unrun. The entire normalized anchor
   inequality (including cast, affine comparison, and square) is in the
   separately checked ordered-field Cubic645PortablePotential module. -/
noncomputable section
namespace Cubic645TangentPotential

open Cubic645TangentNumerics Cubic645TangentTable Cubic645DiscreteRow

def phaseMagnitude (r : Fin 3) : ℝ := (2*(r.val:ℝ)+1)/2
def potential (d τ v : ℝ) : ℝ :=
  2*d*Real.log v+(1579/500:ℝ)*τ*v-(279/50:ℝ)*v^2
def interp (r : Fin 3) (K k : Nat) : ℝ :=
  (lerp (2*K) (table r) (20*k):ℝ)/((2*(K:ℝ))*1000000)

private theorem real_log_laws : Cubic645PortablePotential.LogLaws (E:=ℝ) Real.log :=
  ⟨fun _ _ ap bp => Real.log_mul ap.ne' bp.ne', fun _ ap => Real.log_le_sub_one_of_pos ap⟩

theorem node_zero_nonnegative : ∀ r : Fin 3, 0≤node r 0 := by
  decide +kernel

theorem potential_at_node (r : Fin 3) (j : Fin 11) {v : ℝ} (v0 : 0<v) :
    potential ((j.val:ℝ)/10) (phaseMagnitude r) v≤(node r j:ℝ)/1000000 := by
  have h : Real.log (Cubic645PortablePotential.vpoint (E:=ℝ) r j) ≤
      -(aNum r j:ℝ)*(1000000000:ℝ)⁻¹ := by
    simpa only [Cubic645PortablePotential.vpoint,div_eq_mul_inv] using
      (Cubic645RealScalars.log_node_upper r j).le
  simpa only [potential,phaseMagnitude,Cubic645PortablePotential.potential,
    Cubic645PortablePotential.dpoint,Cubic645PortablePotential.phase,
    Cubic645PortablePotential.Aco,Cubic645PortablePotential.Cco,div_eq_mul_inv] using
    Cubic645PortablePotential.potential_at_node (E:=ℝ) Real.log real_log_laws r j h v v0

private theorem table_at_node (r : Fin 3) (j : Nat) (hj : j≤10) :
    table r j=node r ⟨j,by omega⟩ := by
  unfold table
  apply congrArg (node r)
  apply Fin.ext
  exact Nat.min_eq_left hj

private theorem interp_as_mixture (r : Fin 3) {K k : Nat} (hk : k<K) :
    interp r K k=
      (1-Cubic645Barycentric.weight (F:=ℝ) K k)*
        ((table r (Cubic645Barycentric.blockIndex K k):ℝ)/1000000) +
        Cubic645Barycentric.weight (F:=ℝ) K k*
        ((table r (Cubic645Barycentric.blockIndex K k+1):ℝ)/1000000) := by
  have el : lerp (2*K) (table r) (20*k)=Cubic645Barycentric.scaledLerp (table r) K k := by
    unfold lerp Cubic645Barycentric.scaledLerp Cubic645Barycentric.blockRemain
      Cubic645Barycentric.blockIndex
    ring
  have wpos : (0:ℝ)<((2*K:Nat):ℝ) := by exact_mod_cast (by omega : 0<2*K)
  calc
    _ = (((Cubic645Barycentric.scaledLerp (table r) K k:Int):ℝ)*
          ((2*K:Nat):ℝ)⁻¹)/1000000 := by
      unfold interp
      rw [el,show (2:ℝ)*(K:ℝ)=((2*K:Nat):ℝ) by simp only [Nat.cast_mul,Nat.cast_ofNat]]
      field_simp [wpos.ne'] <;> ring
    _ = _ := by
      rw [Cubic645Barycentric.scaled_lerp_barycentric (F:=ℝ) (table r) K k hk]
      ring

theorem potential_at_index_pos (r : Fin 3) {K k : Nat} (hk : k<K)
    {v : ℝ} (vp : 0<v) :
    potential ((k:ℝ)/(K:ℝ)) (phaseMagnitude r) v ≤ interp r K k := by
  let j := Cubic645Barycentric.blockIndex K k
  let θ : ℝ := Cubic645Barycentric.weight (F:=ℝ) K k
  have j10 : j<10 := (Cubic645Barycentric.canonical_interp_indices K k hk).1
  have θH : 0≤θ ∧ θ≤1 := Cubic645Barycentric.canonical_interp_weight (F:=ℝ) K k hk
  have dim : ((k:ℝ)/(K:ℝ))=
      (1-θ)*((j:ℝ)/10)+θ*(((j+1:Nat):ℝ)/10) := by
    simpa only [j,θ,div_eq_mul_inv] using
      (Cubic645Barycentric.grade_is_barycentric (F:=ℝ) K k hk)
  have h0 := potential_at_node r ⟨j,by omega⟩ vp
  have h1 := potential_at_node r ⟨j+1,by omega⟩ vp
  change potential ((j:ℝ)/10) (phaseMagnitude r) v≤(node r ⟨j,by omega⟩:ℝ)/1000000 at h0
  change potential (((j+1:Nat):ℝ)/10) (phaseMagnitude r) v≤
    (node r ⟨j+1,by omega⟩:ℝ)/1000000 at h1
  rw [←table_at_node r j (by omega)] at h0
  rw [←table_at_node r (j+1) (by omega)] at h1
  calc
    _ = (1-θ)*potential ((j:ℝ)/10) (phaseMagnitude r) v+
        θ*potential (((j+1:Nat):ℝ)/10) (phaseMagnitude r) v := by
      rw [dim]
      unfold potential
      ring
    _ ≤ (1-θ)*((table r j:ℝ)/1000000)+θ*((table r (j+1):ℝ)/1000000) :=
      Cubic645Barycentric.affine_monotone (F:=ℝ) θH.1 θH.2 h0 h1
    _ = _ := (interp_as_mixture r hk).symm

theorem potential_at_index (r : Fin 3) {K k : Nat} (hk : k<K)
    {v : ℝ} (v0 : 0≤v) (hzero : v=0→k=0) :
    potential ((k:ℝ)/(K:ℝ)) (phaseMagnitude r) v ≤ interp r K k := by
  rcases eq_or_lt_of_le v0 with e|hp
  · subst v
    have e := hzero rfl
    subst k
    have mix := interp_as_mixture r hk
    have w0 : Cubic645Barycentric.weight (F:=ℝ) K 0=0 := by
      simp [Cubic645Barycentric.weight,Cubic645Barycentric.blockRemain]
    have j0 : Cubic645Barycentric.blockIndex K 0=0 := by
      simp [Cubic645Barycentric.blockIndex]
    rw [w0,j0,sub_zero,one_mul,zero_mul,add_zero] at mix
    simp only [Nat.cast_zero,zero_div,potential,zero_mul,Real.log_zero,mul_zero,pow_succ,
      sub_zero,add_zero,mix]
    have ht : 0≤table r 0 := by
      rw [table_at_node r 0 (by omega)]
      exact node_zero_nonnegative r
    have H : (0:ℝ)≤(table r 0:ℝ) := by exact_mod_cast ht
    exact div_nonneg H (by norm_num)
  · exact potential_at_index_pos r hk hp

#print axioms potential_at_node
#print axioms potential_at_index_pos
#print axioms potential_at_index

end Cubic645TangentPotential
