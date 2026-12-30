
namespace CubicBandMassInequalities

open Lean.Grind Std CubicFiniteMagnitude CubicFieldBandProduct
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem relative_column_count (N count RS S h p Q T eta : E)
    (N0 : 0<N) (h0 : 0≤h) (h20 : 0≤20-h) (q1 : 1≤Q)
    (hpt : h=20*(p+eta)) (qMargin : Q-1+2*T≤eta)
    (rsCap : RS≤Q*N) (sCap : S≤T*N)
    (hCount : 20*N≤20*count+(20-h)*RS+40*S) :
    p*N≤count := by
  have rs := OrderedRing.mul_le_mul_of_nonneg_left rsCap h20
  have l40 : (0:E)≤40 := by have one := OrderedRing.zero_lt_one (R:=E); grind only
  have sc := OrderedRing.mul_le_mul_of_nonneg_left sCap l40
  let c := 20-(20-h)*Q-40*T
  have hAllow : c*N≤20*count := by unfold c; grind only
  have q0 : 0≤Q-1 := by grind only
  have d0 : 0≤eta-(Q-1+2*T) := by grind only
  have one := OrderedRing.zero_lt_one (R:=E)
  have p20 : (0:E)<20 := by grind only
  have pos1 := OrderedRing.mul_nonneg (Preorder.le_of_lt p20) d0
  have pos2 := OrderedRing.mul_nonneg h0 q0
  have identity : c-20*p = 20*(eta-(Q-1+2*T))+h*(Q-1) := by unfold c; grind only
  have lower : 20*p≤c := by grind only
  have z := OrderedRing.mul_le_mul_of_nonneg_right lower (Preorder.le_of_lt N0)
  rw [Semiring.mul_assoc] at z
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left p20).mp (IsPreorder.le_trans _ _ _ z hAllow)

theorem relative_degree_mass (K L N P count mass p eps : E)
    (Kone : 1≤K) (L0 : 0<L) (N0 : 0<N)
    (hN : N=K*L) (hP : 2*P=(K-1)*N)
    (p0 : 0≤p) (hCount : p*N≤count)
    (degree : count^2≤2*L*mass+L*count) (epsEnough : 1≤4*(K-1)*eps) :
    P*(p^2-eps)≤mass := by
  let v := count*N⁻¹
  have cN := Field.mul_inv_cancel (Preorder.ne_of_gt N0)
  have vN : v*N=count := by unfold v; grind only
  have pv : p≤v := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right N0).mp
    rwa [vN]
  have v0 : 0≤v := IsPreorder.le_trans _ _ _ p0 pv
  have sq : p^2≤v^2 := pow_order p v p0 pv 2
  have k0 : 0≤K-1 := by grind only
  have d0 : 0≤(K-1)*v^2-(K-1)*p^2 := by
    have h := OrderedRing.mul_le_mul_of_nonneg_left sq k0
    grind only
  have eps0 : 0≤4*(K-1)*eps-1 := by grind only
  have sq0 := OrderedRing.sq_nonneg (a:=2*v-1)
  have one := OrderedRing.zero_lt_one (R:=E)
  have four : (0:E)≤4 := by grind only
  have u := OrderedRing.mul_nonneg four d0
  have e : 4*(K*v^2-v-(K-1)*(p^2-eps)) =
    4*((K-1)*v^2-(K-1)*p^2)+(2*v-1)^2+(4*(K-1)*eps-1) := by grind only
  have base : (K-1)*(p^2-eps)≤K*v^2-v := by grind only
  have nl : 0≤N*L := OrderedRing.mul_nonneg (Preorder.le_of_lt N0) (Preorder.le_of_lt L0)
  have z := OrderedRing.mul_le_mul_of_nonneg_left base nl
  have lhs : N*L*((K-1)*(p^2-eps))=(2*L)*(P*(p^2-eps)) := by grind only
  have rhs : N*L*(K*v^2-v)=count^2-L*count := by
    calc
      _ = (L*K)*N*v^2-L*(v*N) := by grind only
      _ = (v*N)^2-L*(v*N) := by grind only
      _ = _ := by rw [vN]
  rw [lhs,rhs] at z
  have degree' : count^2-L*count≤(2*L)*mass := by grind only
  have c2 : 0<(2:E)*L := OrderedRing.mul_pos (by grind only) L0
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left c2).mp (IsPreorder.le_trans _ _ _ z degree')

#print axioms relative_column_count
#print axioms relative_degree_mass

end CubicBandMassInequalities
