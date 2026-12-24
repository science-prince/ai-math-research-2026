import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ScaledTangentQuadratic

def discr (A B C : Int) : Int := B*B-4*A*C
def form (A B C p q : Int) : Int := A*p*p+B*p*q+C*q*q
def norm (D w q : Int) : Int := w*w-D*q*q

theorem discriminant_identity (A B C p q : Int) :
    norm (discr A B C) (2*A*p+B*q) q = 4*A*form A B C p q := by
  unfold norm discr form
  grind

theorem norm_product (D u v w q : Int) :
    norm D (u*w+D*v*q) (v*w+u*q) = norm D u v * norm D w q := by
  unfold norm
  grind

theorem unit_preserves_norm (D u v w q : Int) (h : norm D u v = 1) :
    norm D (u*w+D*v*q) (v*w+u*q) = norm D w q := by
  rw [norm_product, h, Int.one_mul]

theorem unit_inverse_first (D u v w q : Int) (h : norm D u v = 1) :
    u*(u*w+D*v*q)-D*v*(v*w+u*q)=w := by
  calc
    _ = norm D u v*w := by unfold norm; grind
    _ = w := by simp [h]

theorem unit_inverse_second (D u v w q : Int) (h : norm D u v = 1) :
    u*(v*w+u*q)-v*(u*w+D*v*q)=q := by
  calc
    _ = norm D u v*q := by unfold norm; grind
    _ = q := by simp [h]

theorem congruence_first (D M k l w q : Int) :
    (1+M*k)*w+D*(M*l)*q = w+M*(k*w+D*l*q) := by grind

theorem congruence_second (M k l w q : Int) :
    M*l*w+(1+M*k)*q = q+M*(l*w+k*q) := by grind

theorem odd_maintained (A q t : Int) (h : q%2=1) :
    (q+4*A*t)%2=1 := by
  have e : q+4*A*t = q+2*(2*A*t) := by grind
  rw [e]
  omega

theorem lift_congruence (s B A w q j k t : Int) (h : s*w-B*q=2*A*j) :
    s*(w+4*A*k)-B*(q+4*A*t)=2*A*(j+2*(s*k-B*t)) := by
  calc
    _ = s*w-B*q+4*A*(s*k-B*t) := by grind
    _ = _ := by rw [h]; grind

theorem odd_square (x : Int) (h : x%2=1) : (x*x)%8=1 := by
  rw [Int.mul_emod]
  have c : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rcases c with c|c|c|c <;> simp [c]

theorem exceptional_norm_residue (p q : Int) (h : q%2=1) :
    form 2 (-10) 11 p q %4=3 := by
  have v : (5*q-2*p)%2=1 := by omega
  have w := odd_square (5*q-2*p) v
  have x := odd_square q h
  have e : (5*q-2*p)*(5*q-2*p)-3*(q*q)=2*form 2 (-10) 11 p q := by
    unfold form
    grind
  omega

theorem exceptional_min_positive (p q : Int) (h : q%2=1)
    (hf : 0<form 2 (-10) 11 p q) : 3≤form 2 (-10) 11 p q := by
  have e := exceptional_norm_residue p q h
  omega

theorem exceptional_scaled_bound (S x y : Int) (hs : 0<S)
    (hy : 0≤y) (h₁ : 30*x≤107*S) (h₂ : 6*y≤5*S) :
    180*(x*y)≤535*(S*S) := by
  have p₁ := Int.mul_le_mul_of_nonneg_right h₁ hy
  have p₂ := Int.mul_le_mul_of_nonneg_left h₂ (show 0≤107*S by omega)
  have a : (30*x)*y=30*(x*y) := by grind
  have b : (107*S)*(6*y)=6*((107*S)*y) := by grind
  have c : (107*S)*(5*S)=535*(S*S) := by grind
  rw [a] at p₁
  rw [b,c] at p₂
  omega

theorem excluded_integer_norm (S x y z : Int) (hs : 0<S)
    (hy : 0≤y) (h₁ : 30*x≤107*S) (h₂ : 6*y≤5*S)
    (hp : x*y = z*(S*S)) : z<3 := by
  have e := exceptional_scaled_bound S x y hs hy h₁ h₂
  rw [hp] at e
  have ee : 180*(z*(S*S))=(180*z)*(S*S) := by grind
  rw [ee] at e
  by_cases h3 : z<3
  · exact h3
  · have hSS := Int.mul_pos hs hs
    have ht := Int.mul_lt_mul_of_pos_right (show (535:Int)<180*z by omega) hSS
    omega

theorem exceptional_rational_ceiling : (535 : Int) < 3*180 := by decide

theorem adjugate_first (p q a b c d : Int) :
    (p*d-b*q)*a+(a*q-p*c)*b=p*(a*d-b*c) := by grind

theorem adjugate_second (p q a b c d : Int) :
    (p*d-b*q)*c+(a*q-p*c)*d=q*(a*d-b*c) := by grind

theorem cf_det_step (p r q s a : Int) :
    (a*p+r)*q-p*(a*q+s) = -(p*s-r*q) := by grind

theorem basis_outer (T Q b : Int) (hq : 0<Q) (ht : Q<T) :
    b≤-1 ∨ 2≤b → T<Q-T*b ∨ T<T*b-Q := by
  have hT : 0≤T := by omega
  intro h
  rcases h with hm|hp
  · have e := Int.mul_le_mul_of_nonneg_left hm hT
    have ee : T*(-1) = -T := by grind
    rw [ee] at e
    omega
  · have e := Int.mul_le_mul_of_nonneg_left hp hT
    have ee : T*2 = 2*T := by grind
    rw [ee] at e
    omega

theorem strict_interior_coeff (x y s : Int) (hs : 0<s)
    (hx : 2*s≤x) (hy : 2*s<y) : s*(x+y)<x*y := by
  have h0 := Int.mul_nonneg (show 0≤x-2*s by omega) (show 0≤y-s by omega)
  have h1 := Int.mul_pos hs (show 0<y-2*s by omega)
  have e : x*y-s*(x+y)=(x-2*s)*(y-s)+s*(y-2*s) := by grind
  omega

theorem rational_pole_mult (p q k S L : Int) :
    (k*q)*L-(k*p)*S=k*(q*L-p*S) := by grind

theorem coefficient_scale_square (k p q a b : Int) :
    (k*q)*((k*q)*a-(k*p)*b)=k*k*(q*(q*a-p*b)) := by grind

theorem only_endpoints (A t : Int) (h : 1≤t ∧ t<A)
    (hm : ¬ (2≤t ∧ t≤A-2)) : t=1 ∨ t=A-1 := by omega

def cmul (a b : Int×Int) : Int×Int :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def cpow (z : Int×Int) : Nat→Int×Int
  | 0 => (1,0)
  | n+1 => cmul z (cpow z n)

theorem machin_first :
    let z:=cmul (cpow (5,1) 4) (239,-1)
    z.1=z.2 ∧ 0<z.1 := by decide

theorem machin_second :
    let z:=cmul (cpow (2,1) 2) (7,-1)
    z.1=z.2 ∧ 0<z.1 := by decide

theorem unit_two : norm 8 577 204=1 ∧ (577-1)%4=0 ∧ (204:Int)%4=0 := by decide
theorem unit_three : norm 12 97 28=1 ∧ (97-1)%4=0 ∧ (28:Int)%4=0 := by decide
theorem unit_exceptional :
    norm 12 18817 5432=1 ∧ (18817-1)%8=0 ∧ (5432:Int)%8=0 := by decide

theorem model_seeds :
    form 1 0 (-2) 1 1=-1 ∧ form 1 0 (-3) 1 1=-2 ∧ form 2 (-10) 11 1 1=3 := by decide

end ScaledTangentQuadratic

#print axioms ScaledTangentQuadratic.discriminant_identity
#print axioms ScaledTangentQuadratic.norm_product
#print axioms ScaledTangentQuadratic.unit_preserves_norm
#print axioms ScaledTangentQuadratic.unit_inverse_first
#print axioms ScaledTangentQuadratic.unit_inverse_second
#print axioms ScaledTangentQuadratic.congruence_first
#print axioms ScaledTangentQuadratic.congruence_second
#print axioms ScaledTangentQuadratic.odd_maintained
#print axioms ScaledTangentQuadratic.lift_congruence
#print axioms ScaledTangentQuadratic.odd_square
#print axioms ScaledTangentQuadratic.exceptional_norm_residue
#print axioms ScaledTangentQuadratic.exceptional_min_positive
#print axioms ScaledTangentQuadratic.exceptional_scaled_bound
#print axioms ScaledTangentQuadratic.excluded_integer_norm
#print axioms ScaledTangentQuadratic.exceptional_rational_ceiling
#print axioms ScaledTangentQuadratic.adjugate_first
#print axioms ScaledTangentQuadratic.adjugate_second
#print axioms ScaledTangentQuadratic.cf_det_step
#print axioms ScaledTangentQuadratic.basis_outer
#print axioms ScaledTangentQuadratic.strict_interior_coeff
#print axioms ScaledTangentQuadratic.rational_pole_mult
#print axioms ScaledTangentQuadratic.coefficient_scale_square
#print axioms ScaledTangentQuadratic.only_endpoints
#print axioms ScaledTangentQuadratic.machin_first
#print axioms ScaledTangentQuadratic.machin_second
#print axioms ScaledTangentQuadratic.unit_two
#print axioms ScaledTangentQuadratic.unit_three
#print axioms ScaledTangentQuadratic.unit_exceptional
#print axioms ScaledTangentQuadratic.model_seeds
