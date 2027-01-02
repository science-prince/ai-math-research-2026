import Init

namespace Cubic645TangentNumerics
def fact : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def tDen : Nat := 8000000000

def expDen : Nat := tDen^14*(fact 14*14)

def expNum (a : Nat) : Nat :=
  ((List.range 14).map (fun i=>a^i*tDen^(14-i)*(fact 14*14/fact i))).sum + 15*a^14

theorem factorial_clears_term : ∀ i : Fin 14,
    fact i.val*(fact 14*14/fact i.val)=fact 14*14 := by
  decide +kernel


end Cubic645TangentNumerics

namespace Cubic645EndpointNumerics
open Cubic645TangentNumerics
def expLowerDen (d n : Nat) : Nat := d^n*fact n

def expLowerNum (a d n : Nat) : Nat :=
  ((List.range (n+1)).map (fun i=>a^i*d^(n-i)*(fact n/fact i))).sum

theorem lower_factorial_clears : ∀ i : Fin 26,
    fact i.val*(fact 25/fact i.val)=fact 25 :=
  by decide +kernel


end Cubic645EndpointNumerics


namespace Cubic645SymbolicTaylor

open Lean.Grind Std Cubic645TangentNumerics Cubic645EndpointNumerics

attribute [local instance] Lean.Grind.Semiring.natCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def term (x : E) (i : Nat) : E := x^i*((fact i:E)⁻¹)
def partialTaylor (x : E) (n : Nat) : E := ((List.range n).map (term x)).sum

def upper14 (x : E) : E :=
  partialTaylor x 14+x^14*((15:Nat):E)*(((fact 14*14:Nat):E)⁻¹)

private theorem nat_pos {n : Nat} (np : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n np

private theorem d_ne (n : Nat) (np : 0<n) : (n:E)≠0 := Preorder.ne_of_gt (nat_pos np)

private theorem cast_sum (l : List Nat) :
    (l.sum:E)=(l.map (fun i : Nat=>(i:E))).sum := by
  induction l with
  | nil => simp only [List.sum_nil,Semiring.natCast_zero,List.map_nil]
  | cons a l ih => simp only [List.sum_cons,List.map_cons,Semiring.natCast_add,ih]

private theorem sum_scale {I : Type} (l : List I) (f : I→E) (z : E) :
    ((l.map f).sum)*z=(l.map (fun i=>f i*z)).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,Semiring.zero_mul]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Semiring.right_distrib,ih]

private theorem inv_pow_cancel (d : E) (h : d≠0) (i : Nat) :
    (d⁻¹)^i*d^i=1 := by
  induction i with
  | zero => simp only [Semiring.pow_zero,Semiring.one_mul]
  | succ i ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    have eq : ((d⁻¹)^i*d⁻¹)*(d^i*d)=((d⁻¹)^i*d^i)*(d⁻¹*d) := by grind only
    rw [eq,ih,Field.inv_mul_cancel h,Semiring.one_mul]

private theorem clear_piece (a d F L : E) (h : d≠0) (n i : Nat) (le : i≤n) :
    ((a*d⁻¹)^i*L⁻¹)*(d^n*F)=a^i*d^(n-i)*(F*L⁻¹) := by
  have H : d^n=d^(n-i)*d^i := by rw [←Semiring.pow_add,Nat.sub_add_cancel le]
  rw [CommSemiring.mul_pow,H]
  calc
    _ = (a^i*d^(n-i)*(F*L⁻¹))*((d⁻¹)^i*d^i) := by grind only
    _ = _ := by rw [inv_pow_cancel d h i,Semiring.mul_one]

private theorem fact_pos_nat (i : Nat) : 0<fact i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.mul_pos (by omega) ih

private theorem exact_cast_quot (L hF : Nat) (Lp : 0<L)
    (h : L*(hF/L)=hF) : (hF:E)*((L:E)⁻¹)=((hF/L:Nat):E) := by
  have em := congrArg (fun n : Nat=>(n:E)) h
  rw [Semiring.natCast_mul] at em
  have hl := Field.mul_inv_cancel (d_ne (E:=E) L Lp)
  calc
    _ = ((L:E)*((hF/L:Nat):E))*((L:E)⁻¹) := by rw [em]
    _ = ((hF/L:Nat):E)*((L:E)*(L:E)⁻¹) := by grind only
    _ = _ := by rw [hl,Semiring.mul_one]

theorem upper14_exact_denominator (a : Nat) :
    upper14 ((a:E)*(tDen:E)⁻¹)*(expDen:E)=(expNum a:E) := by
  let d : E := tDen
  let F : E := ((fact 14*14:Nat):E)
  have d0 : d≠0 := d_ne tDen (by decide)
  have F0 : F≠0 := d_ne (fact 14*14) (by decide)
  have den : (expDen:E)=d^14*F := by simp only [expDen,Semiring.natCast_mul,Semiring.natCast_pow,d,F]
  have t (i : Nat) (hi : i∈List.range 14) :
      term ((a:E)*d⁻¹) i*(expDen:E)=
        ((a^i*tDen^(14-i)*(fact 14*14/fact i):Nat):E) := by
    have hil := List.mem_range.mp hi
    have C := factorial_clears_term ⟨i,hil⟩
    change fact i*(fact 14*14/fact i)=fact 14*14 at C
    have Q := exact_cast_quot (E:=E) (fact i) (fact 14*14) (fact_pos_nat i) C
    unfold term
    rw [den,clear_piece _ _ _ _ d0 14 i (Nat.le_of_lt hil)]
    change (a:E)^i*d^(14-i)*(F*(fact i:E)⁻¹)=_
    rw [show F*(fact i:E)⁻¹=((fact 14*14/fact i:Nat):E) from Q]
    simp only [Semiring.natCast_mul,Semiring.natCast_pow,d]
  have T :
      (((a:E)*d⁻¹)^14*((15:Nat):E)*F⁻¹)*(expDen:E)=((15*a^14:Nat):E) := by
    rw [den]
    have C := clear_piece (a:E) d F F d0 14 14 (by omega)
    have x := Field.mul_inv_cancel F0
    rw [Nat.sub_self,Semiring.pow_zero,x,Semiring.mul_one,Semiring.mul_one] at C
    calc
      _ = ((15:Nat):E)*((((a:E)*d⁻¹)^14*F⁻¹)*(d^14*F)) := by grind only
      _ = ((15:Nat):E)*(a:E)^14 := by rw [C]
      _ = _ := by simp only [Semiring.natCast_mul,Semiring.natCast_pow]
  unfold upper14 partialTaylor
  change (((List.range 14).map (term ((a:E)*d⁻¹))).sum+
    ((a:E)*d⁻¹)^14*((15:Nat):E)*F⁻¹)*(expDen:E)=_
  rw [Semiring.right_distrib,sum_scale,T]
  unfold expNum
  rw [Semiring.natCast_add,cast_sum,List.map_map]
  apply congrArg (fun y : E=>y+((15*a^14:Nat):E))
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact t i hi

theorem lower25_exact_denominator (a d : Nat) (hd : 0<d) :
    partialTaylor ((a:E)*(d:E)⁻¹) 26*(expLowerDen d 25:E)=(expLowerNum a d 25:E) := by
  let D : E := d
  let F : E := fact 25
  have d0 : D≠0 := d_ne d hd
  have den : (expLowerDen d 25:E)=D^25*F := by
    simp only [expLowerDen,Semiring.natCast_mul,Semiring.natCast_pow,D,F]
  have t (i : Nat) (hi : i∈List.range 26) :
      term ((a:E)*D⁻¹) i*(expLowerDen d 25:E)=
        ((a^i*d^(25-i)*(fact 25/fact i):Nat):E) := by
    have hil := List.mem_range.mp hi
    have C := lower_factorial_clears ⟨i,hil⟩
    change fact i*(fact 25/fact i)=fact 25 at C
    have Q := exact_cast_quot (E:=E) (fact i) (fact 25) (fact_pos_nat i) C
    unfold term
    rw [den,clear_piece _ _ _ _ d0 25 i (by omega)]
    change (a:E)^i*D^(25-i)*(F*(fact i:E)⁻¹)=_
    rw [show F*(fact i:E)⁻¹=((fact 25/fact i:Nat):E) from Q]
    simp only [Semiring.natCast_mul,Semiring.natCast_pow,D]
  unfold expLowerNum partialTaylor
  rw [sum_scale,cast_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact t i hi

#print axioms upper14_exact_denominator
#print axioms lower25_exact_denominator

end Cubic645SymbolicTaylor
