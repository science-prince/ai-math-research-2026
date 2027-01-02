
namespace CubicBinomialTriangularSpan
open Lean.Grind CubicSyntheticRoots
attribute [local instance] Semiring.natCast

variable {F : Type} [Field F]

theorem ev_append_zero (x : F) (p : List F) : ev x (p++[0])=ev x p := by
  induction p with
  | nil => simp only [List.nil_append,ev,Semiring.mul_zero,Semiring.add_zero]
  | cons a p ih => simp only [List.cons_append,ev,ih]

theorem ev_drop_zero_leading (x : F) (p : List F) (pn : p≠[]) (h : leading p=0) :
    ev x p.dropLast=ev x p := by
  have g : p.getLast pn=0 := by
    simpa only [leading,List.getLast?_eq_some_getLast pn,Option.getD_some] using h
  calc
    _ = ev x (p.dropLast++[0]) := (ev_append_zero x _).symm
    _ = _ := by rw [←g,List.dropLast_concat_getLast pn]

theorem basis_spans_dense_polynomials (n : Nat) (p : List F) (pl : p.length=n)
    (hn : Function.Injective fun a : Nat=>(a:F)) :
    ∃ w : Fin n→F, ∀ x, ev x (binCombo n w)=ev x p := by
  induction n generalizing p with
  | zero =>
    have z := List.length_eq_zero_iff.mp pl
    subst p
    exact ⟨Fin.elim0,fun _=>rfl⟩
  | succ n ih =>
    let bp := (binPoly n : List F)
    let a := leading p * (leading bp)⁻¹
    let q := dpadd p (dpscale (-a) bp)
    have bl : bp.length=n+1 := binPoly_len n
    have ql : q.length=n+1 := by simp only [q,len_dpadd,pl,dpscale,List.length_map,bl,Nat.max_self]
    have bn : leading bp≠0 := binPoly_leading n hn
    have aq : a*leading bp=leading p := by
      unfold a
      rw [Semiring.mul_assoc,Field.inv_mul_cancel bn,Semiring.mul_one]
    have qz : leading q=0 := by
      unfold q
      rw [leading_dpadd_equal _ _ (by simp only [pl,dpscale,List.length_map,bl]),leading_dpscale]
      grind only
    have wne : q≠[] := by
      intro z
      simp [z] at ql
    obtain ⟨w,hw⟩ := ih q.dropLast (by simp only [List.length_dropLast,ql,Nat.add_sub_cancel]) 
    let c : Fin (n+1)→F := Fin.lastCases a w
    refine ⟨c,?_⟩
    intro x
    have tail : (fun i : Fin n=>c i.castSucc)=w := by
      funext i
      simp [c]
    have la : c (Fin.last n)=a := by simp [c]
    rw [binCombo,ev_dpadd,ev_dpscale,tail,la,hw,ev_drop_zero_leading _ _ wne qz]
    change ev x q+a*ev x bp=ev x p
    unfold q
    rw [ev_dpadd,ev_dpscale]
    grind only

def linPower (c : F) : Nat→List F
  | 0 => [1]
  | n+1 => dpmul [c,1] (linPower c n)

theorem lin_power_length (c : F) (n : Nat) : (linPower c n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : linPower c n≠[] := by intro e; simp [e] at ih
    rw [linPower,len_dpmul _ _ (by simp) ne,ih]
    simp; omega

theorem lin_power_leading (c : F) (n : Nat) : leading (linPower c n)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have nz : linPower c n≠[] := by
      intro z
      have l := lin_power_length c n
      simp [z] at l
    rw [linPower,leading_dpmul _ _ (by simp) nz,ih]
    change (1:F)*1=1
    exact Semiring.one_mul _

theorem lin_power_ev (c x : F) (n : Nat) : ev x (linPower c n)=(x+c)^n := by
  induction n with
  | zero => simp only [linPower,ev,Semiring.mul_zero,Semiring.add_zero,Semiring.pow_zero]
  | succ n ih =>
    rw [linPower,ev_dpmul,ih,Semiring.pow_succ]
    simp only [ev,Semiring.mul_zero,Semiring.add_zero,Semiring.mul_one]
    grind only

theorem binPoly_leading_factorial (n : Nat) :
    leading (binPoly n : List F)=((CubicDeterminantConstants.fac n:Nat):F)⁻¹ := by
  induction n with
  | zero =>
    change (1:F)=((1:Nat):F)⁻¹
    rw [Semiring.natCast_one,Field.inv_one]
  | succ n ih =>
    have p : (binPoly n : List F)≠[] := by
      intro z
      have l := (binPoly_len n : (binPoly n : List F).length=n+1)
      simp [z] at l
    rw [binPoly,leading_dpscale,leading_dpmul _ _ (by simp) p,ih,
      CubicDeterminantConstants.fac,Semiring.natCast_mul,Field.inv_mul]
    change _*((1:F)*_)=_
    rw [Semiring.one_mul]

def centeredMonomial (c : F) (k : Nat) : List F :=
  dpscale (((CubicDeterminantConstants.fac k:Nat):F)⁻¹) (linPower (-c) k)

theorem centered_monomial_evaluation (c x : F) (k : Nat) :
    ev x (centeredMonomial c k)=((CubicDeterminantConstants.fac k:Nat):F)⁻¹*(x-c)^k := by
  rw [centeredMonomial,ev_dpscale,lin_power_ev]
  have e : x + (-c)=x-c := by grind only
  rw [e]

/-- The normalized shifted monomial and the actual binomial polynomial
    differ by a combination of strictly smaller binomial basis members. -/
theorem centered_monomial_triangular (c : F) (k : Nat)
    (hn : Function.Injective fun a : Nat=>(a:F)) :
    ∃ v : Fin k→F, ∀ x,ev x (centeredMonomial c k)=ev x (binPoly k)+ev x (binCombo k v) := by
  let p := centeredMonomial c k
  let b := (binPoly k:List F)
  let d := dpadd p (dpscale (-1) b)
  have pl : p.length=k+1 := by
    simp only [p,centeredMonomial,dpscale,List.length_map,lin_power_length]
  have bl : b.length=k+1 := binPoly_len k
  have dl : d.length=k+1 := by simp only [d,len_dpadd,dpscale,List.length_map,pl,bl,Nat.max_self]
  have plb : leading p=leading b := by
    unfold p b centeredMonomial
    rw [leading_dpscale,lin_power_leading,Semiring.mul_one,binPoly_leading_factorial]
  have d0 : leading d=0 := by
    unfold d
    rw [leading_dpadd_equal _ _ (by simp only [dpscale,List.length_map,pl,bl]),leading_dpscale,plb]
    grind only
  have dne : d≠[] := by intro z; simp [z] at dl
  obtain ⟨v,hv⟩ := basis_spans_dense_polynomials k d.dropLast
    (by simp only [List.length_dropLast,dl,Nat.add_sub_cancel]) hn
  refine ⟨v,?_⟩
  intro x
  rw [hv,ev_drop_zero_leading _ _ dne d0]
  change ev x p=ev x b+ ev x d
  unfold d
  rw [ev_dpadd,ev_dpscale]
  grind only

#print axioms ev_append_zero
#print axioms ev_drop_zero_leading
#print axioms basis_spans_dense_polynomials
#print axioms lin_power_length
#print axioms lin_power_leading
#print axioms lin_power_ev
#print axioms binPoly_leading_factorial
#print axioms centered_monomial_evaluation
#print axioms centered_monomial_triangular
end CubicBinomialTriangularSpan
