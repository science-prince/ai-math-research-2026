import OMAReductions.R_mse_3202090_R1_H2_R3_H1_R1
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic


/- Source module: CubicVerifiedRoots. -/
section
local instance (priority := 2000) cubicBoundOfNat0 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicPermutationWindow

open Lean.Grind

structure MinorTerm where
  coeff : Int
  uexp : Nat
  aexp : Nat

def combineTerms (a b : MinorTerm) : MinorTerm :=
  ⟨a.coeff*b.coeff,a.uexp+b.uexp,a.aexp+b.aexp⟩

def productTerm : List MinorTerm → MinorTerm
  | [] => ⟨1,0,0⟩
  | a::as => combineTerms a (productTerm as)

theorem productTerm_aexp (l : List MinorTerm) :
    (productTerm l).aexp=(l.map MinorTerm.aexp).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [productTerm,combineTerms,List.map_cons,List.sum_cons,ih]

structure SignedPermutation (n : Nat) where
  fn : Fin n → Fin n
  inj : Function.Injective fn
  surj : Function.Surjective fn
  sign : Int

def entryTerm {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (i j : Fin n) : MinorTerm := ⟨coef i j,ell i*r j,ell i*w j⟩

def permutationTerm {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (p : SignedPermutation n) : MinorTerm :=
  combineTerms ⟨p.sign,0,0⟩
    (productTerm ((List.finRange n).map (fun i => entryTerm coef ell r w i (p.fn i))))

def exponentOf {n : Nat} (ell w : Fin n → Nat) (p : SignedPermutation n) : Nat :=
  ((List.finRange n).map (fun i => ell i*w (p.fn i))).sum

def doubledCenter {n : Nat} (L : Nat) (ell w : Fin n → Nat) (p : SignedPermutation n) : Int :=
  ((List.finRange n).map (fun i => (2*(ell i:Int)-(L:Int)+1)*(w (p.fn i):Int))).sum

def colSum {n : Nat} (w : Fin n → Nat) : Int :=
  ((List.finRange n).map (fun i => (w i:Int))).sum

theorem permutationTerm_exponent {n : Nat} (coef : Fin n → Fin n → Int) (ell r w : Fin n → Nat)
    (p : SignedPermutation n) : (permutationTerm coef ell r w p).aexp=exponentOf ell w p := by
  simp [permutationTerm,combineTerms,productTerm_aexp,exponentOf,entryTerm,List.map_map,Function.comp_def]

theorem sum_int_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons,ih]
  | swap a b l => simp only [List.sum_cons]; grind only
  | trans f g hf hg => exact hf.trans hg

theorem finRange_perm {n : Nat} (p : SignedPermutation n) :
    ((List.finRange n).map p.fn).Perm (List.finRange n) := by
  have nr : (List.finRange n).Nodup := List.nodup_finRange n
  have nm : ((List.finRange n).map p.fn).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp nr).imp (fun hh he => hh (p.inj he))
  apply (List.perm_ext_iff_of_nodup nm nr).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange i,?_⟩
  intro _
  obtain ⟨j,e⟩ := p.surj i
  exact List.mem_map.mpr ⟨j,List.mem_finRange j,e⟩

theorem int_sum_fin_perm {n : Nat} (f : Fin n → Int) (p : SignedPermutation n) :
    ((List.finRange n).map (fun i => f (p.fn i))).sum=((List.finRange n).map f).sum := by
  simpa only [List.map_map,Function.comp_def] using sum_int_perm ((finRange_perm p).map f)

theorem int_cast_nat_sum (s : List Nat) : (s.sum:Int)=(s.map fun n : Nat => (n:Int)).sum := by
  induction s with
  | nil => rfl
  | cons n s ih => simp only [List.sum_cons,List.map_cons,Int.natCast_add,ih]

theorem int_sum_linear {A : Type} (s : List A) (f g : A → Int) (a b : Int) :
    (s.map (fun x => a*f x+b*g x)).sum=a*(s.map f).sum+b*(s.map g).sum := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem exponent_center_identity {n : Nat} (L : Nat) (ell w : Fin n → Nat)
    (p : SignedPermutation n) :
    2*(exponentOf ell w p:Int)=doubledCenter L ell w p+((L:Int)-1)*colSum w := by
  unfold exponentOf doubledCenter colSum
  have e (i : Fin n) :
      (2*(ell i:Int)-(L:Int)+1)*(w (p.fn i):Int)=
        2*((ell i*w (p.fn i):Nat):Int)+(1-(L:Int))*(w (p.fn i):Int) := by
    rw [Int.natCast_mul]
    grind only
  simp only [int_cast_nat_sum,List.map_map,Function.comp_def,e,int_sum_linear]
  rw [int_sum_fin_perm (fun i : Fin n => (w i:Int)) p]
  grind only

theorem min_nat_on_nonempty {α : Type} (f : α → Nat) (l : List α) (hn : l≠[]) :
    ∃ a∈ l, ∀ b∈ l, f a≤ f b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f a≤ f z
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · exact Nat.le_refl _
        · exact Nat.le_trans le (ht b hh)
      · refine ⟨z,List.mem_cons_of_mem a hz,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · omega
        · exact ht b hh

theorem max_nat_on_nonempty {α : Type} (f : α → Nat) (l : List α) (hn : l≠[]) :
    ∃ a∈ l, ∀ b∈ l, f b≤ f a := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f z≤ f a
      · refine ⟨a,List.mem_cons_self,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · exact Nat.le_refl _
        · exact Nat.le_trans (ht b hh) le
      · refine ⟨z,List.mem_cons_of_mem a hz,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hh
        · omega
        · exact ht b hh

theorem permutation_exponent_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L cap : Nat) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈ perms, -(cap:Int)≤ doubledCenter L ell w p ∧ doubledCenter L ell w p≤ (cap:Int)) :
    ∃ nmin D : Nat, D≤ cap ∧
      ∀ t∈ perms.map (permutationTerm coef ell r w), nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf ell w) perms hne
  obtain ⟨q,hq,hhi⟩ := max_nat_on_nonempty (exponentOf ell w) perms hne
  have yp := exponent_center_identity L ell w p
  have yq := exponent_center_identity L ell w q
  have cp := (hc p hp).1
  have cq := (hc q hq).2
  have l := hlo q hq
  refine ⟨exponentOf ell w p,exponentOf ell w q-exponentOf ell w p,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  exact ⟨hlo v hv,by have h:=hhi v hv; omega⟩

theorem permutation_exponent_squared_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L : Nat) (capacity : Int) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈ perms, 36*(doubledCenter L ell w p)^2 ≤ capacity) :
    ∃ nmin D : Nat, 36*(D:Int)^2≤ capacity ∧
      ∀ t∈ perms.map (permutationTerm coef ell r w), nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf ell w) perms hne
  obtain ⟨q,hq,hhi⟩ := max_nat_on_nonempty (exponentOf ell w) perms hne
  let D := exponentOf ell w q-exponentOf ell w p
  let P := doubledCenter L ell w p
  let Q := doubledCenter L ell w q
  have hP := exponent_center_identity L ell w p
  have hQ := exponent_center_identity L ell w q
  have hPQ : exponentOf ell w p≤ exponentOf ell w q := hlo q hq
  have d : 2*(D:Int)=Q-P := by dsimp [D,P,Q]; omega
  have bp : 36*P^2≤ capacity := hc p hp
  have bq : 36*Q^2≤ capacity := hc q hq
  have nz : 0≤ 36*(Q+P)^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg _)
  have pair : 4*(36*(D:Int)^2)=2*(36*Q^2)+2*(36*P^2)-36*(Q+P)^2 := by
    have ed : (2*(D:Int))^2=(Q-P)^2 := congrArg (fun k : Int => k^2) d
    grind only
  refine ⟨exponentOf ell w p,D,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  exact ⟨hlo v hv,by have h := hhi v hv; dsimp [D]; omega⟩

section FieldExpansion

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundIntCast0 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

def monomialValue (U alpha : F) (t : MinorTerm) : F := (t.coeff:F)*U^t.uexp*alpha^t.aexp

theorem value_combine (U alpha : F) (a b : MinorTerm) :
    monomialValue U alpha (combineTerms a b)=monomialValue U alpha a*monomialValue U alpha b := by
  simp only [monomialValue,combineTerms,Lean.Grind.Ring.intCast_mul,Lean.Grind.Semiring.pow_add]
  grind only

theorem value_product (U alpha : F) (l : List MinorTerm) :
    monomialValue U alpha (productTerm l)=(l.map (monomialValue U alpha)).prod := by
  induction l with
  | nil => simp only [monomialValue,productTerm,List.map_nil,List.prod_nil,Lean.Grind.Ring.intCast_one,
      Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]
  | cons t ts ih =>
    change monomialValue U alpha (combineTerms t (productTerm ts)) =
      monomialValue U alpha t*(ts.map (monomialValue U alpha)).prod
    rw [value_combine,ih]

theorem permutation_monomial_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (p : SignedPermutation n) :
    monomialValue U alpha (permutationTerm coef ell r w p) =
      (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod := by
  unfold permutationTerm
  rw [value_combine,value_product]
  simp only [monomialValue,entryTerm,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one,List.map_map,Function.comp_def]

theorem signed_permutation_sum_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (ps : List (SignedPermutation n)) :
    ((ps.map (permutationTerm coef ell r w)).map (monomialValue U alpha)).sum =
      (ps.map (fun p => (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod)).sum := by
  simp only [List.map_map,Function.comp_def,permutation_monomial_value]

end FieldExpansion

end CubicPermutationWindow

namespace CubicCapacity

def island {A : Type} (xs : List A) (f : A → Int) : Int := (xs.map f).sum

theorem island_const (xs : List α) (c : Int) : island xs (fun _=>c)=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [island]
  | cons a xs ih =>
    change c+island xs (fun _=>c)=(xs.length+1:Int)*c
    rw [ih]
    grind only

theorem island_lin (xs : List α) (f g : α → Int) (a b : Int) :
    island xs (fun x => a*f x+b*g x)=a*island xs f+b*island xs g := by
  induction xs with
  | nil => simp [island]
  | cons t xs ih =>
    change a*f t+b*g t+island xs (fun x=>a*f x+b*g x) =
      a*(f t+island xs f)+b*(g t+island xs g)
    rw [ih]
    grind only

theorem island_nonnegative (xs : List α) (f : α→ Int) (hf : ∀ a,0≤ f a) :
    0≤ island xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.add_nonneg (hf a) ih

theorem island_perm (f : α → Int) {xs ys : List α} (h : xs.Perm ys) :
    island xs f=island ys f := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (fun v : Int => f a+v) ih
  | swap a b l => simp only [island,List.map_cons,List.sum_cons]; grind only
  | trans a b ihA ihB => exact ihA.trans ihB

theorem island_le_subset [BEq α] [LawfulBEq α] (f : α → Int) (hf : ∀ a,0≤ f a)
    (xs ys : List α) (nd : xs.Nodup) (hs : xs ⊆ ys) : island xs f≤ island ys f := by
  induction xs generalizing ys with
  | nil => exact island_nonnegative ys f hf
  | cons a xs ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    have ma : a∈ ys := hs List.mem_cons_self
    have rest : xs ⊆ ys.erase a := by
      intro x hx
      have ne : x≠ a := fun e => na (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem a hx))
    have ep := island_perm f (List.perm_cons_erase ma)
    change island ys f=f a+island (ys.erase a) f at ep
    change f a+island xs f≤ island ys f
    rw [ep]
    exact Int.add_le_add_left (ih _ nt rest) _

def xa (l : List (Int×Int)) : Int := island l (fun a => a.1^2)
def ya (l : List (Int×Int)) : Int := island l (fun a => a.2^2)
def dab (l : List (Int×Int)) : Int := island l (fun a => a.1*a.2)

def crossSquare (a b : Int×Int) : Int := (a.1*b.2-a.2*b.1)^2
def gramList : List (Int×Int) → Int
  | [] => 0
  | a::as => island as (crossSquare a)+gramList as

theorem crossSquare_sum_expanded (a : Int×Int) (xs : List (Int×Int)) :
    island xs (crossSquare a)=a.1^2*ya xs+a.2^2*xa xs-2*a.1*a.2*dab xs := by
  induction xs with
  | nil => simp [island,ya,xa,dab]
  | cons t ts ih =>
    unfold ya xa dab at ih
    unfold ya xa dab
    change crossSquare a t+island ts (crossSquare a)=
      a.1^2*(t.2^2+island ts (fun k=>k.2^2))+
      a.2^2*(t.1^2+island ts (fun k=>k.1^2))-
      2*a.1*a.2*(t.1*t.2+island ts (fun k=>k.1*k.2))
    rw [ih]
    unfold crossSquare
    grind only

theorem gramList_eq (xs : List (Int×Int)) :
    gramList xs=xa xs*ya xs-(dab xs)^2 := by
  induction xs with
  | nil => simp [gramList,xa,ya,dab,island]
  | cons a as ih =>
    rw [gramList,crossSquare_sum_expanded,ih]
    change a.1^2*ya as+a.2^2*xa as-2*a.1*a.2*dab as+(xa as*ya as-(dab as)^2)=
      (a.1^2+xa as)*(a.2^2+ya as)-(a.1*a.2+dab as)^2
    grind only

theorem gramList_nonnegative (xs : List (Int×Int)) : 0≤ gramList xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    exact Int.add_nonneg (island_nonnegative _ _ (fun b => Int.sq_nonneg _)) ih

theorem cauchy_int (xs : List (Int×Int)) : (dab xs)^2≤ xa xs*ya xs := by
  have e := gramList_nonnegative xs
  rw [gramList_eq] at e
  omega

def cY (c : Int) (z : Int×Int) : Int×Int := (z.1,2*z.2-c)
def sumX (xs : List (Int×Int)) : Int := island xs Prod.fst

theorem centerY_dot (xs : List (Int×Int)) (c : Int) :
    dab (xs.map (cY c))=2*dab xs-c*sumX xs := by
  induction xs with
  | nil => simp [dab,sumX,island]
  | cons a as ih =>
    change a.1*(2*a.2-c)+dab (as.map (cY c))=
      2*(a.1*a.2+dab as)-c*(a.1+sumX as)
    rw [ih]
    grind only

theorem centerY_x (xs : List (Int×Int)) (c : Int) : xa (xs.map (cY c))=xa xs := by
  simp only [xa,island,List.map_map,Function.comp_def,cY]

theorem centered_capacity_exact (xs : List (Int×Int)) (c rowVal colVal : Int)
    (h0 : sumX xs=0) (hx : 3*xa xs=rowVal) (hy : 3*ya (xs.map (cY c))≤ colVal) :
    36*(dab xs)^2≤ rowVal*colVal := by
  have square := cauchy_int (xs.map (cY c))
  rw [centerY_dot,h0,Int.mul_zero,Int.sub_zero,centerY_x] at square
  have hs : 4*(dab xs)^2≤ xa xs*ya (xs.map (cY c)) := by
    have p : (2*dab xs)^2=4*(dab xs)^2 := by grind only
    exact p ▸ square
  have hb := Int.mul_le_mul_of_nonneg_left hs (by decide : 0≤ (9:Int))
  have nonx : 0≤ xa xs := island_nonnegative xs _ (fun a=>Int.sq_nonneg _)
  have hcol := Int.mul_le_mul_of_nonneg_left hy (Int.mul_nonneg (by decide : 0≤ (3:Int)) nonx)
  have eq : 9*(xa xs*ya (xs.map (cY c)))=(3*xa xs)*(3*ya (xs.map (cY c))) := by grind only
  rw [eq] at hb
  rw [hx] at hb hcol
  have k : 9*(4*(dab xs)^2)=36*(dab xs)^2 := by grind only
  rw [k] at hb
  exact Int.le_trans hb hcol

def cent (n i : Nat) : Int := 2*(i:Int)-(n:Int)+1
def sumCent (n : Nat) : Int := island (List.range n) (cent n)
def sumCentSq (n : Nat) : Int := island (List.range n) (fun i=>cent n i^2)

theorem cent_succ (n i : Nat) : cent (n+1) i=cent n i-1 := by
  unfold cent
  simp only [Int.natCast_add,Int.cast_ofNat_Int]
  omega

theorem cent_end (n : Nat) : cent (n+1) n=(n:Int) := by
  unfold cent
  simp only [Int.natCast_add,Int.cast_ofNat_Int]
  omega

theorem centered_sum_and_sq (n : Nat) :
    sumCent n=0 ∧ 3*sumCentSq n=(n:Int)*((n:Int)^2-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : sumCent (n+1)=sumCent n := by
      unfold sumCent island
      rw [List.range_succ,List.map_append,List.sum_append_int]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,cent_end]
      have f : (cent (n+1) : Nat→ Int) = (fun i:Nat=>1*(cent n i)+(-1)*1) := by
        funext i
        rw [cent_succ]
        grind only
      rw [f]
      change island (List.range n) (fun i : Nat => 1*cent n i+(-1)*1)+(n:Int)=
        island (List.range n) (cent n)
      rw [island_lin,island_const,List.length_range]
      grind only
    have h2 : sumCentSq (n+1)=sumCentSq n-2*sumCent n+(n:Int)+(n:Int)^2 := by
      unfold sumCentSq sumCent island
      rw [List.range_succ,List.map_append,List.sum_append_int]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,cent_end]
      have f : (fun i : Nat=>cent (n+1) i^2) =
          (fun i:Nat=>1*(1*cent n i^2+(-2)*cent n i)+1*1) := by
        funext i
        rw [cent_succ]
        grind only
      rw [f]
      change island (List.range n) (fun i : Nat => 1*(1*cent n i^2+(-2)*cent n i)+1*1)+(n:Int)^2=
        island (List.range n) (fun i=>cent n i^2)-2*island (List.range n) (cent n)+(n:Int)+(n:Int)^2
      rw [island_lin,island_lin,island_const,List.length_range]
      grind only
    refine ⟨h1.trans ih.1,?_⟩
    rw [h2,ih.1,Int.natCast_add]
    have e := ih.2
    grind only

def rect (R S : Nat) : List (Nat×Nat) :=
  (List.range R).flatMap (fun i => (List.range S).map (fun j=>(i,j)))

def columnSq (S : Nat) (c : Nat×Nat) : Int := (cent S c.2)^2

theorem rect_sum_column_sq (R S : Nat) :
    island (rect R S) (columnSq S)=(R:Int)*sumCentSq S := by
  have aux (l : List Nat) :
      island (l.flatMap (fun i => (List.range S).map (fun j => (i,j)))) (columnSq S)=
        (l.length:Int)*sumCentSq S := by
    induction l with
    | nil => simp [island]
    | cons i l ih =>
      unfold island at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append_int,ih]
      simp only [List.map_map,Function.comp_def,columnSq,List.length_cons,Int.natCast_add]
      change sumCentSq S+(l.length:Int)*sumCentSq S=((l.length+1:Int)*sumCentSq S)
      grind only
  simpa only [rect,List.length_range] using aux (List.range R)

theorem selected_column_square_bound (R S : Nat) (cols : List (Nat×Nat))
    (nd : cols.Nodup) (hc : cols ⊆ rect R S) :
    3*island cols (columnSq S)≤ (R:Int)*(S:Int)*((S:Int)^2-1) := by
  have le := island_le_subset (columnSq S) (fun c=>Int.sq_nonneg _) cols (rect R S) nd hc
  rw [rect_sum_column_sq] at le
  have e := (centered_sum_and_sq S).2
  have k := Int.mul_le_mul_of_nonneg_left le (by decide : 0≤ (3:Int))
  have rhs : 3*((R:Int)*sumCentSq S)=(R:Int)*(S:Int)*((S:Int)^2-1) := by
    calc
      _ = (R:Int)*(3*sumCentSq S) := by grind only
      _ = (R:Int)*((S:Int)*((S:Int)^2-1)) := congrArg (fun k:Int=>(R:Int)*k) e
      _ = _ := by grind only
  rw [rhs] at k
  exact k

end CubicCapacity

namespace CubicLaurentWindow

open CubicPermutationWindow CubicCapacity

theorem rect_sum_second (R S : Nat) (f : Nat → Int) :
    island (rect R S) (fun p=>f p.2)=(R:Int)*island (List.range S) f := by
  have aux (xs : List Nat) :
      island (xs.flatMap (fun r => (List.range S).map (fun w=>(r,w)))) (fun p=>f p.2)=
        (xs.length:Int)*island (List.range S) f := by
    induction xs with
    | nil => simp [island]
    | cons x xs ih =>
      unfold island at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append_int,ih]
      simp only [List.map_map,Function.comp_def,List.length_cons,Int.natCast_add]
      grind only
  simpa only [rect,List.length_range] using aux (List.range R)

def rowPairs {n : Nat} (k ell : Fin n → Nat) : List (Nat×Nat) :=
  (List.finRange n).map (fun j => (k j,ell j))

def colPairs {n : Nat} (r w : Fin n → Nat) : List (Nat×Nat) :=
  (List.finRange n).map (fun j => (r j,w j))

def weightPairs {n : Nat} (L : Nat) (ell w : Fin n → Nat) (p : SignedPermutation n) :
    List (Int×Int) :=
  (List.finRange n).map (fun i => (cent L (ell i),(w (p.fn i):Int)))

def rowVal (K L : Nat) : Int := (K:Int)*(L:Int)*((L:Int)^2-1)
def colVal (R S : Nat) : Int := (R:Int)*(S:Int)*((S:Int)^2-1)

theorem weightPairs_dot {n : Nat} (L : Nat) (ell w : Fin n → Nat) (p : SignedPermutation n) :
    dab (weightPairs L ell w p)=doubledCenter L ell w p := by
  simp only [dab,weightPairs,doubledCenter,island,List.map_map,Function.comp_def,cent]

theorem weightPairs_row_zero {n K L : Nat} (k ell w : Fin n → Nat) (p : SignedPermutation n)
    (h : (rowPairs k ell).Perm (rect K L)) : sumX (weightPairs L ell w p)=0 := by
  have e : sumX (weightPairs L ell w p)=island (rowPairs k ell) (fun a=>cent L a.2) := by
    simp only [sumX,weightPairs,rowPairs,island,List.map_map,Function.comp_def]
  rw [e,island_perm _ h,rect_sum_second]
  change (K:Int)*sumCent L=0
  rw [(centered_sum_and_sq L).1,Int.mul_zero]

theorem weightPairs_row_sq {n K L : Nat} (k ell w : Fin n → Nat) (p : SignedPermutation n)
    (h : (rowPairs k ell).Perm (rect K L)) : 3*xa (weightPairs L ell w p)=rowVal K L := by
  have e : xa (weightPairs L ell w p)=island (rowPairs k ell) (columnSq L) := by
    simp only [xa,weightPairs,rowPairs,columnSq,island,List.map_map,Function.comp_def]
  rw [e,island_perm _ h,rect_sum_column_sq]
  calc
    _ = (K:Int)*(3*sumCentSq L) := by grind only
    _ = (K:Int)*((L:Int)*((L:Int)^2-1)) :=
      congrArg (fun a : Int=>(K:Int)*a) (centered_sum_and_sq L).2
    _ = _ := by unfold rowVal; grind only

theorem weightPairs_col_eq {n L S : Nat} (ell r w : Fin n → Nat) (p : SignedPermutation n) :
    ya ((weightPairs L ell w p).map (cY ((S:Int)-1)))=island (colPairs r w) (columnSq S) := by
  have e :
      ya ((weightPairs L ell w p).map (cY ((S:Int)-1))) =
        ((List.finRange n).map (fun i => columnSq S (r (p.fn i),w (p.fn i)))).sum := by
    unfold ya weightPairs island cY columnSq cent
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have e : 2*(w (p.fn i):Int)-((S:Int)-1)=2*(w (p.fn i):Int)-(S:Int)+1 := by omega
    rw [e]
  rw [e,int_sum_fin_perm (fun i : Fin n => columnSq S (r i,w i)) p]
  simp only [colPairs,island,List.map_map,Function.comp_def]

theorem exact_laurent_centered_capacity {n K L R S : Nat} (k ell r w : Fin n → Nat)
    (p : SignedPermutation n) (hr : (rowPairs k ell).Perm (rect K L))
    (hcN : (colPairs r w).Nodup) (hcR : colPairs r w ⊆ rect R S) :
    36*(doubledCenter L ell w p)^2≤ rowVal K L*colVal R S := by
  have hY : 3*ya ((weightPairs L ell w p).map (cY ((S:Int)-1)))≤ colVal R S := by
    rw [weightPairs_col_eq ell r w p]
    exact selected_column_square_bound R S _ hcN hcR
  rw [←weightPairs_dot]
  exact centered_capacity_exact _ _ _ _ (weightPairs_row_zero k ell w p hr)
    (weightPairs_row_sq k ell w p hr) hY

theorem exact_laurent_monomial_window {n K L R S : Nat} (coef : Fin n → Fin n → Int)
    (k ell r w : Fin n → Nat) (perms : List (SignedPermutation n)) (hn : perms≠[])
    (hr : (rowPairs k ell).Perm (rect K L))
    (hcN : (colPairs r w).Nodup) (hcR : colPairs r w ⊆ rect R S) :
    ∃ nmin D : Nat, 36*(D:Int)^2≤ rowVal K L*colVal R S ∧
      ∀ t∈ perms.map (permutationTerm coef ell r w), nmin≤ t.aexp ∧ t.aexp≤ nmin+D :=
  permutation_exponent_squared_window coef L _ ell r w perms hn
    (fun p _ => exact_laurent_centered_capacity k ell r w p hr hcN hcR)

section IntegerCapacityRatio

theorem square_ge_one_of_pos (v : Int) (hp : 0< v) : 0≤ v^2-1 := by
  have h1 : 0≤ v-1 := by omega
  have h2 : 0≤ v+1 := by omega
  have z := Int.mul_nonneg h1 h2
  have e : (v-1)*(v+1)=v^2-1 := by grind only
  exact e ▸ z

theorem capacity_ratio_bound (D N L R S A B : Int)
    (hD : 0≤ D) (hN : 0< N) (hL : 0< L) (hR : 0< R) (hS : 0< S) (hA : 0< A) (hB : 0< B)
    (hC : 36*D^2≤ N*(L^2-1)*R*S*(S^2-1))
    (hratio : B^2*(R*S)< 36*A^2*N) :
    B*D< A*N*L*S := by
  have hs0 := square_ge_one_of_pos S hS
  have c1 : (L^2-1)*(S^2-1)≤ L^2*(S^2-1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hs0
  have c2 : L^2*(S^2-1)≤ L^2*S^2 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.sq_nonneg _)
  have c3 := Int.mul_le_mul_of_nonneg_left (Int.le_trans c1 c2)
    (Int.le_of_lt (Int.mul_pos hN (Int.mul_pos hR hS)))
  let T := N*L^2*S^2
  have cc : 36*D^2≤ (R*S)*T := by
    calc
      _ ≤ N*(L^2-1)*R*S*(S^2-1) := hC
      _ = (N*(R*S))*((L^2-1)*(S^2-1)) := by grind only
      _ ≤ (N*(R*S))*(L^2*S^2) := c3
      _ = _ := by dsimp [T]; grind only
  have Tpos : 0< T := by
    have e : T=N*(L*L)*(S*S) := by dsimp [T]; grind only
    rw [e]
    exact Int.mul_pos (Int.mul_pos hN (Int.mul_pos hL hL)) (Int.mul_pos hS hS)
  have bound : 36*(B*D)^2 < 36*(A*N*L*S)^2 := by
    calc
      _ = B^2*(36*D^2) := by grind only
      _ ≤ B^2*((R*S)*T) := Int.mul_le_mul_of_nonneg_left cc (Int.sq_nonneg _)
      _ = (B^2*(R*S))*T := by grind only
      _ < (36*A^2*N)*T := Int.mul_lt_mul_of_pos_right hratio Tpos
      _ = _ := by dsimp [T]; grind only
  by_cases done : B*D< A*N*L*S
  · exact done
  · have rev : A*N*L*S≤ B*D := by omega
    have an : 0≤ A*N*L*S := Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hA hN) hL) hS)
    have bn : 0≤ B*D := Int.mul_nonneg (Int.le_of_lt hB) hD
    have mul1 := Int.mul_le_mul_of_nonneg_right rev an
    have mul2 := Int.mul_le_mul_of_nonneg_left rev bn
    have z : (A*N*L*S)^2≤ (B*D)^2 := by
      have el : (A*N*L*S)^2=(A*N*L*S)*(A*N*L*S) := by grind only
      have er : (B*D)^2=(B*D)*(B*D) := by grind only
      rw [el,er]
      exact Int.le_trans mul1 mul2
    have bad := Int.mul_le_mul_of_nonneg_left z (by decide : 0≤ (36:Int))
    omega

end IntegerCapacityRatio

theorem exact_laurent_window_ratio {n K L R S : Nat}
    (coef : Fin n → Fin n → Int) (A B : Int) (k ell r w : Fin n → Nat)
    (perms : List (SignedPermutation n)) (hne : perms≠[])
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S) (hA : 0< A) (hB : 0< B)
    (shape : B^2*((R:Int)*(S:Int))< 36*A^2*((K:Int)*(L:Int)))
    (hr : (rowPairs k ell).Perm (rect K L))
    (hcN : (colPairs r w).Nodup) (hcR : colPairs r w ⊆ rect R S) :
    ∃ nmin D : Nat, B*(D:Int) < A*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      ∀ t∈ perms.map (permutationTerm coef ell r w), nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
  obtain ⟨nmin,D,hD,hs⟩ := exact_laurent_monomial_window coef k ell r w perms hne hr hcN hcR
  refine ⟨nmin,D,?_,hs⟩
  apply capacity_ratio_bound _ _ _ (R:Int) _ _ _ (by omega)
    (Int.mul_pos (by omega) (by omega)) (by omega) (by omega) (by omega) hA hB _ shape
  have q : rowVal K L*colVal R S =
      ((K:Int)*(L:Int))*((L:Int)^2-1)*(R:Int)*(S:Int)*((S:Int)^2-1) := by
    unfold rowVal colVal
    grind only
  rw [←q]
  exact hD

theorem rect_member (a b R S : Nat) :
    (a,b)∈ rect R S ↔ a< R ∧ b< S := by
  constructor
  · intro h
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,e⟩ := List.mem_map.mp hp
    have er : r=a := congrArg Prod.fst e
    have ew : w=b := congrArg Prod.snd e
    exact ⟨er ▸ List.mem_range.mp hr,ew ▸ List.mem_range.mp hw⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,
      List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩

theorem rect_nodup (R S : Nat) : (rect R S).Nodup := by
  have aux (xs : List Nat) (h : xs.Nodup) :
      (xs.flatMap (fun r => (List.range S).map (fun w=>(r,w)))).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih nt,?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
          (fun he eq => he (congrArg Prod.snd eq))
      · intro p hp q hq e
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
        obtain ⟨b,hb,hbq⟩ := List.mem_flatMap.mp hq
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hbq
        have ae : a=b := congrArg Prod.fst e
        exact na (ae.symm ▸ hb)
  exact aux (List.range R) List.nodup_range

theorem rect_length (R S : Nat) : (rect R S).length=R*S := by
  unfold rect
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_range]
  have a (xs : List Nat) : (xs.map (fun _=>S)).sum=xs.length*S := by
    induction xs with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
      exact Nat.add_comm _ _
  simpa only [List.length_range] using a (List.range R)

theorem pair_list_nodup {n : Nat} (r w : Fin n → Nat)
    (hinj : Function.Injective (fun i=>(r i,w i))) : (colPairs r w).Nodup := by
  unfold colPairs
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
    (fun hn eq => hn (hinj eq))

theorem pair_list_subset_rect {n : Nat} (r w : Fin n → Nat) (R S : Nat)
    (hr : ∀ i,r i< R) (hw : ∀ i,w i< S) : colPairs r w ⊆ rect R S := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact (rect_member _ _ _ _).mpr ⟨hr j,hw j⟩

theorem row_full_rect {n K L : Nat} (k ell : Fin n → Nat)
    (hn : n=K*L) (hinj : Function.Injective (fun i=>(k i,ell i)))
    (hk : ∀ i,k i< K) (he : ∀ i,ell i< L) : (rowPairs k ell).Perm (rect K L) := by
  let xs := rowPairs k ell
  let ys := rect K L
  have xnd : xs.Nodup := pair_list_nodup k ell hinj
  have ynd : ys.Nodup := rect_nodup K L
  have xsSub : xs ⊆ ys := pair_list_subset_rect k ell K L hk he
  have lenE : xs.length=ys.length := by
    simpa only [xs,ys,rowPairs,List.length_map,List.length_finRange,rect_length] using hn
  apply (List.perm_ext_iff_of_nodup xnd ynd).mpr
  intro a
  refine ⟨fun h => xsSub h,?_⟩
  intro ha
  by_cases e : a∈ xs
  · exact e
  · have nd : (a::xs).Nodup := List.nodup_cons.mpr ⟨e,xnd⟩
    have su : (a::xs) ⊆ ys := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact xsSub hb
    have bad := nd.length_le_of_subset su
    simp only [List.length_cons] at bad
    omega

theorem canonical_laurent_exponent_window (K L R S : Nat)
    (coef : Fin (K*L) → Fin (K*L) → Int) (A B : Int)
    (cols : Fin (K*L) → Fin R × Fin S) (hc : Function.Injective cols)
    (perms : List (SignedPermutation (K*L))) (hne : perms≠[])
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S) (hA : 0< A) (hB : 0< B)
    (shape : B^2*((R:Int)*(S:Int))< 36*A^2*((K:Int)*(L:Int))) :
    let ell := fun i : Fin (K*L) => i.val%L
    let r := fun i : Fin (K*L) => (cols i).1.val
    let w := fun i : Fin (K*L) => (cols i).2.val
    ∃ nmin D : Nat, B*(D:Int) < A*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      ∀ t∈ perms.map (permutationTerm coef ell r w), nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
  let k := fun i : Fin (K*L) => i.val/L
  let ell := fun i : Fin (K*L) => i.val%L
  let r := fun i : Fin (K*L) => (cols i).1.val
  let w := fun i : Fin (K*L) => (cols i).2.val
  have ri : Function.Injective (fun i=>(k i,ell i)) := by
    intro i j e
    have d := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    have ii := Nat.mod_add_div i.val L
    have jj := Nat.mod_add_div j.val L
    change i.val/L=j.val/L at d
    change i.val%L=j.val%L at m
    rw [d,m,jj] at ii
    exact Fin.ext ii.symm
  have ci : Function.Injective (fun i=>(r i,w i)) := by
    intro i j e
    exact hc (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
  have rows := row_full_rect k ell rfl ri
    (fun i => (Nat.div_lt_iff_lt_mul hL).mpr i.isLt) (fun i => Nat.mod_lt _ hL)
  have cn := pair_list_nodup r w ci
  have cs := pair_list_subset_rect r w R S (fun i=>(cols i).1.isLt) (fun i=>(cols i).2.isLt)
  exact exact_laurent_window_ratio coef A B k ell r w perms hne hK hL hR hS hA hB shape rows cn cs

end CubicLaurentWindow

namespace CubicCompletePermutations

def enumerate {A : Type} : List A→ List (List A)
  | [] => [[]]
  | a::xs => (enumerate xs).flatMap fun t=>(List.range (t.length+1)).map fun i=>t.insertIdx i a

theorem insertIdx_at_append {A : Type} (a : A) (s t : List A) :
    (s++t).insertIdx s.length a=s++a::t := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.cons_append,List.length_cons,List.insertIdx_succ_cons,ih]

theorem enum_mem_perm {A : Type} (xs ys : List A) : ys∈ enumerate xs ↔ ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp [enumerate]
  | cons a xs ih =>
    constructor
    · intro h
      obtain ⟨t,ht,r⟩ := List.mem_flatMap.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp r
      exact (List.perm_insertIdx a t (Nat.le_of_lt_succ (List.mem_range.mp hj))).trans
        (List.Perm.cons a ((ih t).mp ht))
    · intro hp
      have am : a∈ ys := hp.mem_iff.mpr List.mem_cons_self
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp am
      have p0 : (s++a::t).Perm (a::(s++t)) := List.perm_middle
      have pt := (p0.symm.trans hp).cons_inv
      apply List.mem_flatMap.mpr
      refine ⟨s++t,(ih _).mpr pt,List.mem_map.mpr ⟨s.length,?_,insertIdx_at_append a s t⟩⟩
      exact List.mem_range.mpr (by simp [List.length_append] <;> omega)

theorem insertIdx_unique_of_missing {A : Type} (a : A) (xs ys : List A) (i j : Nat)
    (ix : i≤ xs.length) (jy : j≤ ys.length) (hx : a∉ xs) (hy : a∉ ys)
    (eq : xs.insertIdx i a=ys.insertIdx j a) :
    i=j ∧ xs=ys := by
  have e0 : (xs.insertIdx i a)[i]? = some a := by rw [List.getElem?_insertIdx_self,if_pos ix]
  have e1 : (ys.insertIdx j a)[j]? = some a := by rw [List.getElem?_insertIdx_self,if_pos jy]
  have s : i=j := by
    apply Nat.le_antisymm
    · by_cases le : i≤ j
      · exact le
      · have lt : j< i := Nat.lt_of_not_ge le
        rw [←eq,List.getElem?_insertIdx_of_lt lt] at e1
        exact False.elim (hx (List.mem_of_getElem? e1))
    · by_cases le : j≤ i
      · exact le
      · have lt : i< j := Nat.lt_of_not_ge le
        rw [eq,List.getElem?_insertIdx_of_lt lt] at e0
        exact False.elim (hy (List.mem_of_getElem? e0))
  subst j
  have z := congrArg (fun l:List A=>l.eraseIdx i) eq
  simpa only [List.eraseIdx_insertIdx_self] using And.intro (rfl : i=i) z

theorem enum_nodup {A : Type} (xs : List A) (hn : xs.Nodup) : (enumerate xs).Nodup := by
  induction xs with
  | nil => simp [enumerate]
  | cons a xs ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp hn
    have aux (ls : List (List A)) (nd : ls.Nodup) (hs : ls ⊆ enumerate xs) :
        (ls.flatMap fun t=>(List.range (t.length+1)).map (fun j=>t.insertIdx j a)).Nodup := by
      induction ls with
      | nil => exact List.nodup_nil
      | cons t ts it =>
        obtain ⟨no,nT⟩ := List.nodup_cons.mp nd
        have ant : a∉ t := fun m=>na (((enum_mem_perm xs t).mp (hs List.mem_cons_self)).mem_iff.mp m)
        have htail : ts ⊆ enumerate xs := by
          intro z hz; exact hs (List.mem_cons_of_mem t hz)
        rw [List.flatMap_cons,List.nodup_append]
        refine ⟨?_,it nT htail,?_⟩
        · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
          refine List.Pairwise.imp_of_mem (fun {i j} ei ej en ee=>en ?_)
            (List.nodup_iff_pairwise_ne.mp List.nodup_range)
          exact (insertIdx_unique_of_missing a t t i j
            (Nat.le_of_lt_succ (List.mem_range.mp ei)) (Nat.le_of_lt_succ (List.mem_range.mp ej)) ant ant ee).1
        · intro u hu v hv eq
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
          obtain ⟨r,hr,rv⟩ := List.mem_flatMap.mp hv
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp rv
          have ar : a∉ r := fun h=>na (((enum_mem_perm xs r).mp (htail hr)).mem_iff.mp h)
          have eqr := (insertIdx_unique_of_missing a t r i j
            (Nat.le_of_lt_succ (List.mem_range.mp hi)) (Nat.le_of_lt_succ (List.mem_range.mp hj)) ant ar eq).2
          exact no (eqr.symm ▸ hr)
    exact aux _ (ih nt) (fun {_} h=>h)

def inversions {n : Nat} : List (Fin n)→ Nat
  | [] => 0
  | i::is => (is.filter (fun j=>decide (j.val< i.val))).length+inversions is

def enumPermLists (n : Nat) : List (List (Fin n)) := enumerate (List.finRange n)

theorem enum_perm_len {n : Nat} (xs : List (Fin n)) (h : xs∈ enumPermLists n) :
    xs.length=n := by
  have p := (enum_mem_perm (List.finRange n) xs).mp h
  simpa only [List.length_finRange] using p.length_eq

def listPermutation {n : Nat} (xs : List (Fin n)) (h : xs∈ enumPermLists n) :
    CubicPermutationWindow.SignedPermutation n where
  fn := fun i => xs[i.val]'(by rw [enum_perm_len xs h]; exact i.isLt)
  inj := by
    intro i j e
    have p := (enum_mem_perm (List.finRange n) xs).mp h
    have nd := p.symm.nodup (List.nodup_finRange n)
    have il : i.val< xs.length := by rw [p.length_eq,List.length_finRange]; exact i.isLt
    have jl : j.val< xs.length := by rw [p.length_eq,List.length_finRange]; exact j.isLt
    apply Fin.ext
    apply (List.getElem?_inj il nd).mp
    rw [List.getElem?_eq_getElem il,List.getElem?_eq_getElem jl]
    exact congrArg some e
  surj := by
    intro i
    have p := (enum_mem_perm (List.finRange n) xs).mp h
    have m : i∈ xs := p.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨j,jl,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨⟨j,by rwa [enum_perm_len xs h] at jl⟩,rfl⟩
  sign := (-1:Int)^(inversions xs)

def completePerms (n : Nat) : List (CubicPermutationWindow.SignedPermutation n) :=
  (enumPermLists n).attach.map (fun x=>listPermutation x.val x.property)

theorem complete_perms_contains {n : Nat} (f : Fin n→ Fin n) (hi : Function.Injective f)
    (hs : Function.Surjective f) :
    ∃ p∈ completePerms n,p.fn=f := by
  let xs := (List.finRange n).map f
  have h : xs∈ enumPermLists n := (enum_mem_perm _ _).mpr (CubicPermutationWindow.finRange_perm ⟨f,hi,hs,1⟩)
  refine ⟨listPermutation xs h,List.mem_map.mpr ⟨⟨xs,h⟩,List.mem_attach _ _,rfl⟩,?_⟩
  funext i
  simp only [listPermutation,xs,List.getElem_map,List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

theorem complete_perms_nonempty (n : Nat) : completePerms n≠[] := by
  obtain ⟨p,m,_⟩ := complete_perms_contains (fun i : Fin n=>i) (fun _ _ z=>z) (fun x=>⟨x,rfl⟩)
  intro z
  rw [z] at m
  exact List.not_mem_nil m

theorem list_permutation_fns_injective {n : Nat} (x y : List (Fin n))
    (hx : x∈ enumPermLists n) (hy : y∈ enumPermLists n)
    (e : (listPermutation x hx).fn=(listPermutation y hy).fn) : x=y := by
  have lx := enum_perm_len x hx
  have ly := enum_perm_len y hy
  apply List.ext_getElem
  · omega
  · intro i il ir
    let j : Fin n := ⟨i,by omega⟩
    exact congrFun e j

theorem complete_perms_no_repeated_functions (n : Nat) :
    (completePerms n).Pairwise (fun p q=>p.fn≠ q.fn) := by
  unfold completePerms
  rw [List.map_attach_eq_pmap,List.pairwise_pmap]
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  exact (List.nodup_iff_pairwise_ne.mp nd).imp
    (fun h hx hy eq=>h (list_permutation_fns_injective _ _ hx hy eq))

def wordSign {n : Nat} (xs : List (Fin n)) : Int := (-1:Int)^inversions xs

theorem inv_head_swap_delta {n : Nat} (a b : Fin n) (t : List (Fin n))
    (h : a.val< b.val) : inversions (b::a::t)=inversions (a::b::t)+1 := by
  have nh : ¬b.val< a.val := by omega
  simp only [inversions, List.filter_cons, h, nh, decide_true, decide_false,
    Bool.false_eq_true, if_true, if_false, List.length_cons] <;> omega

theorem sign_head_swap {n : Nat} (a b : Fin n) (t : List (Fin n)) (h : a≠ b) :
    wordSign (a::b::t)= -wordSign (b::a::t) := by
  have ht : a.val≠ b.val := fun he=>h (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne ht with hx|hy
  · have hh := inv_head_swap_delta a b t hx
    unfold wordSign
    rw [hh,Int.pow_succ,Int.mul_neg,Int.mul_one,Int.neg_neg]
  · have hh := inv_head_swap_delta b a t hy
    unfold wordSign
    rw [hh,Int.pow_succ,Int.mul_neg,Int.mul_one]

theorem sign_prefix_neg {n : Nat} (pre x y : List (Fin n))
    (pm : x.Perm y) (neg : wordSign x= -wordSign y) :
    wordSign (pre++x)= -wordSign (pre++y) := by
  induction pre with
  | nil => exact neg
  | cons a pre ih =>
    have pm' := List.Perm.append_left pre pm
    have c := (pm'.filter (fun z : Fin n=>decide (z.val< a.val))).length_eq
    change wordSign (a::(pre++x))= -wordSign (a::(pre++y))
    simp only [wordSign,inversions,Int.pow_add] at ⊢
    change ((-1:Int)^((pre++x).filter (fun z : Fin n=>decide (z.val< a.val))).length)*
      wordSign (pre++x) =
      -(((-1:Int)^((pre++y).filter (fun z : Fin n=>decide (z.val< a.val))).length)*wordSign (pre++y))
    rw [c,ih,Int.mul_neg]

theorem gap_swap_perm {n : Nat} (a b : Fin n) (m t : List (Fin n)) :
    (a::(m++b::t)).Perm (b::(m++a::t)) := by
  have pb : (m++b::t).Perm (b::(m++t)) := List.perm_middle
  have pa : (m++a::t).Perm (a::(m++t)) := List.perm_middle
  exact (List.Perm.cons a pb).trans ((List.Perm.swap b a _).trans (List.Perm.cons b pa.symm))

theorem sign_gap_swap {n : Nat} (a b : Fin n) (m t : List (Fin n))
    (ab : a≠ b) (am : a∉ m) (bm : b∉ m) :
    wordSign (a::(m++b::t))= -wordSign (b::(m++a::t)) := by
  induction m with
  | nil => exact sign_head_swap a b t ab
  | cons c m ih =>
    have ac : a≠ c := fun z=>am (List.mem_cons.mpr (Or.inl z))
    have bc : b≠ c := fun z=>bm (List.mem_cons.mpr (Or.inl z))
    have s0 := sign_head_swap a c (m++b::t) ac
    have si := ih (fun h=>am (List.mem_cons_of_mem c h)) (fun h=>bm (List.mem_cons_of_mem c h))
    have s1 := sign_prefix_neg [c] (a::(m++b::t)) (b::(m++a::t)) (gap_swap_perm a b m t) si
    have s2 := sign_head_swap c b (m++a::t) bc.symm
    simp only [List.cons_append,List.nil_append] at s1
    change wordSign (a::c::(m++b::t))= -wordSign (b::c::(m++a::t))
    rw [s0,s1,s2]
    simp

theorem sign_any_transposition {n : Nat} (a b : Fin n) (pre m t : List (Fin n))
    (ab : a≠ b) (am : a∉ m) (bm : b∉ m) :
    wordSign (pre++a::(m++b::t))= -wordSign (pre++b::(m++a::t)) :=
  sign_prefix_neg pre _ _ (gap_swap_perm a b m t) (sign_gap_swap a b m t ab am bm)

end CubicCompletePermutations

namespace CubicDeterminantListLaws

open CubicCompletePermutations Lean.Grind
local instance cubicBoundIntCast1 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

def swapIndex (i j k : Nat) : Nat := if k=i then j else if k=j then i else k

def swapWord {n : Nat} (i j : Nat) (xs : List (Fin n)) : List (Fin n) :=
  match xs[i]?,xs[j]? with
  | some a,some b => (xs.set i b).set j a
  | _,_ => xs

theorem swap_word_length {n : Nat} (i j : Nat) (xs : List (Fin n)) :
    (swapWord i j xs).length=xs.length := by
  unfold swapWord
  split <;> simp

theorem swap_word_perm {n : Nat} (i j : Nat) (xs : List (Fin n)) :
    (swapWord i j xs).Perm xs := by
  by_cases hi : i< xs.length
  · by_cases hj : j< xs.length
    · rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
      exact List.set_set_perm hi hj
    · simp [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hj)]
  · simp [swapWord,List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)]

theorem swap_at_lookup {n : Nat} (xs : List (Fin n)) (i j k : Nat)
    (hi : i< xs.length) (hj : j< xs.length) (hne : i≠ j) :
    (swapWord i j xs)[k]?=xs[swapIndex i j k]? := by
  rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  change ((xs.set i xs[j]).set j xs[i])[k]?=xs[swapIndex i j k]?
  by_cases ki : k=i
  · subst k
    rw [List.getElem?_set_ne (Ne.symm hne),List.getElem?_set_self hi]
    simp [swapIndex,List.getElem?_eq_getElem hj]
  · by_cases kj : k=j
    · subst k
      rw [List.getElem?_set_self (by simpa using hj)]
      simp [swapIndex,ki,List.getElem?_eq_getElem hi]
    · rw [List.getElem?_set_ne (Ne.symm kj),List.getElem?_set_ne (Ne.symm ki)]
      simp [swapIndex,ki,kj]

theorem swap_index_twice (i j k : Nat) :
    swapIndex i j (swapIndex i j k)=k := by
  by_cases z : i=j
  · subst j
    by_cases h : k=i <;> simp [swapIndex,h]
  · by_cases ki : k=i
    · simp [swapIndex,ki,Ne.symm z]
    · by_cases kj : k=j
      · simp [swapIndex,kj]
      · simp [swapIndex,ki,kj]

theorem swap_word_cancel {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i< xs.length) (hj : j< xs.length) (hne : i≠ j) :
    swapWord i j (swapWord i j xs)=xs := by
  apply List.ext_getElem?
  intro k
  rw [swap_at_lookup _ _ _ _ (by simpa [swap_word_length] using hi)
    (by simpa [swap_word_length] using hj) hne,
    swap_at_lookup _ _ _ _ hi hj hne,swap_index_twice]

theorem word_split_at_pair {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i< xs.length) (hj : j< xs.length) (ij : i< j) :
    xs=xs.take i++xs[i]::(xs.take j).drop (i+1)++xs[j]::xs.drop (j+1) := by
  simp only [List.getElem_cons_drop,List.append_assoc,List.cons_append]
  rw [←List.drop_append_of_le_length]
  · simp
  · simp; omega

theorem sign_swap_of_increasing_indices {n : Nat} (xs : List (Fin n)) (i j : Nat)
    (hi : i< xs.length) (hj : j< xs.length) (ij : i< j) (nd : xs.Nodup) :
    wordSign (swapWord i j xs)= -wordSign xs := by
  let pre := xs.take i
  let mid := (xs.take j).drop (i+1)
  let tail := xs.drop (j+1)
  let a := xs[i]
  let b := xs[j]
  have de : xs=pre++(a::(mid++b::tail)) := by
    simpa only [List.cons_append,List.append_assoc,pre,mid,tail,a,b] using word_split_at_pair xs i j hi hj ij
  have preLen : pre.length=i := by simp [pre,List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
  have midLen : mid.length=j-(i+1) := by simp [mid,List.length_take,Nat.min_eq_left (Nat.le_of_lt hj)]
  have body : (pre++(b::mid)).length=j := by simp [List.length_append,preLen,midLen]; omega
  have dn : (pre++(a::(mid++b::tail))).Nodup := de ▸ nd
  have bn : (a::(mid++b::tail)).Nodup := (List.nodup_append.mp dn).2.1
  have ss := List.nodup_cons.mp bn
  have am : a∉ mid := fun m=>ss.1 (List.mem_append_left (b::tail) m)
  have bm : b∉ mid := by
    intro m
    exact (List.nodup_append.mp ss.2).2.2 b m b List.mem_cons_self rfl
  have ab : a≠ b := by
    intro z
    apply ss.1
    rw [z]
    exact List.mem_append_right mid List.mem_cons_self
  have seteq : swapWord i j xs=pre++(b::(mid++a::tail)) := by
    rw [swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    change (xs.set i b).set j a=_
    rw [congrArg (fun t : List (Fin n)=>t.set i b) de]
    rw [List.set_append_right (s:=pre) _ _ (by omega),show i-pre.length=0 by omega,List.set_cons_zero]
    have cat : pre++(b::(mid++b::tail))=(pre++(b::mid))++b::tail := by
      simp only [List.append_assoc,List.cons_append]
    rw [cat,List.set_append_right (s:=pre++(b::mid)) _ _ (by rw [body] <;> exact Nat.le_refl _),
      show j-(pre++(b::mid)).length=0 by omega,List.set_cons_zero]
    simp only [List.append_assoc,List.cons_append]
  have s := sign_any_transposition a b pre mid tail ab am bm
  rw [seteq,congrArg wordSign de,s,Int.neg_neg]

theorem swapped_words_preserve_census (n : Nat) (i j : Fin n) (hne : i≠ j) :
    ((enumPermLists n).map (swapWord i.val j.val)).Perm (enumPermLists n) := by
  have ne : i.val≠ j.val := fun e=>hne (Fin.ext e)
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  have swmem : ∀ x∈ enumPermLists n,swapWord i.val j.val x∈ enumPermLists n := by
    intro x hx
    apply (enum_mem_perm _ _).mpr
    exact (swap_word_perm _ _ _).trans ((enum_mem_perm _ _).mp hx)
  have rev : ∀ x∈ enumPermLists n,swapWord i.val j.val (swapWord i.val j.val x)=x := by
    intro x hx
    have len := enum_perm_len x hx
    exact swap_word_cancel x _ _ (by rw [len]; exact i.isLt) (by rw [len]; exact j.isLt) ne
  have sd : ((enumPermLists n).map (swapWord i.val j.val)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb no e=>no (by
      have t := congrArg (swapWord i.val j.val) e
      rwa [rev a ha,rev b hb] at t)) (List.nodup_iff_pairwise_ne.mp nd)
  apply (List.perm_ext_iff_of_nodup sd nd).mpr
  intro x
  constructor
  · intro e
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
    exact swmem y hy
  · intro hx
    exact List.mem_map.mpr ⟨swapWord i.val j.val x,swmem x hx,rev x hx⟩

def flip {n : Nat} (i j k : Fin n) : Fin n := if k=i then j else if k=j then i else k

theorem flip_twice {n : Nat} (i j k : Fin n) : flip i j (flip i j k)=k := by
  by_cases h : i=j
  · subst j
    by_cases ki : k=i <;> simp [flip,ki]
  · by_cases ki : k=i
    · simp [flip,ki,Ne.symm h]
    · by_cases kj : k=j
      · simp [flip,kj]
      · simp [flip,ki,kj]

theorem flip_val {n : Nat} (i j k : Fin n) :
    (flip i j k).val=swapIndex i.val j.val k.val := by
  by_cases ki : k=i
  · simp [flip,swapIndex,ki]
  · by_cases kj : k=j
    · subst k
      have kk : j.val≠ i.val := fun z=>ki (Fin.ext z)
      simp [flip,swapIndex,ki,kk]
    · have kk0 : k.val≠ i.val := fun z=>ki (Fin.ext z)
      have kk1 : k.val≠ j.val := fun z=>kj (Fin.ext z)
      simp [flip,swapIndex,ki,kj,kk0,kk1]

section Algebra

variable {F : Type} [Lean.Grind.Field F]

def rowWordTerm {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n)) : F :=
  (wordSign xs:F)*((List.finRange n).map (fun i=>M i ((xs[i.val]?).getD i))).prod

def listDet {n : Nat} (M : Fin n→ Fin n→ F) : F :=
  ((enumPermLists n).map (rowWordTerm M)).sum

theorem product_perm {J : Type} (f : J→ F) {xs ys : List J} (hp : xs.Perm ys) :
    (xs.map f).prod=(ys.map f).prod := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap x y z => simp only [List.map_cons,List.prod_cons]; grind only
  | trans p q ih jp => exact ih.trans jp

theorem sum_perm {J : Type} (f : J→ F) {xs ys : List J} (hp : xs.Perm ys) :
    (xs.map f).sum=(ys.map f).sum := by
  induction hp with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y z => simp only [List.map_cons,List.sum_cons]; grind only
  | trans p q ih jp => exact ih.trans jp

theorem swap_term_neg {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n))
    (i j : Fin n) (ij : i.val< j.val) (hx : xs∈ enumPermLists n)
    (eq : ∀ t, M i t=M j t) :
    rowWordTerm M (swapWord i.val j.val xs)= -rowWordTerm M xs := by
  have nd := ((enum_mem_perm (List.finRange n) xs).mp hx).symm.nodup (List.nodup_finRange n)
  have l := enum_perm_len xs hx
  have pi : i.val< xs.length := by rw [l]; exact i.isLt
  have pj : j.val< xs.length := by rw [l]; exact j.isLt
  have nk : i.val≠ j.val := Nat.ne_of_lt ij
  have sg := sign_swap_of_increasing_indices xs i.val j.val pi pj ij nd
  have nr : ∀ k t, M k t=M (flip i j k) t := by
    intro k t
    by_cases ki : k=i
    · subst k
      simpa [flip] using eq t
    · by_cases kj : k=j
      · subst k
        simpa [flip,ki] using (eq t).symm
      · simp [flip,ki,kj]
  have sw_inj : Function.Injective (flip i j) := by
    intro a b e
    have z := congrArg (flip i j) e
    simpa only [flip_twice] using z
  have sw_surj : Function.Surjective (flip i j) := fun a=>⟨flip i j a,flip_twice _ _ _⟩
  have pp := product_perm (fun k : Fin n=>M k (xs[k.val]?.getD k))
    (CubicPermutationWindow.finRange_perm ⟨flip i j,sw_inj,sw_surj,1⟩)
  have z : ((List.finRange n).map (fun k=>M k ((swapWord i.val j.val xs)[k.val]?.getD k))).prod =
      ((List.finRange n).map (fun k=>M (flip i j k) (xs[(flip i j k).val]?.getD (flip i j k)))).prod := by
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [swap_at_lookup xs i.val j.val k.val pi pj nk,←flip_val]
    have hh : (flip i j k).val< xs.length := by rw [l]; exact (flip i j k).isLt
    rw [List.getElem?_eq_getElem hh,Option.getD_some,Option.getD_some,nr]
  have pro : ((List.finRange n).map (fun k=>M k ((swapWord i.val j.val xs)[k.val]?.getD k))).prod =
      ((List.finRange n).map (fun k=>M k (xs[k.val]?.getD k))).prod := by
    rw [z]
    simpa only [List.map_map,Function.comp_def] using pp
  rw [rowWordTerm,rowWordTerm,sg,Lean.Grind.Ring.intCast_neg,pro,Lean.Grind.Ring.neg_mul]

theorem sum_negated_words {A : Type} (f : A→ F) (xs : List A) :
    (xs.map (fun x=> -f x)).sum= -(xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil]; grind only
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem canonical_det_equal_row_zero {n : Nat} (M : Fin n→ Fin n→ F) (i j : Fin n)
    (hne : i≠ j) (h2 : (2:F)≠ 0) (eq : ∀ t,M i t=M j t) :
    listDet M=0 := by
  have ne : i.val≠ j.val := fun e=>hne (Fin.ext e)
  suffices step : ∀ a b : Fin n,a.val< b.val → (∀ t,M a t=M b t) → listDet M=0 by
    rcases Nat.lt_or_gt_of_ne ne with z|z
    · exact step i j z eq
    · exact step j i z (fun t=>(eq t).symm)
  intro a b ab h
  have ep := sum_perm (rowWordTerm M) (swapped_words_preserve_census n a b (fun e=>Nat.ne_of_lt ab (congrArg Fin.val e)))
  simp only [List.map_map,Function.comp_def] at ep
  have mp : ((enumPermLists n).map (fun xs=>rowWordTerm M (swapWord a.val b.val xs))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M xs)) := by
    apply List.map_congr_left
    intro xs hx
    exact swap_term_neg M xs a b ab hx h
  rw [mp,sum_negated_words] at ep
  change -(listDet M)=listDet M at ep
  have e0 : 2*listDet M=0 := by grind only
  exact (Lean.Grind.Field.of_mul_eq_zero e0).resolve_left h2

def rowScaled {n : Nat} (v : Fin n→ F) (M : Fin n→ Fin n→ F) : Fin n→ Fin n→ F :=
  fun i j=>v i*M i j

theorem product_map_pair {A : Type} (s : List A) (f g : A→ F) :
    (s.map (fun x=>f x*g x)).prod=(s.map f).prod*(s.map g).prod := by
  induction s with
  | nil => simp only [List.map_nil,List.prod_nil,Lean.Grind.Semiring.one_mul]
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    grind only

theorem sum_map_mul_left {A : Type} (s : List A) (v : F) (f : A→ F) :
    (s.map (fun x=>v*f x)).sum=v*(s.map f).sum := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.mul_zero]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_map_mul_right {A : Type} (s : List A) (v : F) (f : A→ F) :
    (s.map (fun x=>f x*v)).sum=(s.map f).sum*v := by
  induction s with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.zero_mul]
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_map_all_zero {A : Type} (s : List A) (f : A→ F) (h : ∀ x∈ s,f x=0) :
    (s.map f).sum=0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,
      ih (fun x hx=>h x (List.mem_cons_of_mem a hx))]
    exact Lean.Grind.Semiring.add_zero _

theorem canonical_det_scale {n : Nat} (v : Fin n→ F) (M : Fin n→ Fin n→ F) :
    listDet (rowScaled v M)=((List.finRange n).map v).prod * listDet M := by
  unfold listDet
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  unfold rowWordTerm rowScaled
  rw [product_map_pair]
  grind only

theorem canonical_det_scaled_zero {n : Nat} (v : Fin n→ F) (M : Fin n→ Fin n→ F)
    (h : listDet M=0) : listDet (rowScaled v M)=0 := by
  rw [canonical_det_scale,h,Lean.Grind.Semiring.mul_zero]

def replaceRow {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n) (v : Fin n→ F) :
    Fin n→ Fin n→ F := fun j k=>if j=i then v k else M j k

def rowResidual {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n) (xs : List (Fin n)) : F :=
  (wordSign xs:F)*
    (((List.finRange n).erase i).map (fun j=>M j ((xs[j.val]?).getD j))).prod

theorem row_replace_factor {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n)
    (v : Fin n→ F) (xs : List (Fin n)) :
    rowWordTerm (replaceRow M i v) xs = v ((xs[i.val]?).getD i)*rowResidual M i xs := by
  let f := fun j=>replaceRow M i v j ((xs[j.val]?).getD j)
  have e := product_perm f ((List.perm_cons_erase (List.mem_finRange i)).symm)
  have h0 : f i=v ((xs[i.val]?).getD i) := by simp [f,replaceRow]
  have h1 : (((List.finRange n).erase i).map f)=
      (((List.finRange n).erase i).map (fun j=>M j ((xs[j.val]?).getD j))) := by
    apply List.map_congr_left
    intro j hj
    have ne := ((List.nodup_finRange n).mem_erase_iff.mp hj).1
    simp [f,replaceRow,ne]
  simp only [List.map_cons,List.prod_cons,h0,h1] at e
  unfold rowWordTerm rowResidual
  change (wordSign xs:F)*((List.finRange n).map f).prod=_
  rw [←e]
  grind only

theorem sum_map_add {I : Type} (xs : List I) (f g : I→ F) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.add_zero]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem sum_exchange {I J : Type} (xs : List I) (ys : List J) (f : I→ J→ F) :
    (xs.map (fun i=>(ys.map (f i)).sum)).sum =
      (ys.map (fun j=>(xs.map (fun i=>f i j)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    symm
    exact sum_map_all_zero _ _ (fun _ _=>rfl)
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_map_add ys _ _).symm

def finiteWeightedRows {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F) :
    Fin n→ F := fun j=>((List.finRange n).map (fun k=>v k*M k j)).sum

theorem determinant_replace_row_linear {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n) (v : Fin n→ F) :
    listDet (replaceRow M i (finiteWeightedRows M v)) =
      ((List.finRange n).map (fun k=>v k*listDet (replaceRow M i (M k)))).sum := by
  unfold listDet
  have le : ((enumPermLists n).map (rowWordTerm (replaceRow M i (finiteWeightedRows M v)))).sum =
      ((enumPermLists n).map (fun xs=>((List.finRange n).map (fun k=>
        (v k*M k ((xs[i.val]?).getD i))*rowResidual M i xs)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro xs _
    rw [row_replace_factor]
    exact (sum_map_mul_right _ _ _).symm
  rw [le,sum_exchange]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro k hk
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs hx
  rw [row_replace_factor]
  grind only

theorem canonical_det_left_null_zero {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F)
    (h2 : (2:F)≠ 0) (nv : ∃ i,v i≠ 0) (null : ∀ j,finiteWeightedRows M v j=0) :
    listDet M=0 := by
  obtain ⟨i,ni⟩ := nv
  have zeroLeft : listDet (replaceRow M i (finiteWeightedRows M v))=0 := by
    unfold listDet
    apply sum_map_all_zero
    intro xs h
    rw [row_replace_factor,null,Lean.Grind.Semiring.zero_mul]
  have r := determinant_replace_row_linear M i v
  rw [zeroLeft] at r
  let f := fun k=>v k*listDet (replaceRow M i (M k))
  have ne : ∀ k∈ (List.finRange n).erase i,f k=0 := by
    intro k hk
    have ki := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have eq : ∀ t,replaceRow M i (M k) i t=replaceRow M i (M k) k t := by
      intro t; simp [replaceRow,ki]
    rw [show f k=v k*listDet (replaceRow M i (M k)) from rfl]
    rw [canonical_det_equal_row_zero _ _ _ (Ne.symm ki) h2 eq,Lean.Grind.Semiring.mul_zero]
  have pm := sum_perm f (List.perm_cons_erase (List.mem_finRange i))
  rw [List.map_cons,List.sum_cons,sum_map_all_zero _ _ ne,Lean.Grind.Semiring.add_zero] at pm
  have id : replaceRow M i (M i)=M := by
    funext j t
    by_cases e : j=i
    · subst j; simp [replaceRow]
    · simp [replaceRow,e]
  unfold f at pm
  rw [id] at pm
  have z := r.trans pm
  exact (Lean.Grind.Field.of_mul_eq_zero z.symm).resolve_left ni

end Algebra
end CubicDeterminantListLaws

namespace CubicDeterminantColumnLaws

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws
local instance cubicBoundIntCast2 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

theorem swap_word_comm {n : Nat} (w : List (Fin n)) (i j : Nat)
    (hi : i< w.length) (hj : j< w.length) (hne : i≠ j) : swapWord i j w=swapWord j i w := by
  rw [swapWord,swapWord,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  exact List.set_comm _ _ hne

theorem sign_word_flip_values {n : Nat} (xs : List (Fin n)) (hx : xs∈ enumPermLists n)
    (i j : Fin n) (hne : i≠ j) :
    wordSign (xs.map (CubicDeterminantListLaws.flip i j))= -wordSign xs := by
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  have nd := pm.symm.nodup (List.nodup_finRange n)
  obtain ⟨a,al,ea⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange i))
  obtain ⟨b,bl,eb⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
  have ne : a≠ b := by
    intro z
    subst b
    exact hne (ea.symm.trans eb)
  have ea' : xs[a]?=some i := by rw [List.getElem?_eq_getElem al,ea]
  have eb' : xs[b]?=some j := by rw [List.getElem?_eq_getElem bl,eb]
  have e : xs.map (CubicDeterminantListLaws.flip i j)=swapWord a b xs := by
    apply List.ext_getElem?
    intro k
    rw [List.getElem?_map,swap_at_lookup xs a b k al bl ne]
    by_cases hka : k=a
    · subst k
      simp [swapIndex,ea',eb',CubicDeterminantListLaws.flip]
    · by_cases hkb : k=b
      · subst k
        simp [swapIndex,ea',eb',CubicDeterminantListLaws.flip,hka,Ne.symm hne]
      · simp only [swapIndex,if_neg hka,if_neg hkb]
        cases z : xs[k]? with
        | none => rfl
        | some c =>
          have c1 : c≠ i := by
            intro h
            subst c
            have w := (List.getElem?_inj al nd).mp (ea'.trans z.symm)
            exact hka w.symm
          have c2 : c≠ j := by
            intro h
            subst c
            have w := (List.getElem?_inj bl nd).mp (eb'.trans z.symm)
            exact hkb w.symm
          simp [CubicDeterminantListLaws.flip,c1,c2]
  rw [e]
  rcases Nat.lt_or_gt_of_ne ne with s|s
  · exact sign_swap_of_increasing_indices xs a b al bl s nd
  · rw [swap_word_comm xs a b al bl ne]
    exact sign_swap_of_increasing_indices xs b a bl al s nd

theorem flipped_values_preserve_census {n : Nat} (i j : Fin n) :
    ((enumPermLists n).map (fun xs=>xs.map (CubicDeterminantListLaws.flip i j))).Perm (enumPermLists n) := by
  have fi : Function.Injective (CubicDeterminantListLaws.flip i j) := by
    intro a b e
    have z := congrArg (CubicDeterminantListLaws.flip i j) e
    simpa only [flip_twice] using z
  have fs : Function.Surjective (CubicDeterminantListLaws.flip i j) := fun a=>⟨CubicDeterminantListLaws.flip i j a,flip_twice _ _ _⟩
  have mw : ∀ xs∈ enumPermLists n,xs.map (CubicDeterminantListLaws.flip i j)∈ enumPermLists n := by
    intro xs hx
    apply (enum_mem_perm _ _).mpr
    have e := ((enum_mem_perm (List.finRange n) xs).mp hx).map (CubicDeterminantListLaws.flip i j)
    exact e.trans (CubicPermutationWindow.finRange_perm ⟨CubicDeterminantListLaws.flip i j,fi,fs,1⟩)
  have rt (xs : List (Fin n)) : (xs.map (CubicDeterminantListLaws.flip i j)).map (CubicDeterminantListLaws.flip i j)=xs := by
    simp only [List.map_map,Function.comp_def,flip_twice]
    exact List.map_id xs
  have nd : (enumPermLists n).Nodup := enum_nodup _ (List.nodup_finRange n)
  have nd' : ((enumPermLists n).map (fun xs=>xs.map (CubicDeterminantListLaws.flip i j))).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp nd).imp (fun no e=>no (by
      have z := congrArg (fun y=>y.map (CubicDeterminantListLaws.flip i j)) e
      simpa only [rt] using z))
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hp
    exact mw xs hx
  · intro hp
    exact List.mem_map.mpr ⟨p.map (CubicDeterminantListLaws.flip i j),mw p hp,rt p⟩

section Algebra

variable {F : Type} [Lean.Grind.Field F]

theorem column_word_term_neg {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n))
    (i j : Fin n) (hx : xs∈ enumPermLists n) (hne : i≠ j) (eq : ∀ k,M k i=M k j) :
    rowWordTerm M (xs.map (CubicDeterminantListLaws.flip i j))= -rowWordTerm M xs := by
  rw [rowWordTerm,rowWordTerm,sign_word_flip_values xs hx i j hne,Lean.Grind.Ring.intCast_neg]
  have z : ((List.finRange n).map (fun k=>M k (((xs.map (CubicDeterminantListLaws.flip i j))[k.val]?).getD k))).prod =
      ((List.finRange n).map (fun k=>M k ((xs[k.val]?).getD k))).prod := by
    apply congrArg (fun l : List F=>l.prod)
    apply List.map_congr_left
    intro k hk
    have w : k.val< xs.length := by rw [enum_perm_len xs hx]; exact k.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem w,Option.map_some,Option.getD_some]
    let c := xs[k.val]
    change M k (CubicDeterminantListLaws.flip i j c)=M k c
    by_cases ci : c=i
    · rw [ci]
      simpa [CubicDeterminantListLaws.flip] using (eq k).symm
    · by_cases cj : c=j
      · rw [cj]
        simpa [CubicDeterminantListLaws.flip,Ne.symm hne] using eq k
      · simp [CubicDeterminantListLaws.flip,ci,cj]
  rw [z,Lean.Grind.Ring.neg_mul]

theorem canonical_det_equal_columns_zero {n : Nat} (M : Fin n→ Fin n→ F) (i j : Fin n)
    (hne : i≠ j) (h2 : (2:F)≠ 0) (eq : ∀ k,M k i=M k j) :
    listDet M=0 := by
  have ep := sum_perm (rowWordTerm M) (flipped_values_preserve_census i j)
  simp only [List.map_map,Function.comp_def] at ep
  have mp : ((enumPermLists n).map (fun xs=>rowWordTerm M (xs.map (CubicDeterminantListLaws.flip i j)))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M xs)) := by
    apply List.map_congr_left
    intro xs hx
    exact column_word_term_neg M xs i j hx hne eq
  rw [mp,sum_negated_words] at ep
  change -(listDet M)=listDet M at ep
  have z : 2*listDet M=0 := by grind only
  exact (Lean.Grind.Field.of_mul_eq_zero z).resolve_left h2

def replaceCol {n : Nat} (M : Fin n→ Fin n→ F) (j : Fin n) (v : Fin n→ F) :
    Fin n→ Fin n→ F := fun i k=>if k=j then v i else M i k

def finiteWeightedCols {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F) :
    Fin n→ F := fun i=>((List.finRange n).map (fun k=>v k*M i k)).sum

theorem column_replace_factor {n : Nat} (M : Fin n→ Fin n→ F) (j i : Fin n) (v : Fin n→ F)
    (xs : List (Fin n)) (hx : xs∈ enumPermLists n) (h : xs[i.val]?=some j) :
    rowWordTerm (replaceCol M j v) xs=v i*rowResidual M i xs := by
  let f := fun k=>replaceCol M j v k ((xs[k.val]?).getD k)
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  have nd := pm.symm.nodup (List.nodup_finRange n)
  have e := product_perm f ((List.perm_cons_erase (List.mem_finRange i)).symm)
  have h0 : f i=v i := by simp [f,replaceCol,h]
  have h1 : (((List.finRange n).erase i).map f)=
      (((List.finRange n).erase i).map (fun k=>M k ((xs[k.val]?).getD k))) := by
    apply List.map_congr_left
    intro k hk
    have ne := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have w : k.val< xs.length := by rw [enum_perm_len xs hx]; exact k.isLt
    have vi : i.val< xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    have xne : ((xs[k.val]?).getD k)≠ j := by
      intro z
      have e0 : xs[k.val]?=some j := by
        rw [List.getElem?_eq_getElem w] at z ⊢
        exact congrArg some z
      have e1 := (List.getElem?_inj vi nd).mp (h.trans e0.symm)
      exact ne (Fin.ext e1.symm)
    simp [f,replaceCol,xne]
  simp only [List.map_cons,List.prod_cons,h0,h1] at e
  unfold rowWordTerm rowResidual
  change (wordSign xs:F)*((List.finRange n).map f).prod=_
  rw [←e]
  grind only

theorem col_replace_term_linear {n : Nat} (M : Fin n→ Fin n→ F) (j : Fin n) (v : Fin n→ F)
    (xs : List (Fin n)) (hx : xs∈ enumPermLists n) :
    rowWordTerm (replaceCol M j (finiteWeightedCols M v)) xs =
      ((List.finRange n).map (fun k=>v k*rowWordTerm (replaceCol M j (fun i=>M i k)) xs)).sum := by
  have pm := (enum_mem_perm (List.finRange n) xs).mp hx
  obtain ⟨i,ii,eq⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
  let k : Fin n := ⟨i,by rw [enum_perm_len xs hx] at ii; exact ii⟩
  have ki : xs[k.val]?=some j := by
    change xs[i]?=some j
    rw [List.getElem?_eq_getElem ii,eq]
  rw [column_replace_factor M j k _ xs hx ki]
  change ((List.finRange n).map (fun j=>v j*M k j)).sum*rowResidual M k xs=_
  rw [←sum_map_mul_right]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro a ha
  rw [column_replace_factor M j k _ xs hx ki]
  grind only

theorem determinant_replace_column_linear {n : Nat} (M : Fin n→ Fin n→ F) (j : Fin n) (v : Fin n→ F) :
    listDet (replaceCol M j (finiteWeightedCols M v)) =
      ((List.finRange n).map (fun k=>v k*listDet (replaceCol M j (fun i=>M i k)))).sum := by
  unfold listDet
  have z := List.map_congr_left
    (l:=enumPermLists n) (fun xs hx=>col_replace_term_linear M j v xs hx)
  rw [z,sum_exchange]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro a _
  exact sum_map_mul_left _ _ _

theorem canonical_det_right_null_zero {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F)
    (h2 : (2:F)≠ 0) (nv : ∃ i,v i≠ 0) (null : ∀ j,finiteWeightedCols M v j=0) :
    listDet M=0 := by
  obtain ⟨j,nj⟩ := nv
  have zeroLeft : listDet (replaceCol M j (finiteWeightedCols M v))=0 := by
    unfold listDet
    apply sum_map_all_zero
    intro xs hx
    have pm := (enum_mem_perm (List.finRange n) xs).mp hx
    obtain ⟨i,ii,eq⟩ := List.mem_iff_getElem.mp (pm.mem_iff.mpr (List.mem_finRange j))
    let k : Fin n := ⟨i,by rw [enum_perm_len xs hx] at ii; exact ii⟩
    have ki : xs[k.val]?=some j := by
      change xs[i]?=some j
      rw [List.getElem?_eq_getElem ii,eq]
    rw [column_replace_factor M j k _ xs hx ki,null,Lean.Grind.Semiring.zero_mul]
  have r := determinant_replace_column_linear M j v
  rw [zeroLeft] at r
  let f := fun k=>v k*listDet (replaceCol M j (fun i=>M i k))
  have ne : ∀ k∈ (List.finRange n).erase j,f k=0 := by
    intro k hk
    have kj := ((List.nodup_finRange n).mem_erase_iff.mp hk).1
    have eq : ∀ t,replaceCol M j (fun i=>M i k) t j=replaceCol M j (fun i=>M i k) t k := by
      intro t; simp [replaceCol,kj]
    unfold f
    rw [canonical_det_equal_columns_zero _ _ _ (Ne.symm kj) h2 eq,Lean.Grind.Semiring.mul_zero]
  have pm := sum_perm f (List.perm_cons_erase (List.mem_finRange j))
  rw [List.map_cons,List.sum_cons,sum_map_all_zero _ _ ne,Lean.Grind.Semiring.add_zero] at pm
  have id : replaceCol M j (fun i=>M i j)=M := by
    funext i k
    by_cases e : k=j
    · subst k; simp [replaceCol]
    · simp [replaceCol,e]
  unfold f at pm
  rw [id] at pm
  have z := r.trans pm
  exact (Lean.Grind.Field.of_mul_eq_zero z.symm).resolve_left nj

end Algebra

end CubicDeterminantColumnLaws

namespace CubicSyntheticRoots

open Lean.Grind

variable {F : Type} [Lean.Grind.Field F]

def ev (x : F) : List F → F
  | [] => 0
  | a::as => a+x*ev x as

def syq (r : F) : List F → List F
  | [] => []
  | [_] => []
  | _::b::bs => ev r (b::bs) :: syq r (b::bs)

theorem ev_sub_eq (p : List F) (x r : F) :
    ev x p-ev r p=(x-r)*ev x (syq r p) := by
  induction p with
  | nil => simp only [ev,syq,Lean.Grind.Semiring.mul_zero]; grind only
  | cons a p ih =>
    cases p with
    | nil => simp only [ev,syq,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]; grind only
    | cons b bs =>
      change (a+x*ev x (b::bs))-(a+r*ev r (b::bs)) =
        (x-r)*(ev r (b::bs)+x*ev x (syq r (b::bs)))
      grind only

theorem syq_length (p : List F) (r : F) : (syq r p).length=p.length-1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b bs =>
      change (syq r (b::bs)).length+1=(b::bs).length+1-1
      rw [ih]
      simp only [List.length_cons]
      omega

theorem syq_last (p : List F) (r : F) (hp : 2≤ p.length) :
    (syq r p).getLast?=p.getLast? := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil => simp at hp
    | cons b bs =>
      cases bs with
      | nil => simp [syq,ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
      | cons c cs =>
        have qn : syq r (b::c::cs)≠[] := by
          intro e
          have l := syq_length (b::c::cs) r
          simp [e] at l
        change (ev r (b::c::cs)::syq r (b::c::cs)).getLast?=(a::b::c::cs).getLast?
        rw [List.getLast?_cons_of_ne_nil qn, List.getLast?_cons_cons]
        exact ih (by simp)

def LeadNonzero (p : List F) : Prop := ∃ a, p.getLast?=some a ∧ a≠ 0

theorem lead_nonzero_nonempty (p : List F) (h : LeadNonzero p) : p≠[] := by
  intro z
  obtain ⟨a,ha,_⟩ := h
  simp [z] at ha

theorem lead_nonzero_one_length (p : List F) (h : LeadNonzero p) (hp : p.length=1) :
    ∀ x, ev x p≠ 0 := by
  intro x
  cases p with
  | nil => simp at hp
  | cons a p =>
    change p.length+1=1 at hp
    have e : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    obtain ⟨z,hz,hn⟩ := h
    have ez : a=z := Option.some.inj (by simpa using hz)
    have ha : a≠ 0 := fun e => hn (ez.symm.trans e)
    simpa [ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero] using ha

theorem distinct_root_count (p : List F) (roots : List F)
    (hp : LeadNonzero p) (hnd : roots.Nodup) (hr : ∀ r∈ roots,ev r p=0) :
    roots.length< p.length := by
  have aux (n : Nat) : ∀ p roots : List F, p.length=n → LeadNonzero p →
      roots.Nodup → (∀ r∈ roots,ev r p=0) → roots.length< n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p roots hp hL hnd hr
      have pne := lead_nonzero_nonempty p hL
      have pn : 0< n := by
        by_cases z : n=0
        · exact False.elim (pne (List.length_eq_zero_iff.mp (hp.trans z)))
        · exact Nat.pos_of_ne_zero z
      cases roots with
      | nil => exact pn
      | cons r rs =>
        have len2 : 2≤ n := by
          by_cases b : n=1
          · exact False.elim (lead_nonzero_one_length p hL (hp.trans b) r
              (hr r List.mem_cons_self))
          · omega
        let q := syq r p
        have hq : q.length=n-1 := by simp [q,syq_length,hp]
        have sz : q.length< n := by omega
        obtain ⟨a,ha,hane⟩ := hL
        have qLead : LeadNonzero q := ⟨a,(syq_last p r (by omega)).trans ha,hane⟩
        obtain ⟨hrn,hrsd⟩ := List.nodup_cons.mp hnd
        have hqrs : ∀ t∈ rs, ev t q=0 := by
          intro t ht
          have e := ev_sub_eq p t r
          rw [hr t (List.mem_cons_of_mem r ht),hr r List.mem_cons_self] at e
          have e0 : (0:F)-0=0 := by grind only
          rw [e0] at e
          have g : (t-r)*ev t q=0 := e.symm
          have ne : t-r≠ 0 := by
            intro he
            have tr : t=r := by grind only
            exact hrn (tr ▸ ht)
          exact (Lean.Grind.Field.of_mul_eq_zero g).resolve_left ne
        have b := ih q.length sz q rs rfl qLead hrsd hqrs
        simp only [List.length_cons]
        omega
  exact aux p.length p roots rfl hp hnd hr

theorem exists_non_root_of_many_nodes (p nodes : List F) (hp : LeadNonzero p)
    (hn : nodes.Nodup) (hl : p.length≤ nodes.length) :
    ∃ a∈ nodes, ev a p≠ 0 := by
  apply Classical.byContradiction
  intro h
  have all : ∀ a∈ nodes, ev a p=0 := by
    intro a ha
    apply Classical.byContradiction
    intro he
    exact h ⟨a,ha,he⟩
  exact Nat.not_lt_of_le hl (distinct_root_count p nodes hp hn all)

def leading (p : List F) : F := p.getLast?.getD 0

def dpadd : List F → List F → List F
  | [],q => q
  | p,[] => p
  | a::as,b::bs => (a+b)::dpadd as bs

def dpscale (c : F) (p : List F) : List F := p.map (fun a=>c*a)

def dpX : List F → List F
  | [] => []
  | a::p => 0::a::p

def dpmul : List F → List F → List F
  | [],_ => []
  | a::p,q => dpadd (dpscale a q) (dpX (dpmul p q))

def dpshift (c : F) : List F → List F
  | [] => []
  | [a] => [a]
  | a::b::bs => dpadd [a] (dpmul [c,1] (dpshift c (b::bs)))

@[simp] theorem dpadd_nil_rhs (p : List F) : dpadd p []=p := by cases p <;> rfl

theorem leading_cons_of_tail (a : F) (p : List F) (h : p≠[]) :
    leading (a::p)=leading p := by
  simp only [leading,List.getLast?_cons_of_ne_nil h]

theorem len_dpadd (p q : List F) : (dpadd p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [dpadd]
  | cons a p ih =>
    cases q with
    | nil => simp [dpadd]
    | cons b q =>
      simp only [dpadd,List.length_cons,ih,Nat.succ_max_succ]

theorem leading_dpadd_equal (p q : List F) (h : p.length=q.length) :
    leading (dpadd p q)=leading p+leading q := by
  induction p generalizing q with
  | nil =>
    have q0 : q=[] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [q0,leading,dpadd,Lean.Grind.Semiring.add_zero]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have hpq : p.length=q.length := by simp at h; omega
      have e : leading (dpadd p q)=leading p+leading q := ih q hpq
      by_cases pn : p=[]
      · have qn : q=[] := List.length_eq_zero_iff.mp (by simpa [pn] using hpq.symm)
        simp [pn,qn,dpadd,leading]
      · have qn : q≠[] := by
          intro z
          exact pn (List.length_eq_zero_iff.mp (by simpa [z] using hpq))
        have dn : dpadd p q≠[] := by
          intro z
          have hz := len_dpadd p q
          rw [z,List.length_nil] at hz
          exact pn (List.length_eq_zero_iff.mp (by omega))
        rw [dpadd,leading_cons_of_tail _ _ dn,leading_cons_of_tail _ _ pn,
          leading_cons_of_tail _ _ qn]
        exact e

theorem leading_dpadd_right (p q : List F) (h : p.length< q.length) :
    leading (dpadd p q)=leading q := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have h' : p.length< q.length := by simp at h; omega
      have qn : q≠[] := by intro e; simp [e] at h'
      have dn : dpadd p q≠[] := by
        intro e
        have hz := len_dpadd p q
        rw [e,List.length_nil] at hz
        omega
      rw [dpadd,leading_cons_of_tail _ _ dn,leading_cons_of_tail _ _ qn]
      exact ih q h'

theorem ev_dpadd (p q : List F) (x : F) :
    ev x (dpadd p q)=ev x p+ev x q := by
  induction p generalizing q with
  | nil => simp only [ev,dpadd]; grind only
  | cons a p ih =>
    cases q with
    | nil => simp only [dpadd,ev,Lean.Grind.Semiring.add_zero]
    | cons b q =>
      simp only [dpadd,ev,ih]
      grind only

theorem ev_dpscale (a x : F) (p : List F) :
    ev x (dpscale a p)=a*ev x p := by
  induction p with
  | nil => simp only [dpscale,List.map_nil,ev,Lean.Grind.Semiring.mul_zero]
  | cons b p ih =>
    change a*b+x*ev x (dpscale a p)=a*(b+x*ev x p)
    rw [ih]
    grind only

theorem leading_dpscale (a : F) (p : List F) :
    leading (dpscale a p)=a*leading p := by
  unfold dpscale leading
  rw [List.getLast?_map]
  cases p.getLast? with
  | none => simp [Lean.Grind.Semiring.mul_zero]
  | some b => rfl

theorem ev_dpX (p : List F) (x : F) : ev x (dpX p)=x*ev x p := by
  cases p with
  | nil => simp only [dpX,ev,Lean.Grind.Semiring.mul_zero]
  | cons a p => simp only [dpX,ev]; grind only

theorem dpX_len (p : List F) (hp : p≠[]) : (dpX p).length=p.length+1 := by
  cases p with
  | nil => contradiction
  | cons a p => rfl

theorem dpX_leading (p : List F) (hp : p≠[]) : leading (dpX p)=leading p := by
  cases p with
  | nil => contradiction
  | cons a p => exact leading_cons_of_tail 0 _ hp

theorem ev_dpmul (p q : List F) (x : F) : ev x (dpmul p q)=ev x p*ev x q := by
  induction p with
  | nil => simp only [ev,dpmul,Lean.Grind.Semiring.zero_mul]
  | cons a p ih =>
    simp only [dpmul,ev_dpadd,ev_dpscale,ev_dpX,ih,ev]
    grind only

theorem len_dpmul (p q : List F) (hp : p≠[]) (hq : q≠[]) :
    (dpmul p q).length=p.length+q.length-1 := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases z : p=[]
    · subst p
      simp [dpmul,dpX,dpscale]
    · have l := ih z
      have qpos : 0< q.length := by
        exact Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hq)
      have ppos : 0< p.length := by
        exact Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp z)
      have nz : dpmul p q≠[] := by
        intro e
        rw [e,List.length_nil] at l
        omega
      rw [dpmul,len_dpadd,dpX_len _ nz,l]
      simp only [dpscale,List.length_map,List.length_cons]
      omega

theorem leading_dpmul (p q : List F) (hp : p≠[]) (hq : q≠[]) :
    leading (dpmul p q)=leading p*leading q := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    by_cases z : p=[]
    · subst p
      change leading (dpadd (dpscale a q) [])=leading [a]*leading q
      rw [dpadd_nil_rhs,leading_dpscale]
      rfl
    · have l := len_dpmul p q z hq
      have qpos : 0< q.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hq)
      have ppos : 0< p.length := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp z)
      have nz : dpmul p q≠[] := by
        intro e
        rw [e,List.length_nil] at l
        omega
      have small : (dpscale a q).length< (dpX (dpmul p q)).length := by
        rw [dpX_len _ nz,l]
        simp only [dpscale,List.length_map]
        omega
      rw [dpmul,leading_dpadd_right _ _ small,dpX_leading _ nz,ih z,leading_cons_of_tail _ _ z]

theorem len_dpshift (p : List F) (a : F) : (dpshift a p).length=p.length := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c cs =>
      have nz : dpshift a (c::cs)≠[] := by
        intro e
        simp [e] at ih
      rw [dpshift,len_dpadd,len_dpmul [a,1] _ (by simp) nz,ih]
      simp only [List.length_cons,List.length_nil]
      omega

theorem leading_dpshift (p : List F) (a : F) : leading (dpshift a p)=leading p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c cs =>
      have l := len_dpshift (c::cs) a
      have nz : dpshift a (c::cs)≠[] := by
        intro e
        simp [e] at l
      have small : ([b]:List F).length< (dpmul [a,1] (dpshift a (c::cs))).length := by
        rw [len_dpmul [a,1] _ (by simp) nz,l]
        simp <;> omega
      rw [dpshift,leading_dpadd_right _ _ small,leading_dpmul [a,1] _ (by simp) nz,ih]
      simp [leading,Lean.Grind.Semiring.one_mul]

theorem ev_dpshift (p : List F) (a x : F) : ev x (dpshift a p)=ev (x+a) p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases p with
    | nil => simp [dpshift,ev,Lean.Grind.Semiring.mul_zero]
    | cons c cs =>
      rw [dpshift,ev_dpadd,ev_dpmul,ih]
      simp only [ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.add_zero]
      grind only

def dpProduct : List (List F) → List F
  | [] => [1]
  | p::ps => dpmul p (dpProduct ps)

def degreeTotal (ps : List (List F)) : Nat := (ps.map (fun p=>p.length-1)).sum

theorem dpProduct_len (ps : List (List F)) (hne : ∀ p∈ ps,p≠[]) :
    (dpProduct ps).length=degreeTotal ps+1 := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have hh := ih (fun p hp => hne p (List.mem_cons_of_mem a hp))
    have qpos : dpProduct ps≠[] := by intro z; simp [z] at hh
    have apos := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp (hne a List.mem_cons_self))
    rw [dpProduct,len_dpmul _ _ (hne a List.mem_cons_self) qpos,hh]
    unfold degreeTotal
    simp only [List.map_cons,List.sum_cons]
    omega

theorem dpProduct_ev (ps : List (List F)) (x : F) :
    ev x (dpProduct ps)=(ps.map (ev x)).prod := by
  induction ps with
  | nil => simp only [dpProduct,ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero,List.map_nil,List.prod_nil]
  | cons p ps ih => simp only [dpProduct,ev_dpmul,ih,List.map_cons,List.prod_cons]

theorem dpProduct_leading (ps : List (List F)) (hne : ∀ p∈ ps,p≠[]) :
    leading (dpProduct ps)=(ps.map leading).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have htail : ∀ a∈ ps,a≠[] := fun a ha => hne a (List.mem_cons_of_mem p ha)
    have hh := dpProduct_len ps htail
    have qpos : dpProduct ps≠[] := by intro z; simp [z] at hh
    rw [dpProduct,leading_dpmul _ _ (hne p List.mem_cons_self) qpos,ih htail]
    rfl

def dpSum (len : Nat) : List (List F) → List F
  | [] => List.replicate len 0
  | p::ps => dpadd p (dpSum len ps)

theorem ev_replicate_zero (n : Nat) (x : F) : ev x (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,ev,ih,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]

theorem leading_replicate_zero (n : Nat) : leading (List.replicate n 0 : List F)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,leading_cons_of_tail _ _ (by simp),ih]

theorem dpSum_len (n : Nat) (ps : List (List F)) (h : ∀ p∈ ps,p.length=n) :
    (dpSum n ps).length=n := by
  induction ps with
  | nil => simp [dpSum]
  | cons p ps ih =>
    rw [dpSum,len_dpadd,h p List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem p ha))]
    simp

theorem dpSum_ev (n : Nat) (ps : List (List F)) (x : F) :
    ev x (dpSum n ps)=(ps.map (ev x)).sum := by
  induction ps with
  | nil => simp only [dpSum,ev_replicate_zero,List.map_nil,List.sum_nil]
  | cons p ps ih => simp only [dpSum,ev_dpadd,ih,List.map_cons,List.sum_cons]

theorem dpSum_leading (n : Nat) (ps : List (List F)) (h : ∀ p∈ ps,p.length=n) :
    leading (dpSum n ps)=(ps.map leading).sum := by
  induction ps with
  | nil => simp only [dpSum,leading_replicate_zero,List.map_nil,List.sum_nil]
  | cons p ps ih =>
    have ht : ∀ a∈ ps,a.length=n := fun a ha=>h a (List.mem_cons_of_mem p ha)
    have ee : p.length=(dpSum n ps).length := (h p List.mem_cons_self).trans (dpSum_len _ _ ht).symm
    simp only [dpSum,leading_dpadd_equal _ _ ee,ih ht,List.map_cons,List.sum_cons]

structure SignedChoice (F : Type) (n : Nat) where
  reindex : Fin n → Fin n
  sign : F

def width {n : Nat} (cols : Fin n → List F) : Nat :=
  degreeTotal ((List.finRange n).map cols)+1

def shiftTerms {n : Nat} (cols : Fin n → List F)
    (shift : Fin n → F) (wt : Fin n → Fin n → F) (p : SignedChoice F n) : List (List F) :=
  (List.finRange n).map (fun j => dpscale (wt (p.reindex j) j) (dpshift (shift (p.reindex j)) (cols j)))

def shiftTerm {n : Nat} (cols : Fin n → List F)
    (shift : Fin n → F) (wt : Fin n → Fin n → F) (p : SignedChoice F n) : List F :=
  dpscale p.sign (dpProduct (shiftTerms cols shift wt p))

def shiftDetPoly {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (choices : List (SignedChoice F n)) : List F :=
  dpSum (width cols) (choices.map (shiftTerm cols shift wt))

def numericChoice {n : Nat} (A : Fin n → Fin n → F) (p : SignedChoice F n) : F :=
  p.sign*((List.finRange n).map (fun j => A (p.reindex j) j)).prod

def numericDet {n : Nat} (A : Fin n → Fin n → F) (choices : List (SignedChoice F n)) : F :=
  (choices.map (numericChoice A)).sum

theorem prod_map_mul {T : Type} (ps : List T) (f g : T → F) :
    (ps.map (fun t=>f t*g t)).prod=(ps.map f).prod*(ps.map g).prod := by
  induction ps with
  | nil => simp only [List.map_nil,List.prod_nil,Lean.Grind.Semiring.mul_one]
  | cons t ts ih => simp only [List.map_cons,List.prod_cons,ih]; grind only

theorem sum_map_mul_right {T : Type} (ps : List T) (f : T → F) (a : F) :
    (ps.map (fun t=>f t*a)).sum=(ps.map f).sum*a := by
  induction ps with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.zero_mul]
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem shiftTerms_noempty {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    ∀ q∈ shiftTerms cols shift wt p, q≠[] := by
  intro q hq z
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  have e := congrArg List.length z
  simp only [dpscale,List.length_map,len_dpshift,List.length_nil] at e
  exact hc j (List.length_eq_zero_iff.mp e)

theorem shiftTerm_len {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    (shiftTerm cols shift wt p).length=width cols := by
  simp only [shiftTerm,dpscale,List.length_map]
  rw [dpProduct_len _ (shiftTerms_noempty cols shift wt p hc)]
  simp only [width,degreeTotal,shiftTerms,List.map_map,Function.comp_def,dpscale,List.length_map,len_dpshift]

theorem shiftDet_len {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (hc : ∀ j,cols j≠[]) :
    (shiftDetPoly cols shift wt ps).length=width cols := by
  apply dpSum_len
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact shiftTerm_len cols shift wt p hc

theorem shiftDet_ev {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (x : F) :
    ev x (shiftDetPoly cols shift wt ps) =
      numericDet (fun i j => wt i j*ev (x+shift i) (cols j)) ps := by
  unfold shiftDetPoly numericDet
  rw [dpSum_ev,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def,shiftTerm,ev_dpscale,dpProduct_ev,shiftTerms,List.map_map,
    ev_dpshift,numericChoice]

theorem shiftTerm_leading {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (p : SignedChoice F n) (hc : ∀ j,cols j≠[]) :
    leading (shiftTerm cols shift wt p) =
      numericChoice wt p * ((List.finRange n).map (fun j=>leading (cols j))).prod := by
  unfold shiftTerm
  rw [leading_dpscale,dpProduct_leading _ (shiftTerms_noempty cols shift wt p hc)]
  simp only [shiftTerms,List.map_map,Function.comp_def,leading_dpscale,leading_dpshift,numericChoice,
    prod_map_mul]
  grind only

theorem shiftDet_leading {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (hc : ∀ j,cols j≠[]) :
    leading (shiftDetPoly cols shift wt ps) =
      numericDet wt ps * ((List.finRange n).map (fun j=>leading (cols j))).prod := by
  have hi : ∀ a∈ ps.map (shiftTerm cols shift wt), (a : List F).length=width cols := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact shiftTerm_len cols shift wt z hc
  simp only [shiftDetPoly,dpSum_leading _ _ hi,List.map_map,Function.comp_def,
    shiftTerm_leading _ _ _ _ hc,sum_map_mul_right,numericDet]

theorem leading_nonzero_of_LeadNonzero (p : List F) (hp : LeadNonzero p) : leading p≠ 0 := by
  obtain ⟨z,hz,hn⟩ := hp
  simpa [leading,hz] using hn

theorem leadNonzero_of_leading_nonzero (p : List F) (h : leading p≠ 0) : LeadNonzero p := by
  cases e : p.getLast? with
  | none => exact False.elim (h (by simp [leading,e]))
  | some z => exact ⟨z,e,by simpa [leading,e] using h⟩

theorem prod_nonzero_of_nonzero_items (ps : List F) (h : ∀ a∈ ps,a≠ 0) : ps.prod≠ 0 := by
  induction ps with
  | nil => exact fun e=>Lean.Grind.Field.zero_ne_one e.symm
  | cons a as ih =>
    intro e
    change a*as.prod=0 at e
    rcases Lean.Grind.Field.of_mul_eq_zero e with q|q
    · exact h a List.mem_cons_self q
    · exact ih (fun p hp=>h p (List.mem_cons_of_mem a hp)) q

theorem translated_det_rank_obstruction {n : Nat} (cols : Fin n → List F) (shift : Fin n → F)
    (wt : Fin n → Fin n → F) (ps : List (SignedChoice F n)) (nodes : List F)
    (hc : ∀ j,LeadNonzero (cols j)) (hwt : numericDet wt ps≠ 0)
    (hn : nodes.Nodup) (hm : width cols≤ nodes.length)
    (hz : ∀ x∈ nodes,numericDet (fun i j => wt i j*ev (x+shift i) (cols j)) ps=0) : False := by
  have nonempty (j : Fin n) := lead_nonzero_nonempty (cols j) (hc j)
  let P := shiftDetPoly cols shift wt ps
  have len : P.length=width cols := shiftDet_len cols shift wt ps nonempty
  have leadnz : leading P≠ 0 := by
    change leading (shiftDetPoly cols shift wt ps)≠ 0
    rw [shiftDet_leading cols shift wt ps nonempty]
    intro z
    rcases Lean.Grind.Field.of_mul_eq_zero z with z|z
    · exact hwt z
    · apply prod_nonzero_of_nonzero_items _ ?_ z
      intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact leading_nonzero_of_LeadNonzero (cols j) (hc j)
  have roots (x : F) (hx : x∈ nodes) : ev x P=0 :=
    (shiftDet_ev cols shift wt ps x).trans (hz x hx)
  have lt := distinct_root_count P nodes (leadNonzero_of_leading_nonzero P leadnz) hn roots
  omega

section LaurentNodeRange

local instance cubicBoundNatCast3 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

def gridNode (m : Nat) (p : Nat×Nat) : F := ((p.1*m+p.2:Nat):F)

theorem field_pow_mul (a : F) (m n : Nat) : (a^m)^n=a^(m*n) := by
  induction n with
  | zero => simp only [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,ih,Nat.mul_succ,Lean.Grind.Semiring.pow_add]

theorem laurent_translated_row {d : Nat} (cols : Fin d → List F) (ell : Fin d → Nat)
    (a1 a2 : F) (m R S2 : Nat)
    (h : ∀ r< R,∀ w< S2+d-1,
      ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (cols j)*(a1^r*a2^w)^(ell j))).sum=0)
    (r w : Nat) (hr : r< R) (hw : w< S2) (i : Fin d) :
    ((List.finRange d).map (fun j =>
      (a2^(ell j))^i.val * ev (gridNode m (r,w)+(i.val:F)) (cols j) *
        (a1^r*a2^w)^(ell j))).sum=0 := by
  have hwi : w+i.val< S2+d-1 := by have hi:=i.isLt; omega
  have base := h r hr (w+i.val) hwi
  have hx : gridNode m (r,w+i.val)=(gridNode m (r,w):F)+(i.val:F) := by
    unfold gridNode
    change ((r*m+(w+i.val):Nat):F)=((r*m+w:Nat):F)+(i.val:F)
    rw [←Nat.add_assoc,Lean.Grind.Semiring.natCast_add]
  rw [hx] at base
  have mapEq :
      (List.finRange d).map (fun j =>
        ev (gridNode m (r,w)+(i.val:F)) (cols j)*(a1^r*a2^(w+i.val))^(ell j)) =
      (List.finRange d).map (fun j =>
        (a2^(ell j))^i.val * ev (gridNode m (r,w)+(i.val:F)) (cols j) *
          (a1^r*a2^w)^(ell j)) := by
    apply List.map_congr_left
    intro j _
    rw [Lean.Grind.Semiring.pow_add,←Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_pow,field_pow_mul,field_pow_mul,
      Nat.mul_comm (ell j) i.val]
    grind only
  rw [mapEq] at base
  exact base

theorem laurent_value_vector_nonzero {d : Nat} (j : Fin d)
    (ell : Fin d → Nat) (a1 a2 : F) (h1 : a1≠ 0) (h2 : a2≠ 0) (r w : Nat) :
    (a1^r*a2^w)^(ell j)≠ 0 := by
  intro he
  rcases Lean.Grind.Field.of_mul_eq_zero (Lean.Grind.Field.of_pow_eq_zero _ _ he) with h|h
  · exact h1 (Lean.Grind.Field.of_pow_eq_zero _ _ h)
  · exact h2 (Lean.Grind.Field.of_pow_eq_zero _ _ h)

theorem laurent_positions_distinct (m : Nat) (ps : List (Nat×Nat))
    (hcast : Function.Injective fun a : Nat => (a:F))
    (hne : ps.Nodup) (hw : ∀ p∈ ps,p.2< m) : (ps.map (gridNode m : Nat×Nat→ F)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hne)
  intro a b ha hb hne e
  have t : a.1*m+a.2=b.1*m+b.2 := hcast e
  have rem := congrArg (fun x : Nat=>x%m) t
  change (a.1*m+a.2)%m=(b.1*m+b.2)%m at rem
  rw [Nat.add_comm (a.1*m) a.2,Nat.add_comm (b.1*m) b.2,Nat.mul_comm a.1 m,Nat.mul_comm b.1 m,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hw a ha),
    Nat.mod_eq_of_lt (hw b hb)] at rem
  have k : a.1=b.1 := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hw a ha)) (by omega)
  exact hne (Prod.ext k rem)

theorem laurent_grid_rank_obstruction {d : Nat} (j0 : Fin d)
    (cols : Fin d → List F) (ell : Fin d → Nat) (a1 a2 : F)
    (m R S2 : Nat) (ps : List (Nat×Nat)) (choices : List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (h2 : a2≠ 0) (hc : ∀ j, LeadNonzero (cols j))
    (hps : ps.Nodup) (hms : S2≤ m) (hsize : width cols≤ ps.length)
    (hb : ∀ p∈ ps,p.1< R ∧ p.2< S2)
    (hV : numericDet (fun i j : Fin d => (a2^(ell j))^i.val) choices≠ 0)
    (hker : ∀ (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A choices=0)
    (h : ∀ r< R,∀ w< S2+d-1,
      ((List.finRange d).map (fun j => ev (gridNode m (r,w)) (cols j)*
        (a1^r*a2^w)^(ell j))).sum=0) : False := by
  let nds := ps.map (gridNode m : Nat×Nat → F)
  have nd : nds.Nodup := laurent_positions_distinct m ps hnat hps
    (fun p pp => Nat.lt_of_lt_of_le (hb p pp).2 hms)
  have hl : width cols≤ nds.length := by simpa [nds] using hsize
  apply translated_det_rank_obstruction cols (fun i:Fin d=>(i.val:F))
    (fun i j : Fin d => (a2^(ell j))^i.val) choices nds hc hV nd hl
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have ⟨hp1,hp2⟩ := hb p hp
  apply hker _ (fun j => (a1^p.1*a2^p.2)^(ell j))
  · exact ⟨j0,laurent_value_vector_nonzero j0 ell a1 a2 h1 h2 p.1 p.2⟩
  · intro i
    exact laurent_translated_row cols ell a1 a2 m R S2 h p.1 p.2 hp1 hp2 i

end LaurentNodeRange

section VandermondeKernel

def dpTrim [DecidableEq F] : List F → List F
  | [] => []
  | a::p => if dpTrim p=[] ∧ a=0 then [] else a::dpTrim p

theorem dpTrim_ev [DecidableEq F] (p : List F) (x : F) : ev x (dpTrim p)=ev x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : dpTrim p=[] ∧ a=0
    · rw [dpTrim,if_pos h]
      have e : ev x p=0 := ih.symm.trans (h.1 ▸ rfl)
      simp only [ev,h.2,e,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
    · simp only [dpTrim,if_neg h,ev,ih]

theorem dpTrim_len [DecidableEq F] (p : List F) : (dpTrim p).length≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons a p ih =>
    by_cases h : dpTrim p=[] ∧ a=0
    · simp [dpTrim,h]
    · simp only [dpTrim,if_neg h,List.length_cons]
      omega

theorem dpTrim_empty_means_zero [DecidableEq F] (p : List F) (h : dpTrim p=[]) :
    ∀ a∈ p,a=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    by_cases z : dpTrim p=[] ∧ a=0
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact z.2
      · exact ih z.1 b hb
    · simp [dpTrim,z] at h

theorem dpTrim_lead [DecidableEq F] (p : List F) (h : dpTrim p≠[]) :
    LeadNonzero (dpTrim p) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    have z : ¬(dpTrim p=[] ∧ a=0) := by
      intro e
      exact h (by simp [dpTrim,e])
    rw [dpTrim,if_neg z]
    by_cases e : dpTrim p=[]
    · have a0 : a≠ 0 := fun ha=>z ⟨e,ha⟩
      exact ⟨a,by simp [e],a0⟩
    · obtain ⟨b,hb,b0⟩ := ih e
      exact ⟨b,(List.getLast?_cons_of_ne_nil e).trans hb,b0⟩

theorem many_zero_evals_force_all_coeff_zero (p nodes : List F)
    (hn : nodes.Nodup) (hl : p.length≤ nodes.length)
    (h : ∀ x∈ nodes,ev x p=0) : ∀ a∈ p,a=0 := by
  classical
  by_cases z : dpTrim p=[]
  · exact dpTrim_empty_means_zero p z
  · have e (x : F) (hx : x∈ nodes) : ev x (dpTrim p)=0 := (dpTrim_ev p x).trans (h x hx)
    intro a _
    have lt := distinct_root_count (dpTrim p) nodes (dpTrim_lead p z) hn e
    have le := dpTrim_len p
    omega

theorem ev_finRange (n : Nat) (f : Fin n → F) (x : F) :
    ev x ((List.finRange n).map f)=((List.finRange n).map (fun i => f i*x^i.val)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ]
    simp only [List.map_cons,List.map_map,Function.comp_def,ev,List.sum_cons,Fin.val_zero,
      Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one,ih]
    have e : (fun i : Fin n => f i.succ*x^i.succ.val)=(fun i=> (f i.succ*x^i.val)*x) := by
      funext i
      change _=_
      rw [Fin.val_succ,Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_assoc]
    rw [e,sum_map_mul_right]
    grind only

theorem vandermonde_left_injective {n : Nat} (b f : Fin n → F)
    (hb : Function.Injective b)
    (h : ∀ j,((List.finRange n).map (fun i => f i*(b j)^i.val)).sum=0) :
    ∀ i,f i=0 := by
  let p := (List.finRange n).map f
  let nodes := (List.finRange n).map b
  have nd : nodes.Nodup := by
    unfold nodes
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp
      (fun h h' => h (hb h'))
  have len : p.length≤ nodes.length := by simp [p,nodes]
  have hroots (z : F) (hz : z∈ nodes) : ev z p=0 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact (ev_finRange n f (b j)).trans (h j)
  have all := many_zero_evals_force_all_coeff_zero p nodes nd len hroots
  intro i
  exact all (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

end VandermondeKernel

section SparseLaurent

local instance cubicBoundNatCast4 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

theorem sum_filter_zeros {A : Type} (ps : List A) (p : A → Bool) (f : A → F)
    (h : ∀ a∈ ps, p a=false → f a=0) :
    ((ps.filter p).map f).sum=(ps.map f).sum := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    cases e : p a with
    | false =>
      simp only [List.filter_cons,e,List.map_cons,List.sum_cons,
        h a List.mem_cons_self e]
      grind only
    | true => simp only [List.filter_cons,e,if_true,List.map_cons,List.sum_cons,ht]

omit [Lean.Grind.Field F] in
theorem degreeTotal_le (ps : List (List F)) (K : Nat) (h : ∀ p∈ ps,p.length≤ K) :
    degreeTotal ps≤ ps.length*(K-1) := by
  induction ps with
  | nil => simp [degreeTotal]
  | cons p ps ih =>
    have b := h p List.mem_cons_self
    have ht := ih (fun q hq=>h q (List.mem_cons_of_mem p hq))
    change (p.length-1)+degreeTotal ps≤ (ps.length+1)*(K-1)
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem finRange_get (ps : List α) :
    ((List.finRange ps.length).map (fun i => ps[i.val]))=ps := by
  simp [List.finRange,Function.comp_def]

theorem sparse_laurent_grid_rank {L : Nat}
    (Q : Fin L → List F) (a1 a2 : F) (m K R S2 : Nat)
    (pos : List (Nat×Nat)) (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (h2 : a2≠ 0)
    (hdeg : ∀ j,(Q j).length≤ K) (hpowers : Function.Injective fun j : Fin L => a2^j.val)
    (hpos : pos.Nodup) (hms : S2≤ m) (hcard : (K-1)*L< pos.length)
    (hb : ∀ t∈ pos,t.1< R ∧ t.2< S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠ 0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A (choices d)=0)
    (h : ∀ r< R,∀ w< S2+L-1,
      ((List.finRange L).map (fun j =>
        ev (gridNode m (r,w)) (Q j)*(a1^r*a2^w)^j.val)).sum=0) :
    ∀ j,∀ a∈ Q j,a=0 := by
  classical
  let keep := fun j : Fin L => decide (dpTrim (Q j)≠[])
  let act := (List.finRange L).filter keep
  by_cases e : act=[]
  · intro j
    apply dpTrim_empty_means_zero
    apply Classical.byContradiction
    intro hn
    have b : keep j=true := decide_eq_true hn
    have p : j∈ act := List.mem_filter.mpr ⟨List.mem_finRange j,b⟩
    simp [e] at p
  let d := act.length
  have dPos : 0< d := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp e)
  have dLe : d≤ L := by
    simpa [d,act] using List.length_filter_le keep (List.finRange L)
  let pick := fun i : Fin d => act[i.val]
  let ell := fun i : Fin d => (pick i).val
  let col := fun i : Fin d => dpTrim (Q (pick i))
  have pm (i : Fin d) : pick i∈ act := List.getElem_mem _
  have on (i : Fin d) : col i≠[] := of_decide_eq_true (List.mem_filter.mp (pm i)).2
  have nc (i : Fin d) : LeadNonzero (col i) := dpTrim_lead (Q (pick i)) (on i)
  have ad : act.Nodup := (List.filter_sublist (p:=keep)).nodup (List.nodup_finRange L)
  have pickInj : Function.Injective pick := by
    intro i j he
    apply Fin.ext
    apply (List.getElem?_inj i.isLt ad).mp
    have hi : some (pick i)=act[i.val]? :=
      (List.some_getElem_eq_getElem?_iff i.isLt).mpr True.intro
    have hj : some (pick j)=act[j.val]? :=
      (List.some_getElem_eq_getElem?_iff j.isLt).mpr True.intro
    exact hi.symm.trans ((congrArg Option.some he).trans hj)
  have hnV : Function.Injective fun i : Fin d => a2^(ell i) := by
    intro i j eq
    exact pickInj (hpowers eq)
  have hw0 : numericDet (fun i j : Fin d => (a2^(ell j))^i.val) (choices d)≠ 0 := by
    intro equiv
    obtain ⟨v,⟨j,hj⟩,hv⟩ := hleft d _ equiv
    exact hj (vandermonde_left_injective (fun j=>a2^(ell j)) v hnV hv j)
  have wh : width col≤ pos.length := by
    have bound : degreeTotal ((List.finRange d).map col)≤
        ((List.finRange d).map col).length*(K-1) := by
      apply degreeTotal_le
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      exact Nat.le_trans (dpTrim_len (Q (pick i))) (hdeg (pick i))
    simp only [List.length_map,List.length_finRange] at bound
    have dl := Nat.mul_le_mul_right (K-1) dLe
    unfold width
    rw [Nat.mul_comm (K-1) L] at hcard
    omega
  have newH : ∀ r< R,∀ w< S2+d-1,
      ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (col j)*(a1^r*a2^w)^(ell j))).sum=0 := by
    intro r hr w hw
    let f := fun j : Fin L => ev (gridNode m (r,w)) (Q j)*(a1^r*a2^w)^j.val
    have zero : ∀ a∈ List.finRange L, keep a=false → f a=0 := by
      intro a _ hk
      have z : dpTrim (Q a)=[] := by
        apply Classical.byContradiction
        intro uz
        have c : keep a=true := decide_eq_true uz
        rw [c] at hk
        contradiction
      have e : ev (gridNode m (r,w)) (Q a)=0 := by
        rw [←dpTrim_ev (Q a) _,z,ev]
      simp [f,e,Lean.Grind.Semiring.zero_mul]
    have filt := sum_filter_zeros (List.finRange L) keep f zero
    have step : ((List.finRange d).map (fun j =>
        ev (gridNode m (r,w)) (col j)*(a1^r*a2^w)^(ell j))).sum=(act.map f).sum := by
      have nil : ((List.finRange d).map pick)=act := finRange_get act
      rw [←nil,List.map_map]
      simp only [Function.comp_def,col,ell,f,dpTrim_ev]
    rw [step]
    exact filt.trans (h r hr w (by omega))
  have contra := laurent_grid_rank_obstruction (⟨0,dPos⟩ : Fin d) col ell a1 a2 m R S2 pos
      (choices d) hnat h1 h2 nc hpos hms wh hb hw0 (hker d) newH
  exact False.elim contra

end SparseLaurent

def pascalChoose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => pascalChoose n k + pascalChoose n (k+1)

theorem pascal_recurrence (n k : Nat) :
    ((k+1:Nat):Int)*(pascalChoose n (k+1):Int) =
      ((n:Int)-(k:Int))*(pascalChoose n k:Int) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide +kernel
    | succ k => simp [pascalChoose]
  | succ n ih =>
    cases k with
    | zero =>
      have e := ih 0
      simp only [pascalChoose,Int.natCast_add,Int.natCast_zero,Int.natCast_one] at e ⊢
      grind only
    | succ k =>
      have e1 := ih k
      have e2 := ih (k+1)
      simp only [pascalChoose,Int.natCast_add,Int.natCast_one] at e1 e2 ⊢
      change ((k:Int)+1+1)*((pascalChoose n (k+1):Int)+(pascalChoose n (k+1+1):Int))=
        ((n:Int)+1-((k:Int)+1))*((pascalChoose n k:Int)+(pascalChoose n (k+1):Int))
      grind only

section BinomialRank

local instance cubicBoundNatCast5 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast6 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

def binPoly : Nat → List F
  | 0 => [1]
  | k+1 => dpscale (((k+1:Nat):F)⁻¹)
      (dpmul [-(k:F),1] (binPoly k))

theorem binPoly_len (k : Nat) : (binPoly k : List F).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hx : (binPoly k:List F)≠[] := by intro e; simp [e] at ih
    simp only [binPoly,dpscale,List.length_map]
    rw [len_dpmul [-(k:F),1] _ (by simp) hx,ih]
    simp only [List.length_cons,List.length_nil]
    omega

theorem binPoly_leading (k : Nat) (hn : Function.Injective fun n : Nat => (n:F)) :
    leading (binPoly k: List F)≠ 0 := by
  induction k with
  | zero => exact fun e=>Lean.Grind.Field.zero_ne_one e.symm
  | succ k ih =>
    have hlen := (binPoly_len k : (binPoly k:List F).length=k+1)
    have hne : (binPoly k:List F)≠[] := by intro h; simp [h] at hlen
    rw [binPoly,leading_dpscale,leading_dpmul _ _ (by simp) hne]
    have ez : leading ([-(k:F),1]:List F)=1 := rfl
    rw [ez,Lean.Grind.Semiring.one_mul]
    have q : ((k+1:Nat):F)≠ 0 := by
      intro z
      have e := hn (z.trans Lean.Grind.Semiring.natCast_zero.symm)
      omega
    intro e
    rcases Lean.Grind.Field.of_mul_eq_zero e with e|e
    · exact q (Lean.Grind.Field.inv_eq_zero_iff.mp e)
    · exact ih e

theorem binPoly_nat_eval (n k : Nat) (hn : Function.Injective fun a : Nat => (a:F)) :
    ev (n:F) (binPoly k)=(pascalChoose n k:F) := by
  induction k with
  | zero =>
    simp only [binPoly,ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero,pascalChoose,Lean.Grind.Semiring.natCast_one]
  | succ k ih =>
    have q : ((k+1:Nat):F)≠ 0 := by
      intro z
      have e := hn (z.trans Lean.Grind.Semiring.natCast_zero.symm)
      omega
    have lin : ev (n:F) [-(k:F),1]=(n:F)-(k:F) := by
      simp only [ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero,Lean.Grind.Semiring.mul_one]
      grind only
    have h := congrArg (fun a : Int => (a:F)) (pascal_recurrence n k)
    simp only [Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_natCast] at h
    rw [binPoly,ev_dpscale,ev_dpmul,lin,ih,←h,←Lean.Grind.Semiring.mul_assoc,
      Lean.Grind.Field.inv_mul_cancel q,Lean.Grind.Semiring.one_mul]

def binCombo : (n : Nat) → (Fin n → F) → List F
  | 0,_ => []
  | n+1,w => dpadd (binCombo n (fun i=>w i.castSucc)) (dpscale (w (Fin.last n)) (binPoly n))

theorem binCombo_len (n : Nat) (w : Fin n → F) : (binCombo n w).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binCombo,len_dpadd,dpscale,List.length_map,binPoly_len,ih]
    omega

theorem leading_eq_zero_if_coeff_zero (p : List F) (h : ∀ a∈ p,a=0) : leading p=0 := by
  cases z : p.getLast? with
  | none => simp [leading,z]
  | some a =>
    obtain ⟨ys,e⟩ := List.getLast?_eq_some_iff.mp z
    have hz : a∈ p := by simp [e]
    simpa [leading,z] using h a hz

theorem binCombo_independent (n : Nat) (w : Fin n → F)
    (hn : Function.Injective fun a : Nat => (a:F))
    (h : ∀ x,ev x (binCombo n w)=0) :
    ∀ i,w i=0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let p := binCombo (n+1) w
    let nds := (List.range (n+1)).map (fun a : Nat => (a:F))
    have nd : nds.Nodup := by
      unfold nds
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
        (fun z e => z (hn e))
    have hl : p.length≤ nds.length := by simp [p,nds,binCombo_len]
    have hp : ∀ a∈ p,a=0 := many_zero_evals_force_all_coeff_zero p nds nd hl (fun x _ => h x)
    have lead := leading_eq_zero_if_coeff_zero p hp
    have small : (binCombo n (fun i=>w i.castSucc)).length<
        (dpscale (w (Fin.last n)) (binPoly n)).length := by
      simp [binCombo_len,dpscale,binPoly_len]
    change leading (binCombo (n+1) w)=0 at lead
    rw [binCombo,leading_dpadd_right _ _ small,leading_dpscale] at lead
    have w0 : w (Fin.last n)=0 := (Lean.Grind.Field.of_mul_eq_zero lead).resolve_right (binPoly_leading n hn)
    have old : ∀ x,ev x (binCombo n (fun i=>w i.castSucc))=0 := by
      intro x
      have all := h x
      rw [binCombo,ev_dpadd,ev_dpscale,w0,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero] at all
      exact all
    have low := ih (fun i=>w i.castSucc) old
    exact fun i => Fin.lastCases w0 (fun j=>low j) i

theorem field_list_sum_append {A : Type} (f : A → F) (a b : List A) :
    ((a++b).map f).sum=(a.map f).sum+(b.map f).sum := by
  induction a with
  | nil => simp only [List.nil_append,List.map_nil,List.sum_nil]; grind only
  | cons t ts ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih]
    grind only

theorem ev_binCombo (n : Nat) (w : Fin n → F) (x : F) :
    ev x (binCombo n w)=((List.finRange n).map (fun i=>w i*ev x (binPoly i.val))).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binCombo,ev_dpadd,ev_dpscale,ih,List.finRange_succ_last,field_list_sum_append]
    simp only [List.map_map,Function.comp_def,Fin.val_castSucc,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil,Lean.Grind.Semiring.add_zero,Fin.val_last]

theorem laurent_pascal_matrix_rows_independent {K L : Nat}
    (coef : Fin K → Fin L → F) (a1 a2 : F) (m R S2 : Nat)
    (pos : List (Nat×Nat)) (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (h2 : a2≠ 0) (hpow : Function.Injective fun j : Fin L=>a2^j.val)
    (hpos : pos.Nodup) (hms : S2≤ m) (hcard : (K-1)*L< pos.length)
    (hb : ∀ t∈ pos,t.1< R ∧ t.2< S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠ 0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A (choices d)=0)
    (h : ∀ r< R,∀ w< S2+L-1,
      ((List.finRange L).map (fun j =>
        (((List.finRange K).map (fun i =>
          coef i j*(pascalChoose (r*m+w) i.val:F))).sum)*(a1^r*a2^w)^j.val)).sum=0) :
    ∀ i j,coef i j=0 := by
  let Q := fun j : Fin L=>binCombo K (fun i=>coef i j)
  have hQ : ∀ r< R,∀ w< S2+L-1,
      ((List.finRange L).map (fun j=>ev (gridNode m (r,w)) (Q j)*(a1^r*a2^w)^j.val)).sum=0 := by
    intro r hr w hw
    change ((List.finRange L).map (fun j=>
      ev ((r*m+w:Nat):F) (binCombo K (fun i=>coef i j))*(a1^r*a2^w)^j.val)).sum=0
    simp only [ev_binCombo,binPoly_nat_eval _ _ hnat]
    exact h r hr w hw
  have hLen (j : Fin L) : (Q j).length≤ K := Nat.le_of_eq (binCombo_len K _)
  have result := sparse_laurent_grid_rank Q a1 a2 m K R S2 pos choices hnat h1 h2 hLen
    hpow hpos hms hcard hb hleft hker hQ
  intro i j
  apply binCombo_independent K (fun i=>coef i j) hnat _ i
  intro x
  have ev0 (p : List F) (hh : ∀ a∈ p,a=0) : ev x p=0 := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      rw [ev,hh a List.mem_cons_self,ih (fun z hz=>hh z (List.mem_cons_of_mem a hz)),
        Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
  exact ev0 (Q j) (result j)

end BinomialRank

theorem pascalChoose_unique (choose : Nat → Nat → Nat)
    (h0 : ∀ n,choose n 0=1) (hz : ∀ k,choose 0 (k+1)=0)
    (hs : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1)) :
    ∀ n k,choose n k=pascalChoose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => exact h0 _
    | succ k => exact hz _
  | succ n ih =>
    intro k
    cases k with
    | zero => exact h0 _
    | succ k => rw [hs,ih,ih,pascalChoose]

section RawRows

local instance cubicBoundNatCast7 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

def rowsRaw (K L : Nat) : List (Fin K×Fin L) :=
  (List.finRange L).flatMap (fun j => (List.finRange K).map (fun i=>(i,j)))

theorem grouped_row_sum (K L : Nat) (choose : Nat→ Nat→ Nat)
    (coef : Fin K → Fin L → F) (x : Nat) (b : F) :
    ((rowsRaw K L).map (fun q => coef q.1 q.2*(choose x q.1.val:F)*b^q.2.val)).sum =
      ((List.finRange L).map (fun j =>
        (((List.finRange K).map (fun i=>coef i j*(choose x i.val:F))).sum)*b^j.val)).sum := by
  have lem (js : List (Fin L)) :
      ((js.flatMap (fun j => (List.finRange K).map (fun i=>(i,j)))).map
        (fun q => coef q.1 q.2*(choose x q.1.val:F)*b^q.2.val)).sum =
        (js.map (fun j=>(((List.finRange K).map (fun i=>coef i j*(choose x i.val:F))).sum)*b^j.val)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons,field_list_sum_append,ih]
      simp only [List.map_map,Function.comp_def,List.map_cons,List.sum_cons,sum_map_mul_right]
  exact lem _

theorem laurent_raw_matrix_rows_independent {K L : Nat}
    (choose : Nat→ Nat→ Nat) (coef : Fin K → Fin L → F)
    (choose0 : ∀ n,choose n 0=1) (chooseEmpty : ∀ k,choose 0 (k+1)=0)
    (chooseStep : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1))
    (a1 a2 : F) (m R S2 : Nat) (pos : List (Nat×Nat)) (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (h2 : a2≠ 0) (hpow : Function.Injective fun j : Fin L=>a2^j.val)
    (hpos : pos.Nodup) (hms : S2≤ m) (hcard : (K-1)*L< pos.length)
    (hb : ∀ t∈ pos,t.1< R ∧ t.2< S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠ 0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) → numericDet A (choices d)=0)
    (h : ∀ r< R,∀ w< S2+L-1,
      ((rowsRaw K L).map (fun q => coef q.1 q.2*(choose (r*m+w) q.1.val:F)*
         (a1^r*a2^w)^q.2.val)).sum=0) :
    ∀ i j,coef i j=0 := by
  apply laurent_pascal_matrix_rows_independent coef a1 a2 m R S2 pos choices hnat h1 h2 hpow
    hpos hms hcard hb hleft hker
  intro r hr w hw
  have d := h r hr w hw
  rw [grouped_row_sum] at d
  have eq := pascalChoose_unique choose choose0 chooseEmpty chooseStep
  simpa only [eq] using d

end RawRows

end CubicSyntheticRoots

namespace CubicCanonicalNorm
open Lean.Grind
local instance cubicBoundIntCast8 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
section DeterminantOrientation

variable {F : Type} [Lean.Grind.Field F]

noncomputable def inverseChoice {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (j : Fin n) : Fin n :=
  Classical.choose (p.surj j)

theorem inverse_choice_right {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (j : Fin n) :
    p.fn (inverseChoice p j)=j := Classical.choose_spec (p.surj j)

theorem inverse_choice_left {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) (i : Fin n) :
    inverseChoice p (p.fn i)=i := by
  apply p.inj
  exact inverse_choice_right p (p.fn i)

noncomputable def castSignedChoice {n : Nat} (p : CubicPermutationWindow.SignedPermutation n) :
    CubicSyntheticRoots.SignedChoice F n :=
  ⟨inverseChoice p,(p.sign:F)⟩

theorem perm_product {A : Type} (f : A→ F) {xs ys : List A} (h : xs.Perm ys) :
    (xs.map f).prod=(ys.map f).prod := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap x y zs => simp only [List.map_cons,List.prod_cons]; grind only
  | trans a b u v => exact u.trans v

theorem column_choice_equals_row_choice {n : Nat} (M : Fin n→ Fin n→ F)
    (p : CubicPermutationWindow.SignedPermutation n) :
    CubicSyntheticRoots.numericChoice M (castSignedChoice p) =
      (p.sign:F)*((List.finRange n).map (fun i=>M i (p.fn i))).prod := by
  have v := perm_product (fun j=>M (inverseChoice p j) j) (CubicPermutationWindow.finRange_perm p)
  have e : ((List.finRange n).map (fun j=>M (inverseChoice p j) j)).prod =
      ((List.finRange n).map (fun i=>M i (p.fn i))).prod := by
    simpa only [List.map_map,Function.comp_def,inverse_choice_left] using v.symm
  simp only [CubicSyntheticRoots.numericChoice,castSignedChoice,e]

def rawLaurentArray {n : Nat} (coef : Fin n→ Fin n→ Int) (ell r w : Fin n→ Nat)
    (U alpha : F) (i j : Fin n) : F :=
  (coef i j:F)*U^(ell i*r j)*alpha^(ell i*w j)

end DeterminantOrientation
end CubicCanonicalNorm

namespace CubicNumericActualDet

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws CubicDeterminantColumnLaws
local instance cubicBoundIntCast9 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

noncomputable def completeChoices (F : Type) [Lean.Grind.Field F] (n : Nat) :
    List (CubicSyntheticRoots.SignedChoice F n) :=
  (completePerms n).map CubicCanonicalNorm.castSignedChoice

theorem valid_word_term_eq {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n))
    (h : xs∈ enumPermLists n) :
    ((listPermutation xs h).sign:F)*
      ((List.finRange n).map (fun i=>M i ((listPermutation xs h).fn i))).prod =
      rowWordTerm M xs := by
  unfold rowWordTerm
  have id : ((List.finRange n).map (fun i=>M i ((listPermutation xs h).fn i))) =
      ((List.finRange n).map (fun i=>M i (xs[i.val]?.getD i))) := by
    apply List.map_congr_left
    intro i im
    have il : i.val< xs.length := by rw [enum_perm_len xs h]; exact i.isLt
    rw [List.getElem?_eq_getElem il,Option.getD_some]
    rfl
  rw [id]
  rfl

theorem complete_numeric_det_eq {n : Nat} (M : Fin n→ Fin n→ F) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=listDet M := by
  unfold CubicSyntheticRoots.numericDet completeChoices completePerms listDet
  simp only [List.map_map,Function.comp_def,CubicCanonicalNorm.column_choice_equals_row_choice]
  apply congrArg (fun xs : List F=>xs.sum)
  have e : ((enumPermLists n).attach.map (fun x =>
      ((listPermutation x.val x.property).sign:F)*
      ((List.finRange n).map (fun i=>M i ((listPermutation x.val x.property).fn i))).prod)) =
      ((enumPermLists n).attach.map (fun x=>rowWordTerm M x.val)) := by
    apply List.map_congr_left
    intro xs hx
    exact valid_word_term_eq M xs.val xs.property
  rw [e]
  have h := congrArg (List.map (rowWordTerm M)) (List.attach_map_subtype_val (enumPermLists n))
  simpa only [List.map_map,Function.comp_def] using h

theorem complete_numeric_det_equal_rows {n : Nat} (M : Fin n→ Fin n→ F) (i j : Fin n)
    (ij : i≠ j) (two : (2:F)≠ 0) (h : ∀ k,M i k=M j k) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_equal_row_zero M i j ij two h

theorem complete_numeric_det_equal_columns {n : Nat} (M : Fin n→ Fin n→ F) (i j : Fin n)
    (ij : i≠ j) (two : (2:F)≠ 0) (h : ∀ k,M k i=M k j) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_equal_columns_zero M i j ij two h

theorem complete_numeric_det_row_scaled_zero {n : Nat} (v : Fin n→ F) (M : Fin n→ Fin n→ F)
    (h : CubicSyntheticRoots.numericDet M (completeChoices F n)=0) :
    CubicSyntheticRoots.numericDet (fun i j=>v i*M i j) (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq] at h ⊢
  exact canonical_det_scaled_zero v M h

theorem complete_numeric_det_right_null {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F)
    (two : (2:F)≠ 0) (nv : ∃ i,v i≠ 0)
    (h : ∀ i,((List.finRange n).map (fun j=>M i j*v j)).sum=0) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  apply canonical_det_right_null_zero M v two nv
  intro i
  simpa only [finiteWeightedCols,Lean.Grind.CommSemiring.mul_comm] using h i

theorem complete_numeric_det_left_relation_zero {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F)
    (two : (2:F)≠ 0) (nv : ∃ i,v i≠ 0)
    (h : ∀ j,((List.finRange n).map (fun i=>v i*M i j)).sum=0) :
    CubicSyntheticRoots.numericDet M (completeChoices F n)=0 := by
  rw [complete_numeric_det_eq]
  exact canonical_det_left_null_zero M v two nv h

end CubicNumericActualDet

namespace CubicDeterminantPivot

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws
local instance cubicBoundIntCast10 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

theorem map_insertIdx_preserved {A B : Type} (f : A→ B) (xs : List A) (i : Nat) (a : A) :
    (xs.insertIdx i a).map f=(xs.map f).insertIdx i (f a) := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.insertIdx_succ_cons,List.map_cons,ih]

theorem enumerate_commutes_map {A B : Type} (f : A→ B) (xs : List A) :
    enumerate (xs.map f)=(enumerate xs).map (fun t=>t.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,enumerate,ih,List.flatMap_map,List.map_flatMap,List.length_map,
      List.map_map,Function.comp_def,map_insertIdx_preserved]

theorem inversions_succ_map {n : Nat} (xs : List (Fin n)) :
    inversions (xs.map Fin.succ)=inversions xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [inversions,List.filter_map,Function.comp_def,ih]

theorem wordSign_zero_succ {n : Nat} (xs : List (Fin n)) :
    wordSign (0::xs.map Fin.succ)=wordSign xs := by
  have hz : (xs.map Fin.succ).filter (fun _=>false)=[] := List.filter_eq_nil_iff.mpr (by simp)
  simp [wordSign,inversions,inversions_succ_map,hz]

section Algebra

variable {F : Type} [Lean.Grind.Field F]

def tailMatrix {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (i j : Fin n) : F := M i.succ j.succ

theorem term_head_zero {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (xs : List (Fin n))
    (hx : xs∈ enumPermLists n) :
    rowWordTerm M (0::xs.map Fin.succ)=M 0 0*rowWordTerm (tailMatrix M) xs := by
  have e : ((List.finRange n).map (fun i =>
      M i.succ (((0::xs.map Fin.succ)[i.succ.val]?).getD i.succ))) =
      ((List.finRange n).map (fun i =>tailMatrix M i ((xs[i.val]?).getD i))) := by
    apply List.map_congr_left
    intro i hi
    have id : i.val< xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    simp [Fin.val_succ, List.getElem?_map,List.getElem?_eq_getElem id,tailMatrix]
  simp only [rowWordTerm,wordSign_zero_succ,List.finRange_succ,List.map_cons,List.map_map,
    Function.comp_def,List.prod_cons,Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,e]
  grind only

theorem zero_factor_kills_term {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n)) (i : Fin n)
    (h : M i ((xs[i.val]?).getD i)=0) : rowWordTerm M xs=0 := by
  unfold rowWordTerm
  have p := product_perm (fun k : Fin n=>M k (xs[k.val]?.getD k)) (List.perm_cons_erase (List.mem_finRange i))
  simp only [List.map_cons,List.prod_cons,h,Lean.Grind.Semiring.zero_mul] at p
  rw [p,Lean.Grind.Semiring.mul_zero]

theorem term_other_zero {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (xs : List (Fin n))
    (hx : xs∈ enumPermLists n) (j : Nat) (hpos : 0< j) (hsize : j< n+1)
    (hz : ∀ i : Fin (n+1), i≠ 0 → M i 0=0) :
    rowWordTerm M ((xs.map Fin.succ).insertIdx j 0)=0 := by
  let i : Fin (n+1) := ⟨j,hsize⟩
  have t : j≤ (xs.map Fin.succ).length := by rw [List.length_map,enum_perm_len xs hx]; omega
  apply zero_factor_kills_term M _ i
  change M i (((xs.map Fin.succ).insertIdx j 0)[j]?.getD i)=0
  rw [List.getElem?_insertIdx_self,if_pos t,Option.getD_some]
  exact hz i (fun e=>Nat.ne_of_gt hpos (congrArg Fin.val e))

theorem head_insertion_sum {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (xs : List (Fin n))
    (hx : xs∈ enumPermLists n) (hz : ∀ i : Fin (n+1),i≠ 0 → M i 0=0) :
    ((List.range ((xs.map Fin.succ).length+1)).map (fun j=>
      rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum =
      M 0 0*rowWordTerm (tailMatrix M) xs := by
  rw [List.length_map,enum_perm_len xs hx,List.range_succ_eq_map,List.map_cons,List.sum_cons]
  change rowWordTerm M (0::xs.map Fin.succ)+
    (((List.range n).map Nat.succ).map (fun j=>rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum=_
  have h0 : (((List.range n).map Nat.succ).map (fun j=>rowWordTerm M ((xs.map Fin.succ).insertIdx j 0))).sum=0 := by
    apply sum_map_all_zero
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact term_other_zero M xs hx (k+1) (Nat.succ_pos k)
      (Nat.succ_lt_succ (List.mem_range.mp hk)) hz
  rw [h0,Lean.Grind.Semiring.add_zero,term_head_zero M xs hx]

theorem field_sum_append {T : Type} (xs ys : List T) (f : T→ F) :
    ((xs++ys).map f).sum=(xs.map f).sum+(ys.map f).sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.map_nil,List.sum_nil]; grind only
  | cons a xs ih =>
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih]
    grind only

theorem field_sum_flatMap {T J : Type} (xs : List T) (f : T→ List J) (g : J→ F) :
    ((xs.flatMap f).map g).sum=(xs.map (fun x=>((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,field_sum_append,List.map_cons,List.sum_cons,ih]

theorem det_first_column_pivot {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F)
    (hz : ∀ i : Fin (n+1),i≠ 0 → M i 0=0) :
    listDet M=M 0 0*listDet (tailMatrix M) := by
  unfold listDet enumPermLists
  rw [List.finRange_succ,enumerate,enumerate_commutes_map,List.flatMap_map,field_sum_flatMap,
    ←sum_map_mul_left]
  apply congrArg (fun xs : List F=>xs.sum)
  apply List.map_congr_left
  intro xs hx
  simpa only [List.map_map,Function.comp_def] using head_insertion_sum M xs hx hz

end Algebra

end CubicDeterminantPivot

namespace CubicRankSelect

open Lean.Grind

def fsum {F : Type} [Lean.Grind.Semiring F] : (n : Nat) → (Fin n → F) → F
  | 0,_ => 0
  | n+1,f => f 0+fsum n (fun i => f i.succ)

section Algebra

variable {F : Type} [Lean.Grind.Field F]

theorem fsum_zero_each (n : Nat) : fsum n (fun _ : Fin n => (0:F))=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum,ih,Lean.Grind.Semiring.add_zero]

theorem fsum_sub (n : Nat) (f g : Fin n → F) :
    fsum n (fun i => f i-g i)=fsum n f-fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind only
  | succ n ih =>
    simp only [fsum,ih]
    grind only

theorem fsum_mul_left (n : Nat) (f : Fin n → F) (a : F) :
    fsum n (fun i => a*f i)=a*fsum n f := by
  induction n with
  | zero => simp only [fsum,Lean.Grind.Semiring.mul_zero]
  | succ n ih =>
    simp only [fsum,ih]
    grind only

theorem fsum_mul_right (n : Nat) (f : Fin n → F) (a : F) :
    fsum n (fun i => f i*a)=fsum n f*a := by
  induction n with
  | zero => simp only [fsum,Lean.Grind.Semiring.zero_mul]
  | succ n ih =>
    simp only [fsum,ih]
    grind only

def combo {n : Nat} {C : Type} (A : Fin n → C → F) (w : Fin n → F) (j : C) : F :=
  fsum n (fun i => w i * A i j)

def RowsIndependent {n : Nat} {C : Type} (A : Fin n → C → F) : Prop :=
  ∀ w : Fin n → F, (∀ j, combo A w j=0) → ∀ i, w i=0

def tailRows {n : Nat} {C : Type} (A : Fin (n+1) → C → F) : Fin n → C → F :=
  fun i j => A i.succ j

theorem combo_succ {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (w : Fin (n+1) → F) (j : C) :
    combo A w j=w 0 * A 0 j+combo (tailRows A) (fun i => w i.succ) j := rfl

theorem combo_zero_rows {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (h : ∀ i, A i j=0) : combo A w j=0 := by
  unfold combo
  have e : (fun i => w i*A i j) = fun _ => 0 := by
    funext i
    rw [h i,Lean.Grind.Semiring.mul_zero]
  rw [e,fsum_zero_each]

theorem combo_zero_coeff {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (h : ∀ i, w i=0) : combo A w j=0 := by
  unfold combo
  have e : (fun i => w i*A i j) = fun _ => 0 := by
    funext i
    rw [h i,Lean.Grind.Semiring.zero_mul]
  rw [e,fsum_zero_each]

theorem combo_scale_coeff {n : Nat} {C : Type} (A : Fin n → C → F)
    (w : Fin n → F) (j : C) (a : F) :
    combo A (fun i => a*w i) j=a*combo A w j := by
  unfold combo
  have e : (fun i => (a*w i)*A i j) = fun i => a*(w i*A i j) := by
    funext i
    rw [Lean.Grind.Semiring.mul_assoc]
  rw [e,fsum_mul_left]

def elimRows {n : Nat} {C : Type} (A : Fin (n+1) → C → F) (pivot : C) : Fin n → C → F :=
  fun i j => A 0 pivot*A i.succ j-A i.succ pivot*A 0 j

theorem elimRows_zero_at_pivot {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (pivot : C) (i : Fin n) : elimRows A pivot i pivot=0 := by
  unfold elimRows
  grind only

theorem elim_combo {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (pivot j : C) (w : Fin n → F) :
    combo (elimRows A pivot) w j =
      A 0 pivot*combo (tailRows A) w j-combo (tailRows A) w pivot*A 0 j := by
  unfold combo elimRows tailRows
  have f : (fun i : Fin n => w i * (A 0 pivot*A i.succ j-A i.succ pivot*A 0 j)) =
      (fun i : Fin n => A 0 pivot*(w i*A i.succ j)-(w i*A i.succ pivot)*A 0 j) := by
    funext i
    grind only
  rw [f,fsum_sub,fsum_mul_left,fsum_mul_right]

theorem exists_pivot_nonzero {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (ha : RowsIndependent A) : ∃ c : C, A 0 c≠ 0 := by
  apply Classical.byContradiction
  intro h
  have z (j : C) : A 0 j=0 := by
    apply Classical.byContradiction
    intro e
    exact h ⟨j,e⟩
  let w : Fin (n+1) → F := Fin.cases 1 (fun _ => 0)
  have hC (j : C) : combo A w j=0 := by
    rw [combo_succ,z]
    change (1:F)*0+combo (tailRows A) (fun _ => 0) j=0
    rw [combo_zero_coeff _ _ _ (fun _ => rfl),Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
  have bad := ha w hC 0
  change (1:F)=0 at bad
  exact Lean.Grind.Field.zero_ne_one bad.symm

theorem elim_rows_independent {n : Nat} {C : Type} (A : Fin (n+1) → C → F)
    (ha : RowsIndependent A) (pivot : C) (hp : A 0 pivot≠ 0) :
    RowsIndependent (fun i : Fin n => fun j : {c : C // c≠ pivot} => elimRows A pivot i j.1) := by
  intro v hv i
  let L := combo (tailRows A) v pivot
  let w : Fin (n+1)→ F := Fin.cases (-L) (fun k => A 0 pivot*v k)
  have h0 (j : C) : combo (elimRows A pivot) v j=0 := by
    by_cases hj : j=pivot
    · subst j
      exact combo_zero_rows _ _ _ (fun k=>elimRows_zero_at_pivot A pivot k)
    · exact hv ⟨j,hj⟩
  have e (j : C) : combo A w j=combo (elimRows A pivot) v j := by
    rw [combo_succ,elim_combo]
    change (-L)*A 0 j+combo (tailRows A) (fun k=>A 0 pivot*v k) j=_
    rw [combo_scale_coeff]
    change (-L)*A 0 j+_ = _-L*A 0 j
    grind only
  have zero := ha w (fun j => (e j).trans (h0 j)) i.succ
  change A 0 pivot*v i=0 at zero
  exact (Lean.Grind.Field.of_mul_eq_zero zero).resolve_left hp

theorem choose_square_columns (n : Nat) (C : Type) (A : Fin n → C → F)
    (hA : RowsIndependent A) :
    ∃ cols : Fin n → C, Function.Injective cols ∧
        RowsIndependent (fun i : Fin n => fun j : Fin n => A i (cols j)) := by
  induction n generalizing C with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro a
      exact Fin.elim0 a
    · intro w h i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p,hp⟩ := exists_pivot_nonzero A hA
    let C0 := {c : C // c≠ p}
    let E : Fin n → C0 → F := fun i j => elimRows A p i j.1
    have hE : RowsIndependent E := elim_rows_independent A hA p hp
    obtain ⟨tail,htinj,hTail⟩ := ih C0 E hE
    let cols : Fin (n+1)→ C := Fin.cases p (fun i=> (tail i).1)
    refine ⟨cols,?_,?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases (fun _ => rfl) ?_ j
        intro j e
        change p=(tail j).1 at e
        exact False.elim ((tail j).2 e.symm)
      · intro i j
        refine Fin.cases ?_ ?_ j
        · intro e
          change (tail i).1=p at e
          exact False.elim ((tail i).2 e)
        · intro j e
          change (tail i).1=(tail j).1 at e
          exact congrArg Fin.succ (htinj (Subtype.ext e))
    · intro w hw i
      let v : Fin n → F := fun j => w j.succ
      have hP : combo A w p=0 := hw 0
      have hJ (j : Fin n) : combo A w (tail j).1=0 := hw j.succ
      have hn (j : Fin n) : combo (fun i k => E i (tail k)) v j=0 := by
        change combo (elimRows A p) v (tail j).1=0
        rw [elim_combo]
        have e0 := hP
        have ej := hJ j
        rw [combo_succ] at e0 ej
        change w 0*A 0 p+combo (tailRows A) v p=0 at e0
        change w 0*A 0 (tail j).1+combo (tailRows A) v (tail j).1=0 at ej
        grind only
      have hv : ∀ k, v k=0 := hTail v hn
      have hfirst : w 0=0 := by
        rw [combo_succ] at hP
        change w 0*A 0 p+combo (tailRows A) v p=0 at hP
        rw [combo_zero_coeff (tailRows A) v p hv,Lean.Grind.Semiring.add_zero] at hP
        exact (Lean.Grind.Field.of_mul_eq_zero hP).resolve_right hp
      exact Fin.cases hfirst (fun j => hv j) i

end Algebra

theorem affine_grid_injective (m r w rr ww : Nat) (hw : w< m) (hww : ww< m)
    (h : r*m+w=rr*m+ww) : r=rr ∧ w=ww := by
  have hmod := congrArg (fun n : Nat => n%m) h
  change (r*m+w)%m=(rr*m+ww)%m at hmod
  rw [Nat.add_comm (r*m) w,Nat.add_comm (rr*m) ww,Nat.mul_comm r m,
    Nat.mul_comm rr m,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hww] at hmod
  refine ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hw) (by omega),hmod⟩

end CubicRankSelect

namespace CubicDeterminantElimination

open Lean.Grind CubicCompletePermutations CubicDeterminantListLaws CubicDeterminantColumnLaws
  CubicDeterminantPivot CubicRankSelect
local instance cubicBoundIntCast11 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

def flipCols {n : Nat} (M : Fin n→ Fin n→ F) (a b : Fin n) : Fin n→ Fin n→ F :=
  fun i j=>M i (CubicDeterminantListLaws.flip a b j)

theorem flipCols_word_term {n : Nat} (M : Fin n→ Fin n→ F) (xs : List (Fin n))
    (hx : xs∈ enumPermLists n) (a b : Fin n) (ab : a≠ b) :
    rowWordTerm (flipCols M a b) xs= -rowWordTerm M (xs.map (CubicDeterminantListLaws.flip a b)) := by
  rw [rowWordTerm,rowWordTerm,sign_word_flip_values xs hx a b ab,Lean.Grind.Ring.intCast_neg]
  have e : ((List.finRange n).map (fun i=>flipCols M a b i ((xs[i.val]?).getD i))) =
      ((List.finRange n).map (fun i=>M i (((xs.map (CubicDeterminantListLaws.flip a b))[i.val]?).getD i))) := by
    apply List.map_congr_left
    intro i im
    have h : i.val< xs.length := by rw [enum_perm_len xs hx]; exact i.isLt
    simp [flipCols,List.getElem?_map,List.getElem?_eq_getElem h]
  rw [e]
  grind only

theorem flipCols_det_neg {n : Nat} (M : Fin n→ Fin n→ F) (a b : Fin n) (ab : a≠ b) :
    listDet (flipCols M a b)= -listDet M := by
  have ep := sum_perm (rowWordTerm M) (flipped_values_preserve_census a b)
  simp only [List.map_map,Function.comp_def] at ep
  have q : ((enumPermLists n).map (rowWordTerm (flipCols M a b))) =
      ((enumPermLists n).map (fun xs=> -rowWordTerm M (xs.map (CubicDeterminantListLaws.flip a b)))) := by
    apply List.map_congr_left
    intro xs hx
    exact flipCols_word_term M xs hx a b ab
  unfold listDet
  rw [q,sum_negated_words,ep]

omit [Lean.Grind.Field F] in
theorem flipCols_equal {n : Nat} (M : Fin n→ Fin n→ F) (a : Fin n) :
    flipCols M a a=M := by
  funext i j
  unfold flipCols CubicDeterminantListLaws.flip
  by_cases h : j=a <;> simp [h]

theorem flipCols_independent {n : Nat} (M : Fin n→ Fin n→ F) (a b : Fin n)
    (hf : RowsIndependent M) : RowsIndependent (flipCols M a b) := by
  intro v e i
  apply hf v _ i
  intro j
  have z := e (CubicDeterminantListLaws.flip a b j)
  simpa only [combo,flipCols,flip_twice] using z

theorem replace_row_add {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n) (u v : Fin n→ F) :
    listDet (replaceRow M i (fun j=>u j+v j)) =
      listDet (replaceRow M i u)+listDet (replaceRow M i v) := by
  unfold listDet
  rw [←sum_map_add]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  simp only [row_replace_factor]
  grind only

theorem replace_row_smul {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n) (u : Fin n→ F) (c : F) :
    listDet (replaceRow M i (fun j=>c*u j))=c*listDet (replaceRow M i u) := by
  unfold listDet
  rw [←sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro xs _
  simp only [row_replace_factor,Lean.Grind.Semiring.mul_assoc]

def rowEliminationSet {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (c : F)
    (t : Fin (n+1)→ F) (s : List (Fin (n+1))) : Fin (n+1)→ Fin (n+1)→ F :=
  fun i j=>if i∈ s then c*M i j-t i*M 0 j else M i j

theorem row_elimination_det {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F) (c : F)
    (t : Fin (n+1)→ F) (s : List (Fin (n+1)))
    (hn : s.Nodup) (h0 : (0:Fin (n+1))∉ s) (two : (2:F)≠ 0) :
    listDet (rowEliminationSet M c t s)=c^s.length*listDet M := by
  induction s with
  | nil =>
    have z : rowEliminationSet M c t []=M := by funext i j; simp [rowEliminationSet]
    rw [z,List.length_nil,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hn
    have no : (0:Fin (n+1))∉ s := fun e=>h0 (List.mem_cons_of_mem i e)
    have ino : i≠ 0 := fun e=>h0 (by rw [e]; exact List.mem_cons_self)
    let E := rowEliminationSet M c t s
    have q : rowEliminationSet M c t (i::s) =
        replaceRow E i (fun j=>c*E i j+(-t i)*E 0 j) := by
      funext a b
      by_cases e : a=i
      · subst a
        simp [rowEliminationSet,replaceRow,E,hi,no]
        grind only
      · simp [rowEliminationSet,replaceRow,E,e]
    have id : replaceRow E i (E i)=E := by
      funext a b
      by_cases e : a=i
      · subst a; simp [replaceRow]
      · simp [replaceRow,e]
    have same : ∀ b,replaceRow E i (E 0) i b=replaceRow E i (E 0) 0 b := by
      intro b; simp [replaceRow,Ne.symm ino]
    rw [q,replace_row_add,replace_row_smul,replace_row_smul,id,
      canonical_det_equal_row_zero _ _ _ ino two same,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
    change c*listDet (rowEliminationSet M c t s)=_
    rw [ih hs no,List.length_cons,Lean.Grind.Semiring.pow_succ]
    grind only

def tailIndices (n : Nat) : List (Fin (n+1)) := (List.finRange n).map Fin.succ

theorem tail_indices_nodup (n : Nat) : (tailIndices n).Nodup := by
  unfold tailIndices
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange _)).imp (fun h e=>h (Fin.succ_inj.mp e))

theorem zero_not_tail_indices (n : Nat) : (0:Fin (n+1))∉ tailIndices n := by
  intro e
  obtain ⟨i,_,z⟩ := List.mem_map.mp e
  have w := congrArg Fin.val z
  simp at w

theorem tail_indices_mem_succ {n : Nat} (i : Fin n) : i.succ∈ tailIndices n :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem eliminate_first_column_independent {n : Nat} (M : Fin (n+1)→ Fin (n+1)→ F)
    (ind : RowsIndependent M) (hn : M 0 0≠ 0) :
    let E := rowEliminationSet M (M 0 0) (fun i=>M i 0) (tailIndices n)
    RowsIndependent (tailMatrix E) := by
  let E := rowEliminationSet M (M 0 0) (fun i=>M i 0) (tailIndices n)
  have el := elim_rows_independent M ind 0 hn
  have et : (fun i j=>elimRows M 0 i j.succ)=tailMatrix E := by
    funext i j
    simp only [elimRows,tailMatrix,E,rowEliminationSet,tail_indices_mem_succ,if_true]
  change RowsIndependent (tailMatrix E)
  intro v ev i
  apply el v _ i
  intro j
  let k := j.val.pred j.property
  have g : combo (elimRows M 0) v k.succ=0 := by
    change combo (fun i j=>elimRows M 0 i j.succ) v k=0
    rw [et]
    exact ev k
  change combo (elimRows M 0) v j.val=0
  simpa only [k,Fin.succ_pred] using g

theorem determinant_nonzero_of_row_independent (n : Nat) (M : Fin n→ Fin n→ F)
    (two : (2:F)≠ 0) (ind : RowsIndependent M) : listDet M≠ 0 := by
  induction n with
  | zero =>
    have e : listDet M=(1:F) := by
      simp only [listDet,enumPermLists,List.finRange_zero,enumerate,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,rowWordTerm,wordSign,inversions,Int.pow_zero,
        Lean.Grind.Ring.intCast_one,List.prod_nil,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.add_zero]
    rw [e]
    exact Ne.symm Lean.Grind.Field.zero_ne_one
  | succ n ih =>
    obtain ⟨p,hp⟩ := exists_pivot_nonzero M ind
    let P := flipCols M 0 p
    have iP : RowsIndependent P := flipCols_independent M 0 p ind
    have p0 : P 0 0=M 0 p := by simp [P,flipCols,CubicDeterminantListLaws.flip]
    have pq : P 0 0≠ 0 := p0 ▸ hp
    let E := rowEliminationSet P (P 0 0) (fun i=>P i 0) (tailIndices n)
    have e1 := row_elimination_det P (P 0 0) (fun i=>P i 0) (tailIndices n)
      (tail_indices_nodup n) (zero_not_tail_indices n) two
    change listDet E=(P 0 0)^((tailIndices n).length)*listDet P at e1
    have no : ∀ i : Fin (n+1), i≠ 0 → E i 0=0 := by
      intro i
      refine Fin.cases (fun ne=>False.elim (ne rfl)) (fun k _=>?_) i
      simp only [E,rowEliminationSet,tail_indices_mem_succ,if_true]
      grind only
    have de := det_first_column_pivot E no
    have top : E 0 0=P 0 0 := by simp [E,rowEliminationSet,zero_not_tail_indices]
    rw [top] at de
    have tn : listDet (tailMatrix E)≠ 0 := ih _ (eliminate_first_column_independent P iP pq)
    have hp' : listDet P≠ 0 := by
      intro z
      rw [z,Lean.Grind.Semiring.mul_zero,de] at e1
      exact tn ((Lean.Grind.Field.of_mul_eq_zero e1).resolve_left pq)
    intro zm
    apply hp'
    by_cases pz : p=0
    · subst p
      unfold P
      rw [flipCols_equal,zm]
    · unfold P
      rw [flipCols_det_neg _ _ _ (Ne.symm pz),zm]
      grind only

def leftWitness {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F) : Prop :=
  (∃ j,v j≠ 0) ∧ ∀ j,((List.finRange n).map (fun i=>v i*M i j)).sum=0

theorem iterative_fsum_is_list {n : Nat} (f : Fin n→ F) :
    fsum n f=((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,ih]

theorem determinant_zero_has_left_null {n : Nat} (M : Fin n→ Fin n→ F)
    (two : (2:F)≠ 0) (h0 : listDet M=0) : ∃ v : Fin n→ F,leftWitness M v := by
  apply Classical.byContradiction
  intro bad
  have ind : RowsIndependent M := by
    intro v h i
    apply Classical.byContradiction
    intro hi
    apply bad
    refine ⟨v,⟨i,hi⟩,?_⟩
    intro j
    simpa only [combo,iterative_fsum_is_list] using h j
  exact (determinant_nonzero_of_row_independent n M two ind) h0

end CubicDeterminantElimination

namespace CubicOrderedAlgebra

open Lean.Grind Std

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem power_positive (a : F) (h : 0< a) (n : Nat) : 0< a^n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Lean.Grind.OrderedRing.zero_lt_one
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih h

theorem powers_strict_inc (a : F) (ha : 1< a) (i j : Nat) (h : i< j) :
    a^i< a^j := by
  have z : 0< a := Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one ha
  have step (n : Nat) : a^n< a^(n+1) := by
    have e := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ha (power_positive a z n)
    simpa only [Lean.Grind.Semiring.mul_one,←Lean.Grind.Semiring.pow_succ] using e
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · simpa [e] using step j
    · exact Preorder.lt_trans (ih (by omega)) (step j)

theorem powers_strict_dec (a : F) (h0 : 0< a) (ha : a< 1) (i j : Nat) (h : i< j) :
    a^j< a^i := by
  have step (n : Nat) : a^(n+1)< a^n := by
    have e := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ha (power_positive a h0 n)
    simpa only [Lean.Grind.Semiring.mul_one,←Lean.Grind.Semiring.pow_succ] using e
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · simpa [e] using step j
    · exact Preorder.lt_trans (step j) (ih (by omega))

theorem positive_powers_injective (a : F) (h0 : 0< a) (hn : a≠ 1) :
    Function.Injective (fun n : Nat => a^n) := by
  intro i j e
  have es : a^i=a^j := e
  rcases Nat.lt_trichotomy i j with hi|hij|hj
  · rcases LinearOrder.trichotomy a 1 with h|h|h
    · exact False.elim (Preorder.ne_of_lt (powers_strict_dec a h0 h i j hi) es.symm)
    · exact False.elim (hn h)
    · exact False.elim (Preorder.ne_of_lt (powers_strict_inc a h i j hi) es)
  · exact hij
  · rcases LinearOrder.trichotomy a 1 with h|h|h
    · exact False.elim (Preorder.ne_of_lt (powers_strict_dec a h0 h j i hj) es)
    · exact False.elim (hn h)
    · exact False.elim (Preorder.ne_of_lt (powers_strict_inc a h j i hj) es.symm)

theorem cubic_ratio_positive_ne_one (u s a : F) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (h : a*(u*(u-s))=(u+s)*(u+s)) : 0< a ∧ a≠ 1 := by
  have h01 : (0:F)< 1 := Lean.Grind.OrderedRing.zero_lt_one
  have u0 : 0< u := Preorder.lt_trans h01 hu
  have p1 : 0< u-s := by rcases hs with z|z <;> rw [z] <;> grind only
  have p2 : 0< u+s := by rcases hs with z|z <;> rw [z] <;> grind only
  have B0 := Lean.Grind.OrderedRing.mul_pos u0 p1
  have e : 0*(u*(u-s))< a*(u*(u-s)) := by
    rw [Lean.Grind.Semiring.zero_mul,h]
    exact Lean.Grind.OrderedRing.mul_pos p2 p2
  refine ⟨(Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right B0).mp e,?_⟩
  intro hA
  rw [hA,Lean.Grind.Semiring.one_mul] at h
  rcases hs with z|z
  · rw [z] at h
    have k : 3*u+1=0 := by grind only
    grind only
  · rw [z] at h
    have k : 1-3*u=0 := by grind only
    grind only

theorem cubic_ratio_powers_injective (u s a : F) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (h : a*(u*(u-s))=(u+s)*(u+s)) :
    Function.Injective (fun n : Nat => a^n) := by
  obtain ⟨ap,an⟩ := cubic_ratio_positive_ne_one u s a hu hs h
  exact positive_powers_injective a ap an

theorem positive_cubes_strict (a b : F) (ha : 0< a) (h : a< b) :
    a*a*a< b*b*b := by
  have bp := Preorder.lt_trans ha h
  have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h ha
  have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h bp
  have h3 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_trans h1 h2) ha
  have h4 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h (Lean.Grind.OrderedRing.mul_pos bp bp)
  exact Preorder.lt_trans h3 h4

theorem positive_cubes_reflect (a b : F) (_ha : 0< a) (hb : 0< b) (h : a*a*a< b*b*b) :
    a< b := by
  rcases LinearOrder.trichotomy a b with z|z|z
  · exact z
  · rw [z] at h
    exact False.elim (Preorder.lt_irrefl _ h)
  · exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans h (positive_cubes_strict b a hb z)))

theorem real_cubic_root_bracket (u t : F) (hu : 0< u) (ht : 0< t) (h : u*u*u-u=t*t*t) :
    t< u ∧ 3*t*(u-t)< 1 := by
  have hcu : t*t*t< u*u*u := by grind only
  have htu := positive_cubes_reflect t u ht hu hcu
  have d0 : 0< u-t := by grind only
  have d3 := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos d0 d0) d0
  have ex : u=(3*t*(u-t))*u+(u-t)*(u-t)*(u-t) := by grind only
  have hlast : (3*t*(u-t))*u< 1*u := by rw [Lean.Grind.Semiring.one_mul]; grind only
  exact ⟨htu,(Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right hu).mp hlast⟩

theorem upper_and_lower_cube_neighbor (p q w : F) (hp : q< p) (hq : 1< q) (hw : 0< w)
    (h : p*p*p-p=w*w*w-q) :
    w< p ∧ p< w+1 := by
  have z1 : (0:F)< 1 := Lean.Grind.OrderedRing.zero_lt_one
  have p1 := Preorder.lt_trans hq hp
  have p0 := Preorder.lt_trans z1 p1
  have e1 : w*w*w< p*p*p := by grind only
  have low := positive_cubes_reflect w p hw p0 e1
  have pd : 0< p-1 := by grind only
  have p3 : 0< 3*p-1 := by grind only
  have pq := Lean.Grind.OrderedRing.mul_pos pd p3
  have q0 := Preorder.lt_trans z1 hq
  have fact : w*w*w-(p-1)*(p-1)*(p-1)=(p-1)*(3*p-1)+q := by grind only
  have e2 : (p-1)*(p-1)*(p-1)< w*w*w := by grind only
  have away := positive_cubes_reflect (p-1) w pd hw e2
  exact ⟨low,by grind only⟩

theorem cube_neighbor_error (p q w : F) (h : p*p*p-p=w*w*w-q)
    (hp : q< p) (hq : 2< q) (hw : 0< w) :
    0< p*p*p-w*w*w ∧ p*p*p-w*w*w< 2*w := by
  have h1 : 1< q := by grind only
  have pp := (upper_and_lower_cube_neighbor p q w hp h1 hw h).2
  have w1 : 1< w := by grind only
  exact ⟨by grind only,by grind only⟩

theorem positive_squares_reflect (a b : F) (ha : 0< a) (hb : 0< b) (h : a*a< b*b) : a< b := by
  rcases LinearOrder.trichotomy a b with z|z|z
  · exact z
  · rw [z] at h
    exact False.elim (Preorder.lt_irrefl _ h)
  · have e1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left z hb
    have e2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right z ha
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans h (Preorder.lt_trans e1 e2)))

theorem nonreal_root_modulus_lower (t u v : F) (ht : 1< t) (htu : t< u) (hv : 0< v)
    (h : v*v=u*u-1) : t-t⁻¹< v := by
  have t0 : 0< t := Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one ht
  have u0 : 0< u := Preorder.lt_trans t0 htu
  have tsq := Preorder.lt_trans (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right htu t0)
    (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left htu u0)
  have t2 : 1< t*t := by
    have z := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ht t0
    rw [Lean.Grind.Semiring.mul_one] at z
    exact Preorder.lt_trans ht z
  have tz : 0< t*t-1 := by grind only
  have tzv := Lean.Grind.OrderedRing.mul_pos t0 hv
  have tp := Lean.Grind.OrderedRing.mul_pos t0 t0
  have hsq : (t*t-1)*(t*t-1)< (t*v)*(t*v) := by
    calc
      _ < (t*t)*(t*t-1) := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (by grind only) tz
      _ < (t*t)*(u*u-1) := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (by grind only) tp
      _ = _ := by rw [←h]; grind only
  have cmp := positive_squares_reflect (t*t-1) (t*v) tz tzv hsq
  have nt : t≠ 0 := Preorder.ne_of_gt t0
  have div := Lean.Grind.Field.inv_mul_cancel nt
  have e : (t-t⁻¹)*t=t*t-1 := by grind only
  apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right t0).mp
  rw [e,Lean.Grind.CommRing.mul_comm v t]
  exact cmp

theorem radius_reciprocal_window (t v : F) (ht : (1000:F)≤ t)
    (h : t*t-1< t*v) : (1000000:F)*t< (1000002:F)*v := by
  have z := Lean.Grind.OrderedRing.zero_lt_one (R:=F)
  have t0 : 0< t := by grind only
  have hz : 0< (1000:F) := by grind only
  have sq : (1000000:F)≤ t*t := by
    have f := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt hz)
    have g := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt t0)
    have e : (1000:F)*1000=1000000 := by grind only
    rw [e] at f
    exact IsPreorder.le_trans _ _ _ f g
  have pos : 0< (1000002:F) := by grind only
  have p := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h pos
  have low : (1000000:F)*(t*t)< (1000002:F)*(t*t-1) := by
    have e : (1000002:F)*(t*t-1)-(1000000:F)*(t*t)=2*(t*t)-1000002 := by grind only
    have f : 0< 2*(t*t)-(1000002:F) := by grind only
    grind only
  apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right t0).mp
  calc
    _ = (1000000:F)*(t*t) := by grind only
    _ < (1000002:F)*(t*t-1) := low
    _ < (1000002:F)*(t*v) := p
    _ = _ := by grind only

theorem nonreal_root_modulus_upper (u v : F) (hu : 0< u) (hv : 0< v)
    (h : v*v=u*u-1) : v< u := by
  apply positive_squares_reflect v u hv hu
  rw [h]
  have z := Lean.Grind.OrderedRing.zero_lt_one (R:=F)
  grind only

theorem upper_residual_cross (t u p W : F) (ht : 0< t) (_hu : 0< u)
    (ub : 100*u< 101*t) (hW : 1000*t< W) (hp : W< p) :
    0< p-u ∧ 3*u*W< 4*t*(p-u) := by
  have z := Lean.Grind.OrderedRing.zero_lt_one (R:=F)
  have tBig : t< W := by grind only
  have W0 : 0< W := Preorder.lt_trans ht tBig
  have uW : 100*u < W := by grind only
  have up : 0< p-u := by grind only
  have g1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ub W0
  have g2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left uW ht
  have g3 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hp ht
  have ge : 0< t*W := Lean.Grind.OrderedRing.mul_pos ht W0
  exact ⟨up,by grind only⟩

end CubicOrderedAlgebra

namespace CubicOrderedRankAdapter

open Lean.Grind Std

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]
local instance cubicBoundNatCast12 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

theorem full_rectangle_laurent_binomial_rows {K L : Nat}
    (choose : Nat→ Nat→ Nat) (coef : Fin K → Fin L → F)
    (choose0 : ∀ n,choose n 0=1) (chooseEmpty : ∀ k,choose 0 (k+1)=0)
    (chooseStep : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1))
    (a1 a2 u s : F) (m R S2 : Nat)
    (choices : (d : Nat) → List (CubicSyntheticRoots.SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤ m) (hcard : (K-1)*L< R*S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      CubicSyntheticRoots.numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠ 0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) →
      CubicSyntheticRoots.numericDet A (choices d)=0)
    (h : ∀ r< R,∀ w< S2+L-1,
      ((CubicSyntheticRoots.rowsRaw K L).map (fun q =>
        coef q.1 q.2*(choose (r*m+w) q.1.val:F)*(a1^r*a2^w)^q.2.val)).sum=0) :
    ∀ i j,coef i j=0 := by
  let pos := CubicCapacity.rect R S2
  have hnd : pos.Nodup := CubicLaurentWindow.rect_nodup R S2
  have hsz : (K-1)*L< pos.length := by simpa only [pos,CubicLaurentWindow.rect_length] using hcard
  have hb : ∀ p∈ pos,p.1< R ∧ p.2< S2 := by
    intro p mem
    exact (CubicLaurentWindow.rect_member p.1 p.2 R S2).mp mem
  have hpow : Function.Injective fun j : Fin L => a2^j.val := by
    intro i j e
    exact Fin.ext (CubicOrderedAlgebra.cubic_ratio_powers_injective u s a2 hu hs ratio e)
  obtain ⟨a2p,_⟩ := CubicOrderedAlgebra.cubic_ratio_positive_ne_one u s a2 hu hs ratio
  exact CubicSyntheticRoots.laurent_raw_matrix_rows_independent choose coef choose0 chooseEmpty chooseStep
    a1 a2 m R S2 pos choices hnat h1 (Preorder.ne_of_gt a2p) hpow hnd hms hsz hb hleft hker h

end CubicOrderedRankAdapter

namespace CubicActualSelectedMinor

open Lean.Grind Std CubicRankSelect CubicSyntheticRoots

def decodeRow {K L : Nat} (hL : 0< L) (i : Fin (K*L)) : Fin K×Fin L :=
  (⟨i.val/L,(Nat.div_lt_iff_lt_mul hL).mpr i.isLt⟩,⟨i.val%L,Nat.mod_lt _ hL⟩)

def encodeRow {K L : Nat} (p : Fin K×Fin L) : Fin (K*L) :=
  ⟨p.1.val*L+p.2.val,by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at h
    have h' := Nat.add_lt_add_left p.2.isLt (p.1.val*L)
    exact Nat.lt_of_lt_of_le h' h⟩

theorem encode_decode {K L : Nat} (hL : 0< L) (i : Fin (K*L)) :
    encodeRow (decodeRow hL i)=i := by
  apply Fin.ext
  change i.val/L*L+i.val%L=i.val
  rw [Nat.add_comm (i.val/L*L) (i.val%L),Nat.mul_comm (i.val/L) L]
  exact Nat.mod_add_div _ _

theorem decode_encode {K L : Nat} (hL : 0< L) (p : Fin K×Fin L) :
    decodeRow hL (encodeRow p)=p := by
  apply Prod.ext
  · apply Fin.ext
    change (p.1.val*L+p.2.val)/L=p.1.val
    rw [Nat.add_comm,Nat.mul_comm p.1.val L,Nat.add_mul_div_left _ _ hL,
      Nat.div_eq_of_lt p.2.isLt,Nat.zero_add]
  · apply Fin.ext
    change (p.1.val*L+p.2.val)%L=p.2.val
    rw [Nat.add_comm,Nat.mul_comm p.1.val L,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]

theorem mem_rowsRaw {K L : Nat} (p : Fin K×Fin L) : p∈ rowsRaw K L := by
  apply List.mem_flatMap.mpr
  exact ⟨p.2,List.mem_finRange p.2,List.mem_map.mpr ⟨p.1,List.mem_finRange p.1,rfl⟩⟩

theorem rowsRaw_nodup (K L : Nat) : (rowsRaw K L).Nodup := by
  have aux (xs : List (Fin L)) (h : xs.Nodup) :
      (xs.flatMap (fun j => (List.finRange K).map (fun i=>(i,j)))).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨na,nt⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih nt,?_⟩
      · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
        exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange K)).imp
          (fun hn eq=>hn (congrArg Prod.fst eq))
      · intro p hp q hq e
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
        obtain ⟨b,hb,hh⟩ := List.mem_flatMap.mp hq
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
        have ae : a=b := congrArg Prod.snd e
        exact na (ae.symm ▸ hb)
  exact aux _ (List.nodup_finRange L)

theorem rowsRaw_perm_finRange (K L : Nat) (hL : 0< L) :
    (rowsRaw K L).Perm ((List.finRange (K*L)).map (decodeRow hL)) := by
  have nd : ((List.finRange (K*L)).map (decodeRow hL)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (K*L))).imp (fun a b=>a (by
      have c := congrArg encodeRow b
      simpa only [encode_decode] using c))
  apply (List.perm_ext_iff_of_nodup (rowsRaw_nodup K L) nd).mpr
  intro p
  refine ⟨fun _=>List.mem_map.mpr ⟨encodeRow p,List.mem_finRange _,decode_encode hL p⟩,
    fun _=>mem_rowsRaw p⟩

section Algebra

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundNatCast13 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

theorem perm_sums_eq {I : Type} (f : I→ F) {xs ys : List I} (p : xs.Perm ys) :
    (xs.map f).sum=(ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap x y zs =>
    simp only [List.map_cons,List.sum_cons]
    grind only
  | trans p q ihp ihq => exact ihp.trans ihq

theorem fsum_eq_list (n : Nat) (f : Fin n→ F) :
    fsum n f=((List.finRange n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,Function.comp_def,ih]

def laurentEntry {K L R S : Nat} (hL : 0< L) (choose : Nat→ Nat→ Nat) (a1 a2 : F)
    (m : Nat) (i : Fin (K*L)) (j : Fin R×Fin S) : F :=
  (choose (j.1.val*m+j.2.val) (decodeRow hL i).1.val:F)*
    (a1^j.1.val*a2^j.2.val)^(decodeRow hL i).2.val

theorem raw_combo_eq {K L R S : Nat} (hL : 0< L) (choose : Nat→ Nat→ Nat) (a1 a2 : F)
    (m : Nat) (v : Fin (K*L)→ F) (j : Fin R×Fin S) :
    ((rowsRaw K L).map (fun q =>
      v (encodeRow q)*(choose (j.1.val*m+j.2.val) q.1.val:F)*(a1^j.1.val*a2^j.2.val)^q.2.val)).sum=
      combo (laurentEntry hL choose a1 a2 m) v j := by
  rw [perm_sums_eq _ (rowsRaw_perm_finRange K L hL)]
  simp only [combo,fsum_eq_list,List.map_map,Function.comp_def,encode_decode,laurentEntry,
    Lean.Grind.Semiring.mul_assoc]

variable [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem actual_laurent_minor {K L : Nat} (hL : 0< L) (choose : Nat→ Nat→ Nat)
    (choose0 : ∀ n,choose n 0=1) (chooseEmpty : ∀ k,choose 0 (k+1)=0)
    (chooseStep : ∀ n k,choose (n+1) (k+1)=choose n k+choose n (k+1))
    (a1 a2 u s : F) (m R S2 : Nat)
    (choices : (d : Nat) → List (SignedChoice F d))
    (hnat : Function.Injective fun a : Nat => (a:F))
    (h1 : a1≠ 0) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤ m) (hcard : (K-1)*L< R*S2)
    (hleft : ∀ (d : Nat) (A : Fin d → Fin d → F),
      numericDet A (choices d)=0 →
      ∃ v : Fin d → F, (∃ j,v j≠ 0) ∧
        ∀ j,((List.finRange d).map (fun i=>v i*A i j)).sum=0)
    (hker : ∀ (d : Nat) (A : Fin d → Fin d → F) (v : Fin d → F),
      (∃ j,v j≠ 0) →
      (∀ i,((List.finRange d).map (fun j=>A i j*v j)).sum=0) →
      numericDet A (choices d)=0) :
    ∃ c : Fin (K*L) → Fin R×Fin (S2+L-1), Function.Injective c ∧
      numericDet (fun i j=>laurentEntry hL choose a1 a2 m i (c j)) (choices (K*L))≠ 0 := by
  let A : Fin (K*L)→ (Fin R×Fin (S2+L-1))→ F := laurentEntry hL choose a1 a2 m
  have ind : RowsIndependent A := by
    intro v e i
    have z := CubicOrderedRankAdapter.full_rectangle_laurent_binomial_rows
      choose (fun k l=>v (encodeRow (k,l))) choose0 chooseEmpty chooseStep
      a1 a2 u s m R S2 choices hnat h1 hu hs ratio hms hcard hleft hker (by
        intro r hr w hw
        have eq := raw_combo_eq hL choose a1 a2 m v (⟨r,hr⟩,⟨w,hw⟩)
        rw [eq]
        exact e (⟨r,hr⟩,⟨w,hw⟩))
    have z' := z (decodeRow hL i).1 (decodeRow hL i).2
    simpa only [Prod.eta,encode_decode] using z'
  obtain ⟨c,cinj,hc⟩ := choose_square_columns (K*L) _ A ind
  refine ⟨c,cinj,?_⟩
  intro z
  obtain ⟨v,⟨j,hj⟩,r⟩ := hleft (K*L) (fun i j=>A i (c j)) z
  apply hj
  apply hc v _ j
  intro k
  simpa only [combo,fsum_eq_list] using r k

end Algebra

end CubicActualSelectedMinor

open scoped Rat

namespace CubicDeterminantConstants

theorem increasing_weight (degs : List Nat) (b : Nat)
    (hi : degs.Pairwise (· < ·)) (hb : ∀ x∈ degs, b≤ x) :
    2*degs.sum+degs.length ≥ 2*(b*degs.length)+degs.length*degs.length := by
  induction degs generalizing b with
  | nil => simp
  | cons a degs ih =>
    have ha := hb a List.mem_cons_self
    have htail : ∀ x∈ degs, b+1≤ x := by
      intro x hx
      have z := List.rel_of_pairwise_cons hi hx
      omega
    have step := ih (b+1) hi.tail htail
    simp only [List.sum_cons,List.length_cons]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at step ⊢
    omega

theorem distinct_orders_weight (degs : List Nat) (hn : degs.Nodup) :
    2*degs.sum+degs.length ≥ degs.length*degs.length := by
  let leB := fun a b : Nat => decide (a≤ b)
  let sorted := degs.mergeSort leB
  have perm : sorted.Perm degs := List.mergeSort_perm degs leB
  have hn' := perm.symm.nodup hn
  have ht : ∀ a b c : Nat, leB a b → leB b c → leB a c := by
    intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htot : ∀ a b : Nat, leB a b || leB b a := by
    intro a b
    rcases Nat.le_total a b with h|h <;> simp [leB,h]
  have hs : sorted.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort ht htot degs).imp (fun h => of_decide_eq_true h)
  have hlt : sorted.Pairwise (· < ·) := by
    exact List.Pairwise.imp₂ (fun a b h e => Nat.lt_of_le_of_ne h e)
      hs (List.nodup_iff_pairwise_ne.mp hn')
  have h := increasing_weight sorted 0 hlt (fun x _ => Nat.zero_le x)
  simpa [perm.sum_nat,perm.length_eq] using h

theorem repeated_degree_below_cutoff (degs : List Nat)
    (h : 2*degs.sum+degs.length < degs.length*degs.length) : ¬degs.Nodup :=
  fun hn => Nat.not_lt_of_le (distinct_orders_weight degs hn) h

theorem error_weight_identity (n h : Int) :
    104500*n*(n-h)+62500*h*(h-1)-(60819*n*n-62500*n) =
      (250*h-209*n)^2+62500*(n-h) := by grind

theorem error_weight_ge (n h : Int) (hn : h≤ n) :
    60819*n*n-62500*n ≤ 104500*n*(n-h)+62500*h*(h-1) := by
  have e := error_weight_identity n h
  have hs := Int.sq_nonneg (250*h-209*n)
  have hm : 0≤ 62500*(n-h) := Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr hn)
  omega

def natRat (x : Nat) : Rat := Rat.ofInt (Int.ofNat x)

def expPartialND (a b : Nat) : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 =>
    let (s,d) := expPartialND a b n
    (b*(n+1)*s+a^(n+1),b*(n+1)*d)

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem expPartialND_denominator (a b n : Nat) :
    (expPartialND a b n).2=b^n*fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b*(n+1)*(expPartialND a b n).2 = b^(n+1)*((n+1)*fac n)
    rw [ih,Nat.pow_succ]
    ac_rfl

theorem expPartialND_positive (a b n : Nat) (hb : 0< b) :
    0< (expPartialND a b n).2 := by
  induction n with
  | zero => exact Nat.succ_pos _
  | succ n ih =>
    change 0< b*(n+1)*(expPartialND a b n).2
    exact Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos _)) ih

theorem common_den_add (x y d : Int) (hd : d≠ 0) :
    (x /. d)+(y /. d)=(x+y) /. d := by
  rw [Rat.divInt_add_divInt _ _ hd hd,←Int.add_mul,Rat.divInt_mul_right hd]

theorem natRat_frac_eq_divInt (n d : Nat) :
    natRat n/natRat d=(n:Int) /. (d:Int) :=
  (Rat.divInt_eq_div _ _).symm

theorem scaled_fraction (s a f d : Nat) (hf : f≠ 0) (hd : d≠ 0) :
    natRat (f*s+a)/natRat (f*d) =
      natRat s/natRat d + natRat a/natRat (f*d) := by
  simp only [natRat_frac_eq_divInt,Int.natCast_mul,Int.natCast_add]
  have fi : (f : Int)≠ 0 := by exact mt Int.natCast_eq_zero.mp hf
  have di : (d : Int)≠ 0 := by exact mt Int.natCast_eq_zero.mp hd
  calc
    _ = ((f:Int)*s) /. ((f:Int)*d)+(a:Int) /. ((f:Int)*d) :=
      (common_den_add _ _ _ (Int.mul_ne_zero fi di)).symm
    _ = _ := by rw [Rat.divInt_mul_left fi]

def taylorPartial (a b : Nat) : Nat → Rat
  | 0 => 1
  | n+1 => taylorPartial a b n+
      natRat (a^(n+1))/natRat (b^(n+1)*fac (n+1))

theorem expPartialND_ratio (a b n : Nat) (hb : 0< b) :
    natRat (expPartialND a b n).1/natRat (expPartialND a b n).2 =
      taylorPartial a b n := by
  induction n with
  | zero => change (1:Rat)/1=1; decide +kernel
  | succ n ih =>
    rw [taylorPartial,←ih,←expPartialND_denominator a b (n+1)]
    change natRat (b*(n+1)*(expPartialND a b n).1+a^(n+1)) /
      natRat (b*(n+1)*(expPartialND a b n).2) = _
    exact scaled_fraction _ _ _ _ (Nat.ne_of_gt (Nat.mul_pos hb (Nat.succ_pos _)))
      (Nat.ne_of_gt (expPartialND_positive a b n hb))

def eTerms : Nat := 50

def expLo (a b : Nat) : Rat :=
  let (s,d) := expPartialND a b eTerms
  natRat s / natRat d

def expHi (a b : Nat) : Rat :=
  let (s,d) := expPartialND a b eTerms
  let f := (eTerms+1)*(b*(eTerms+2)-a)
  natRat (s*f + a^(eTerms+1)*(eTerms+2)) / natRat (d*f)

theorem expHi_is_partial_plus_tail (a b : Nat) (hb : 0< b) (h : a< b*(eTerms+2)) :
    expHi a b = taylorPartial a b eTerms+
      natRat (a^(eTerms+1)*(eTerms+2))/
        natRat ((b^eTerms*fac eTerms)*((eTerms+1)*(b*(eTerms+2)-a))) := by
  have hn := expPartialND_positive a b eTerms hb
  unfold expHi
  let p := expPartialND a b eTerms
  let f := (eTerms+1)*(b*(eTerms+2)-a)
  change natRat (p.1*f+a^(eTerms+1)*(eTerms+2))/natRat (p.2*f) = _
  rw [Nat.mul_comm p.1 f,Nat.mul_comm p.2 f]
  rw [scaled_fraction _ _ _ _]
  · rw [expPartialND_ratio a b eTerms hb]
    simp only [p,expPartialND_denominator]
    rw [Nat.mul_comm f]
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt h))
  · exact Nat.ne_of_gt hn

def radius : Nat := 1000
def x0 : Rat := 69/10
def m0 : Rat := 18600
def rho : Rat := 131/10
def L : Rat := 6
def mu : Rat := 209/250
def c : Rat := 323/25
def r : Rat := 603/100
def s : Rat := 7703/100000
def g : Rat := 1691/10000
def rp : Rat := r+1/x0
def sp : Rat := s+L/m0
def w : Rat := 1000002/1000000
def u : Rat := 1+1/(3*1000^2)
def sigma : Rat := 2*mu-mu*mu
def lhs : Rat := (sigma*L-1)*(2572/1000)
def rhs : Rat := 25/10000+517/100+g*L*c*
    (rp*rho*(3004/(1000*1000))+sp*(4+rho*(3004/(1000*1000))/x0))

theorem t_and_unit_lower :
    expHi 69 10 < 1000 ∧ expHi 466 25 < 1000^3/8 := by decide +kernel

theorem root_reciprocals : 1/(1-1/1000^2)< w ∧ w/1000< 1/999 := by decide +kernel

theorem ell_upper : 3*w/(1-1/999)< 3004/1000 := by decide +kernel

theorem ell_real_lower : u+1/1000< 2 ∧ u< 2 := by decide +kernel

theorem nontriviality_and_lambda :
    3*u/(1-u/1000^13)< 4 ∧ (2/(1000^15) : Rat)< 1 ∧
    (5/(1000^13) : Rat)< 1/1000 ∧ (5/(1000^12) : Rat)< 14 := by decide +kernel

theorem m_lower : (3*(466/25)-1/1000)*1000/(3004/1000)> m0 := by decide +kernel

theorem rank_and_capacity : r*s> L/c ∧ s< 1 ∧ rp*sp*c/L< (6*g)^2 := by decide +kernel

theorem K_and_factorial :
    m0*x0/c> 9900 ∧ expLo 93 10> 9900 ∧ (98/10/9900 : Rat)< 1/1000 := by decide +kernel

theorem determinant_b : expLo 3669 1000> c*(r+sp/x0)/2 := by decide +kernel

theorem N_log_term :
    expLo 12 1> 12*9900 ∧ (24/9900 : Rat)< 25/10000 := by decide +kernel

theorem error_row :
    (L/2)*rp*5< 93 ∧ (93/1000^12 : Rat)< 1 ∧ expHi 1 1< 3 ∧
    93*3< 300 ∧ expLo 6 1> 300 ∧ x0> 6 := by decide +kernel

theorem rho_log_upper_and_margin :
    expLo 12905 5016> rho ∧
    (m0*(1-12905/1000/c)-3)*x0> 12905/1000 := by decide +kernel

theorem rho_log_lower_and_main_gap :
    expHi 2572 1000< rho ∧ rhs< 12419604/1000000 ∧ 12419604/1000000< lhs ∧
    lhs=12444940928/1000000000 := by decide +kernel

theorem portable_cutoff : radius^3=1000000000 ∧ radius^3< 1000000001 := by decide +kernel

theorem exp_tail_factors :
  ([(69,10),(466,25),(93,10),(3669,1000),(12,1),(1,1),(6,1),
    (12905,5016),(2572,1000)] : List (Nat×Nat)).all
      (fun a => decide (0< a.2 ∧ a.1< a.2*(eTerms+2)))=true := by decide +kernel

section RowSupport

variable {I C α : Type} [DecidableEq I] [Lean.Grind.Semiring α]

def normalizedSeriesRows (good : List I) (degree : I → Nat)
    (nodes : C → α) (errorRows : I → C → α) : I → C → α :=
  fun i j => if i∈ good then nodes j^(degree i) else errorRows i j

def scaleSeriesRows (weights : I → α) (A : I → C → α) : I → C → α :=
  fun i j => weights i * A i j

theorem low_degree_term_vanishes
    (det : (I → C → α) → α) (good : List I) (hd : good.Nodup)
    (degree : I → Nat) (nodes : C → α) (errorRows : I → C → α) (weights : I → α)
    (total : Nat) (hs : (good.map degree).sum≤ total)
    (hlow : 2*total+good.length< good.length*good.length)
    (alt : ∀ A : I → C → α, ∀ i j, i≠ j → (∀ t, A i t=A j t) → det A=0)
    (scaled : ∀ A : I → C → α, ∀ v : I → α, det A=0 → det (scaleSeriesRows v A)=0) :
    det (scaleSeriesRows weights (normalizedSeriesRows good degree nodes errorRows))=0 := by
  apply scaled
  apply Classical.byContradiction
  intro hn
  have hne : ∀ a b, a∈ good → b∈ good → a≠ b → degree a≠ degree b := by
    intro a b ha hb hab he
    apply hn
    apply alt _ a b hab
    intro t
    simp [normalizedSeriesRows,ha,hb,he]
  have nd : (good.map degree).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {_ _} => hne _ _) (List.nodup_iff_pairwise_ne.mp hd)
  have hlarge := distinct_orders_weight (good.map degree) nd
  simp only [List.length_map] at hlarge
  omega

theorem low_degree_sum_vanishes {T : Type} (terms : List T)
    (det : (I → C → α) → α) (good : List I) (hd : good.Nodup)
    (degree : T → I → Nat) (nodes : C → α)
    (errorRows : T → I → C → α) (weights : T → I → α) (total : Nat)
    (hs : ∀ z∈ terms, (good.map (degree z)).sum≤ total)
    (hlow : 2*total+good.length< good.length*good.length)
    (alt : ∀ A : I → C → α, ∀ i j, i≠ j → (∀ t, A i t=A j t) → det A=0)
    (scaled : ∀ A : I → C → α, ∀ v : I → α, det A=0 → det (scaleSeriesRows v A)=0) :
    (terms.map (fun z => det (scaleSeriesRows (weights z)
      (normalizedSeriesRows good (degree z) nodes (errorRows z))))).sum=0 := by
  induction terms with
  | nil => rfl
  | cons z ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [low_degree_term_vanishes det good hd (degree z) nodes (errorRows z) (weights z)
      total (hs z List.mem_cons_self) hlow alt scaled,
      ih (fun a ha => hs a (List.mem_cons_of_mem z ha))]
    exact Lean.Grind.Semiring.add_zero 0

end RowSupport

def degreeCompositions : Nat → Nat → List (List Nat)
  | 0,t => if t=0 then [[]] else []
  | n+1,t =>
    (List.range (t+1)).flatMap fun k =>
      (degreeCompositions n (t-k)).map (fun ks => k::ks)

theorem mem_degreeCompositions (n t : Nat) (ds : List Nat) :
    ds∈ degreeCompositions n t ↔ ds.length=n ∧ ds.sum=t := by
  induction n generalizing t ds with
  | zero =>
    cases ds with
    | nil => simp [degreeCompositions, eq_comm]
    | cons k ks => by_cases z : t=0 <;> simp [degreeCompositions,z]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨k,hk,hh⟩ := List.mem_flatMap.mp h
      obtain ⟨ks,hks,rfl⟩ := List.mem_map.mp hh
      obtain ⟨l,s⟩ := (ih (t-k) ks).mp hks
      have hk' := List.mem_range.mp hk
      rw [List.length_cons,l,List.sum_cons,s]
      exact ⟨rfl,Nat.add_sub_of_le (Nat.le_of_lt_succ hk')⟩
    · rintro ⟨hL,hS⟩
      cases ds with
      | nil => simp at hL
      | cons k ks =>
        have hkn : k< t+1 := by simp only [List.sum_cons] at hS; omega
        apply List.mem_flatMap.mpr
        refine ⟨k,List.mem_range.mpr hkn,List.mem_map.mpr ⟨ks,?_,rfl⟩⟩
        apply (ih (t-k) ks).mpr
        simp only [List.length_cons,List.sum_cons] at hL hS
        omega

theorem nat_weight_subset [BEq I] [LawfulBEq I] (f : I → Nat)
    (xs ys : List I) (nd : xs.Nodup) (inc : xs ⊆ ys) :
    (xs.map f).sum≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨nA,nT⟩ := List.nodup_cons.mp nd
    have ma : a∈ ys := inc List.mem_cons_self
    have su : xs ⊆ ys.erase a := by
      intro p hp
      have ne : p≠ a := fun e => nA (e ▸ hp)
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem a hp))
    have P := ((List.perm_cons_erase ma).map f).sum_nat
    simp only [List.map_cons,List.sum_cons] at P ⊢
    rw [P]
    exact Nat.add_le_add_left (ih _ nT su) _

def degAt {n : Nat} (ds : List Nat) (i : Fin n) : Nat := ds[i.val]?.getD 0

theorem degree_vector_list (n : Nat) (ds : List Nat) (hl : ds.length=n) :
    ((List.finRange n).map (degAt ds))=ds := by
  subst n
  have e : (fun i : Fin ds.length => degAt ds i)=fun i=>ds[i.val] := by
    funext i
    unfold degAt
    rw [show ds[i.val]?=some ds[i.val] from
      (List.getElem?_eq_some_getElem_iff i.isLt).mpr True.intro]
    rfl
  change (List.finRange ds.length).map (fun i => degAt ds i)=ds
  rw [e]
  simp [List.finRange,Function.comp_def]

theorem good_degree_budget {n t : Nat} (ds : List Nat) (good : List (Fin n))
    (hg : good.Nodup) (hm : ds∈ degreeCompositions n t) :
    (good.map (degAt ds)).sum≤ t := by
  obtain ⟨l,s⟩ := (mem_degreeCompositions n t ds).mp hm
  have e := nat_weight_subset (degAt ds) good (List.finRange n) hg
    (fun {i} _=>List.mem_finRange i)
  rw [degree_vector_list n ds l,s] at e
  exact e

section ActualTaylorRows

variable {F J : Type} [Lean.Grind.Field F]
local instance cubicBoundNatCast14 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

def taylorRowWeight (m a : F) (k d : Nat) : F :=
  if k≤ d then
    m^k*((fac k:F)⁻¹)*a^(d-k)*((fac (d-k):F)⁻¹)
  else 0

def taylorMatrix {n : Nat} (m : F) (nodes : J → F) (k : Fin n → Nat)
    (a : Fin n → F) (good : List (Fin n)) (err : Fin n → J → F) (ds : List Nat) :
    Fin n → J → F :=
  fun i j => taylorRowWeight m (a i) (k i) (degAt ds i)*nodes j^(degAt ds i)*
    (if i∈ good then 1 else err i j)

theorem taylorMatrix_scaled {n : Nat} (m : F) (nodes : J → F) (k : Fin n → Nat)
    (a : Fin n → F) (good : List (Fin n)) (err : Fin n → J → F) (ds : List Nat) :
    taylorMatrix m nodes k a good err ds =
      scaleSeriesRows (fun i => taylorRowWeight m (a i) (k i) (degAt ds i))
        (normalizedSeriesRows good (degAt ds) nodes (fun i j=>nodes j^(degAt ds i)*err i j)) := by
  funext i j
  by_cases h : i∈ good
  · simp [taylorMatrix,scaleSeriesRows,normalizedSeriesRows,h,Lean.Grind.Semiring.mul_one]
  · simp only [taylorMatrix,scaleSeriesRows,normalizedSeriesRows,h,if_false,
      Lean.Grind.Semiring.mul_assoc]

def finiteDetTaylorCoefficient {n : Nat} (det : (Fin n → J → F) → F)
    (m : F) (nodes : J → F) (k : Fin n → Nat) (a : Fin n → F)
    (good : List (Fin n)) (err : Fin n → J → F) (total : Nat) : F :=
  ((degreeCompositions n total).map (fun ds=>det (taylorMatrix m nodes k a good err ds))).sum

theorem finiteDetTaylorCoefficient_zero {n : Nat} (det : (Fin n → J → F) → F)
    (m : F) (nodes : J → F) (k : Fin n → Nat) (a : Fin n → F)
    (good : List (Fin n)) (err : Fin n → J → F) (total : Nat)
    (hg : good.Nodup) (hlow : 2*total+good.length< good.length*good.length)
    (alt : ∀ M : Fin n → J → F, ∀ i j, i≠ j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n → J → F, ∀ w : Fin n → F,
      det M=0 → det (scaleSeriesRows w M)=0) :
    finiteDetTaylorCoefficient det m nodes k a good err total=0 := by
  simpa only [finiteDetTaylorCoefficient,taylorMatrix_scaled] using
    (low_degree_sum_vanishes (degreeCompositions n total) det good hg
      (fun ds i=>degAt ds i) nodes
      (fun ds i j=>nodes j^(degAt ds i)*err i j)
      (fun ds i=>taylorRowWeight m (a i) (k i) (degAt ds i))
      total (fun ds hm=>good_degree_budget ds good hg hm) hlow alt scale)

end ActualTaylorRows

end CubicDeterminantConstants

namespace CubicBivariateTaylor

open CubicDeterminantConstants Lean.Grind

def layer (c : Nat) : List (Nat×Nat) → List Nat
  | [] => []
  | (a,b)::ds => if b=c then a::layer c ds else layer c ds

theorem mem_layer (c d : Nat) (ds : List (Nat×Nat)) :
    d∈ layer c ds ↔ (d,c)∈ ds := by
  induction ds with
  | nil => simp [layer]
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases e : b=c
    · subst b
      simp [layer,ih]
    · simp [layer,e,ih,Ne.symm e]

theorem layer_nodup (c : Nat) (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    (layer c ds).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨nf,nt⟩ := List.nodup_cons.mp hn
    have hd := ih nt
    by_cases e : b=c
    · subst b
      simp only [layer,if_true]
      exact List.nodup_cons.mpr ⟨fun h=>nf ((mem_layer c a ds).mp h),hd⟩
    · simpa only [layer,e,if_false] using hd

theorem layer_budgets (ds : List (Nat×Nat)) :
    (layer 0 ds).length+(layer 1 ds).length≤ ds.length ∧
    (layer 0 ds).sum+(layer 1 ds).sum≤ (ds.map Prod.fst).sum ∧
    2*ds.length≤ (ds.map Prod.snd).sum+2*(layer 0 ds).length+(layer 1 ds).length := by
  induction ds with
  | nil => decide
  | cons p ds ih =>
    obtain ⟨a,b⟩ := p
    by_cases h0 : b=0
    · subst b
      simp only [layer,if_true,Nat.zero_ne_one,if_false,List.length_cons,
        List.map_cons,List.sum_cons,Nat.zero_add]
      omega
    · by_cases h1 : b=1
      · subst b
        simp only [layer,if_true,Nat.one_ne_zero,if_false,List.length_cons,
          List.map_cons,List.sum_cons]
        omega
      · simp only [layer,h0,h1,if_false,List.length_cons,List.map_cons,List.sum_cons]
        omega

theorem scaled_two_layer_identity (n h0 h1 : Int) :
    2*(80000*(h0^2+h1^2)+82400*n*(h1+2*(n-h0-h1))-70591*n^2) =
      (400*h0-303*n)^2+(400*h1-97*n)^2+87200*n*(n-h0-h1) := by
  grind only

theorem scaled_two_layer_weight (n h0 h1 d0 d1 d e : Int)
    (hn : 0≤ n) (hs : h0+h1≤ n) (hd : d0+d1≤ d) (he : h1+2*(n-h0-h1)≤ e)
    (h0d : h0^2≤ 2*d0+h0) (h1d : h1^2≤ 2*d1+h1) :
    70591*n^2≤ 160000*d+82400*n*e+80000*n := by
  have e0 := scaled_two_layer_identity n h0 h1
  have sq1 := Int.sq_nonneg (400*h0-303*n)
  have sq2 := Int.sq_nonneg (400*h1-97*n)
  have rem : 0≤ 87200*n*(n-h0-h1) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hn) (by omega)
  have bl : 70591*n^2≤ 80000*(h0^2+h1^2)+82400*n*(h1+2*(n-h0-h1)) := by omega
  have w0 : h0^2+h1^2≤ 2*d+n := by omega
  have w1 := Int.mul_le_mul_of_nonneg_left w0 (by decide : (0:Int)≤ 80000)
  have w2 := Int.mul_le_mul_of_nonneg_left he
    (Int.mul_nonneg (by decide : (0:Int)≤ 82400) hn)
  have e1 : 80000*(2*d+n)=160000*d+80000*n := by grind only
  rw [e1] at w1
  omega

theorem distinct_pairs_have_weight (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    70591*ds.length^2 ≤
      160000*(ds.map Prod.fst).sum+82400*ds.length*(ds.map Prod.snd).sum+80000*ds.length := by
  obtain ⟨hs,hd,he⟩ := layer_budgets ds
  let n := ds.length
  let r0 := (layer 0 ds).length
  let r1 := (layer 1 ds).length
  let d := (ds.map Prod.fst).sum
  let e := (ds.map Prod.snd).sum
  let d0 := (layer 0 ds).sum
  let d1 := (layer 1 ds).sum
  have h0 := distinct_orders_weight (layer 0 ds) (layer_nodup 0 ds hn)
  have h1 := distinct_orders_weight (layer 1 ds) (layer_nodup 1 ds hn)
  change r0+r1≤ n at hs
  change d0+d1≤ d at hd
  change 2*n≤ e+2*r0+r1 at he
  change 2*d0+r0≥ r0*r0 at h0
  change 2*d1+r1≥ r1*r1 at h1
  have z := scaled_two_layer_weight n r0 r1 d0 d1 d e (by omega) (by omega) (by omega)
    (by omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
  change 70591*n^2≤ 160000*d+82400*n*e+80000*n
  rw [←Int.ofNat_le]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((70591:Nat):Int)=70591 by rfl,
    show ((160000:Nat):Int)=160000 by rfl,show ((82400:Nat):Int)=82400 by rfl,
    show ((80000:Nat):Int)=80000 by rfl] using z

section Coefficients

variable {F J : Type} [Lean.Grind.Field F]
local instance cubicBoundNatCast15 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

def bivariateRowWeight (m a b : F) (k d c : Nat) : F :=
  taylorRowWeight m a k d * (b^c*((fac c:F)⁻¹))

def normalizedBivariateRows {n : Nat} (z r : J→ F) (ds cs : List Nat) :
    Fin n→ J→ F := fun i j => z j^(degAt ds i)*r j^(degAt cs i)

def bivariateRows {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : J→ F) (ds cs : List Nat) : Fin n→ J→ F :=
  scaleSeriesRows (fun i => bivariateRowWeight m (a i) (b i) (k i) (degAt ds i) (degAt cs i))
    (normalizedBivariateRows z r ds cs)

theorem pair_degree_sum {n D C : Nat} (ds cs : List Nat)
    (hd : ds∈ degreeCompositions n D) (hc : cs∈ degreeCompositions n C)
    (inj : Function.Injective (fun i : Fin n => (degAt ds i,degAt cs i))) :
    70591*n^2≤ 160000*D+82400*n*C+80000*n := by
  let ps := (List.finRange n).map (fun i =>(degAt ds i,degAt cs i))
  have pd : ps.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp (fun h e=>h (inj e))
  have b := distinct_pairs_have_weight ps pd
  obtain ⟨dl,dv⟩ := (mem_degreeCompositions n D ds).mp hd
  obtain ⟨cl,cv⟩ := (mem_degreeCompositions n C cs).mp hc
  simpa only [ps,List.length_map,List.length_finRange,List.map_map,Function.comp_def,
    degree_vector_list n ds dl,degree_vector_list n cs cl,dv,cv] using b

theorem bivariate_term_zero {n D C : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : J→ F) (ds cs : List Nat)
    (hd : ds∈ degreeCompositions n D) (hc : cs∈ degreeCompositions n C)
    (low : 160000*D+82400*n*C+80000*n< 70591*n^2)
    (alt : ∀ M : Fin n→ J→ F, ∀ i j, i≠ j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→ J→ F, ∀ w : Fin n→ F,det M=0 → det (scaleSeriesRows w M)=0) :
    det (bivariateRows m a b k z r ds cs)=0 := by
  unfold bivariateRows
  apply scale
  apply Classical.byContradiction
  intro hz
  have inj : Function.Injective (fun i : Fin n =>(degAt ds i,degAt cs i)) := by
    intro i j e
    apply Classical.byContradiction
    intro neq
    apply hz
    apply alt _ _ _ neq
    intro t
    have e0 : degAt ds i=degAt ds j := congrArg Prod.fst e
    have e1 : degAt cs i=degAt cs j := congrArg Prod.snd e
    simp only [normalizedBivariateRows,e0,e1]
  exact Nat.not_lt_of_le (pair_degree_sum ds cs hd hc inj) low

def finiteBivarCoefficient {n : Nat} (det : (Fin n→ J→ F)→ F) (m : F)
    (a b : Fin n→ F) (k : Fin n→ Nat) (z r : J→ F) (D C : Nat) : F :=
  ((degreeCompositions n D).map (fun ds =>
    ((degreeCompositions n C).map (fun cs => det (bivariateRows m a b k z r ds cs))).sum)).sum

theorem sum_of_zero_terms {I : Type} (xs : List I) (f : I→ F) (h : ∀ i∈ xs,f i=0) :
    (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,ih (fun i e=>h i (List.mem_cons_of_mem a e))]
    exact Lean.Grind.Semiring.add_zero _

theorem finiteBivarCoefficient_zero {n : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : J→ F) (D C : Nat)
    (low : 160000*D+82400*n*C+80000*n< 70591*n^2)
    (alt : ∀ M : Fin n→ J→ F, ∀ i j, i≠ j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→ J→ F, ∀ w : Fin n→ F,det M=0 → det (scaleSeriesRows w M)=0) :
    finiteBivarCoefficient det m a b k z r D C=0 := by
  unfold finiteBivarCoefficient
  apply sum_of_zero_terms
  intro ds hd
  apply sum_of_zero_terms
  intro cs hc
  exact bivariate_term_zero det m a b k z r ds cs hd hc low alt scale

end Coefficients

def twentyBandGain : Rat :=
  ((List.range 18).map (fun j =>
    let h := j+2
    ((natRat h/20-8/100)^2-3/100000)/(natRat (h+1)))).sum

theorem exact_twenty_band_gain : twentyBandGain = (70699958039:Rat)/221707200000 := by
  decide +kernel

theorem twenty_band_gain_gt : (315:Rat)/1000< twentyBandGain := by
  rw [exact_twenty_band_gain]
  decide +kernel

theorem exact_bivariate_sigma :
    1-(1-(103:Rat)/200)^2/2=(70591:Rat)/80000 := by decide +kernel

end CubicBivariateTaylor

namespace CubicActualRankAndCoefficients

open Lean.Grind Std CubicDeterminantElimination CubicDeterminantListLaws CubicNumericActualDet
local instance cubicBoundNatCast16 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

theorem complete_numeric_det_zero_left_null (d : Nat) (M : Fin d→ Fin d→ F)
    (two : (2:F)≠ 0)
    (h : CubicSyntheticRoots.numericDet M (completeChoices F d)=0) :
    ∃ v : Fin d→ F, (∃ j,v j≠ 0) ∧
      ∀ j,((List.finRange d).map (fun i=>v i*M i j)).sum=0 := by
  rw [complete_numeric_det_eq] at h
  exact determinant_zero_has_left_null M two h

theorem actual_bivariate_complete_determinant_zero {n : Nat}
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (D C : Nat)
    (two : (2:F)≠ 0)
    (low : 160000*D+82400*n*C+80000*n< 70591*n^2) :
    CubicBivariateTaylor.finiteBivarCoefficient
      (fun M=>CubicSyntheticRoots.numericDet M (completeChoices F n)) m a b k z r D C=0 := by
  apply CubicBivariateTaylor.finiteBivarCoefficient_zero _ _ _ _ _ _ _ _ _ low
  · intro M i j ne e
    exact complete_numeric_det_equal_rows M i j ne two e
  · intro M v hv
    exact complete_numeric_det_row_scaled_zero v M hv

variable [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem actual_laurent_minor_complete {K L : Nat} (hL : 0< L) (a1 a2 u s : F)
    (m R S2 : Nat)
    (two : (2:F)≠ 0) (hnat : Function.Injective fun a : Nat=>(a:F))
    (h1 : a1≠ 0) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤ m) (hcard : (K-1)*L< R*S2) :
    ∃ cols : Fin (K*L)→ Fin R×Fin (S2+L-1), Function.Injective cols ∧
      CubicSyntheticRoots.numericDet
        (fun i j=>CubicActualSelectedMinor.laurentEntry hL CubicSyntheticRoots.pascalChoose a1 a2 m i (cols j))
        (completeChoices F (K*L))≠ 0 := by
  exact CubicActualSelectedMinor.actual_laurent_minor hL CubicSyntheticRoots.pascalChoose
    (fun n=>by simp [CubicSyntheticRoots.pascalChoose])
    (fun _=>rfl) (fun _ _=>rfl)
    a1 a2 u s m R S2 (completeChoices F) hnat h1 hu hs ratio hms hcard
    (fun d M h=>complete_numeric_det_zero_left_null d M two h)
    (fun _ M v hn kn=>complete_numeric_det_right_null M v two hn kn)

end CubicActualRankAndCoefficients

namespace CubicTriangularDeterminant

open Lean.Grind CubicDeterminantListLaws CubicDeterminantElimination CubicCompletePermutations

variable {F : Type} [Lean.Grind.Field F]

def sparseRowCombo {n : Nat} (M : Fin n→ Fin n→ F) (ts : List (Fin n×F)) (j : Fin n) : F :=
  (ts.map (fun t=>t.2*M t.1 j)).sum

theorem determinant_replace_sparse_row {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n)
    (ts : List (Fin n×F)) :
    listDet (replaceRow M i (sparseRowCombo M ts)) =
      (ts.map (fun t=>t.2*listDet (replaceRow M i (M t.1)))).sum := by
  unfold listDet
  have e : ((enumPermLists n).map (rowWordTerm (replaceRow M i (sparseRowCombo M ts)))).sum =
      ((enumPermLists n).map (fun xs=>(ts.map (fun t=>
        (t.2*M t.1 ((xs[i.val]?).getD i))*rowResidual M i xs)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro xs _
    rw [row_replace_factor]
    exact (sum_map_mul_right _ _ _).symm
  rw [e,sum_exchange]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro t ht
  rw [←sum_map_mul_left]
  apply congrArg (fun l:List F=>l.sum)
  apply List.map_congr_left
  intro xs hx
  rw [row_replace_factor]
  grind only

theorem determinant_add_sparse_others {n : Nat} (M : Fin n→ Fin n→ F) (i : Fin n)
    (ts : List (Fin n×F)) (h2 : (2:F)≠ 0) (h : ∀ p∈ ts,p.1≠ i) :
    listDet (replaceRow M i (fun j=>M i j+sparseRowCombo M ts j))=listDet M := by
  rw [replace_row_add,determinant_replace_sparse_row]
  have sm : (ts.map (fun t=>t.2*listDet (replaceRow M i (M t.1)))).sum=0 := by
    apply sum_map_all_zero
    intro p hp
    have ep : ∀ j, replaceRow M i (M p.1) i j=replaceRow M i (M p.1) p.1 j := by
      intro j
      simp [replaceRow,h p hp]
    rw [canonical_det_equal_row_zero _ _ _ (Ne.symm (h p hp)) h2 ep,Lean.Grind.Semiring.mul_zero]
  have ident : replaceRow M i (M i)=M := by
    funext j k
    by_cases e : j=i
    · subst j; simp [replaceRow]
    · simp [replaceRow,e]
  rw [sm,ident,Lean.Grind.Semiring.add_zero]

def mixRows {n : Nat} (A B : Fin n→ Fin n→ F) (k : Nat) : Fin n→ Fin n→ F :=
  fun i j=>if i.val< k then A i j else B i j

theorem determinant_unit_triangular {n : Nat} (A B : Fin n→ Fin n→ F)
    (h2 : (2:F)≠ 0)
    (h : ∀ i,∃ ts : List (Fin n×F),(∀ t∈ ts,t.1.val< i.val) ∧
      ∀ j,B i j=A i j+sparseRowCombo A ts j) :
    listDet B=listDet A := by
  have proc (k : Nat) (hk : k≤ n) : listDet (mixRows A B k)=listDet B := by
    induction k with
    | zero =>
      have e : mixRows A B 0=B := by funext i j; simp [mixRows]
      rw [e]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      let M := mixRows A B (k+1)
      obtain ⟨ts,orig,eq⟩ := h i
      have im : ∀ j,M i j=A i j := by
        intro j
        simp [M,mixRows,i]
      have prev : ∀ p∈ ts,∀ j,M p.1 j=A p.1 j := by
        intro p pp j
        have z := orig p pp
        change p.1.val< k at z
        have z' : p.1.val< k+1 := by omega
        simp [M,mixRows,z']
      have c : ∀ j,sparseRowCombo A ts j=sparseRowCombo M ts j := by
        intro j
        unfold sparseRowCombo
        apply congrArg (fun p : List F=>p.sum)
        apply List.map_congr_left
        intro p pp
        rw [prev p pp]
      have r : (B i : Fin n→ F)=fun j=>M i j+sparseRowCombo M ts j := by
        funext j
        rw [eq,im,c]
      have u : mixRows A B k=replaceRow M i (B i) := by
        funext j t
        by_cases g : j=i
        · subst j
          simp [mixRows,replaceRow,i]
        · have z : j.val≠ k := fun q=>g (Fin.ext q)
          have zz : j.val< k+1 ↔ j.val< k := by omega
          simp [M,mixRows,replaceRow,g,zz]
      have det := determinant_add_sparse_others M i ts h2
        (fun p pp e=>Nat.ne_of_lt (orig p pp) (congrArg Fin.val e))
      have rev : listDet (mixRows A B k)=listDet M := by
        rw [u,r,det]
      exact rev.symm.trans (ih (by omega))
  have e : mixRows A B n=A := by
    funext i j
    simp [mixRows,i.isLt]
  have z := proc n (Nat.le_refl _)
  rwa [e,eq_comm] at z

end CubicTriangularDeterminant

namespace CubicBinomialTriangularSpan
open Lean.Grind CubicSyntheticRoots
local instance cubicBoundNatCast17 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

theorem ev_append_zero (x : F) (p : List F) : ev x (p++[0])=ev x p := by
  induction p with
  | nil => simp only [List.nil_append,ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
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
    ∃ w : Fin n→ F, ∀ x, ev x (binCombo n w)=ev x p := by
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
    have bn : leading bp≠ 0 := binPoly_leading n hn
    have aq : a*leading bp=leading p := by
      unfold a
      rw [Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel bn,Lean.Grind.Semiring.mul_one]
    have qz : leading q=0 := by
      unfold q
      rw [leading_dpadd_equal _ _ (by simp only [pl,dpscale,List.length_map,bl]),leading_dpscale]
      grind only
    have wne : q≠[] := by
      intro z
      simp [z] at ql
    obtain ⟨w,hw⟩ := ih q.dropLast (by simp only [List.length_dropLast,ql,Nat.add_sub_cancel]) 
    let c : Fin (n+1)→ F := Fin.lastCases a w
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

def linPower (c : F) : Nat→ List F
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
    exact Lean.Grind.Semiring.one_mul _

theorem lin_power_ev (c x : F) (n : Nat) : ev x (linPower c n)=(x+c)^n := by
  induction n with
  | zero => simp only [linPower,ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero,Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [linPower,ev_dpmul,ih,Lean.Grind.Semiring.pow_succ]
    simp only [ev,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero,Lean.Grind.Semiring.mul_one]
    grind only

theorem binPoly_leading_factorial (n : Nat) :
    leading (binPoly n : List F)=((CubicDeterminantConstants.fac n:Nat):F)⁻¹ := by
  induction n with
  | zero =>
    change (1:F)=((1:Nat):F)⁻¹
    rw [Lean.Grind.Semiring.natCast_one,Lean.Grind.Field.inv_one]
  | succ n ih =>
    have p : (binPoly n : List F)≠[] := by
      intro z
      have l := (binPoly_len n : (binPoly n : List F).length=n+1)
      simp [z] at l
    rw [binPoly,leading_dpscale,leading_dpmul _ _ (by simp) p,ih,
      CubicDeterminantConstants.fac,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Field.inv_mul]
    change _*((1:F)*_)=_
    rw [Lean.Grind.Semiring.one_mul]

def centeredMonomial (c : F) (k : Nat) : List F :=
  dpscale (((CubicDeterminantConstants.fac k:Nat):F)⁻¹) (linPower (-c) k)

theorem centered_monomial_evaluation (c x : F) (k : Nat) :
    ev x (centeredMonomial c k)=((CubicDeterminantConstants.fac k:Nat):F)⁻¹*(x-c)^k := by
  rw [centeredMonomial,ev_dpscale,lin_power_ev]
  have e : x + (-c)=x-c := by grind only
  rw [e]

theorem centered_monomial_triangular (c : F) (k : Nat)
    (hn : Function.Injective fun a : Nat=>(a:F)) :
    ∃ v : Fin k→ F, ∀ x,ev x (centeredMonomial c k)=ev x (binPoly k)+ev x (binCombo k v) := by
  let p := centeredMonomial c k
  let b := (binPoly k:List F)
  let d := dpadd p (dpscale (-1) b)
  have pl : p.length=k+1 := by
    simp only [p,centeredMonomial,dpscale,List.length_map,lin_power_length]
  have bl : b.length=k+1 := binPoly_len k
  have dl : d.length=k+1 := by simp only [d,len_dpadd,dpscale,List.length_map,pl,bl,Nat.max_self]
  have plb : leading p=leading b := by
    unfold p b centeredMonomial
    rw [leading_dpscale,lin_power_leading,Lean.Grind.Semiring.mul_one,binPoly_leading_factorial]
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

end CubicBinomialTriangularSpan

namespace CubicActualCentering

open Lean.Grind Std CubicActualSelectedMinor CubicSyntheticRoots CubicBinomialTriangularSpan
  CubicTriangularDeterminant CubicDeterminantListLaws CubicNumericActualDet

local instance cubicBoundNatCast18 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

def centeredEntry {K L R S : Nat} (hL : 0< L) (a1 a2 C : F)
    (m : Nat) (i : Fin (K*L)) (j : Fin R×Fin S) : F :=
  (((CubicDeterminantConstants.fac (decodeRow hL i).1.val:Nat):F)⁻¹*
    (((j.1.val*m+j.2.val:Nat):F)-C)^(decodeRow hL i).1.val)*
    (a1^j.1.val*a2^j.2.val)^(decodeRow hL i).2.val

theorem centered_minor_eq {K L R S : Nat} (hL : 0< L) (a1 a2 C : F) (m : Nat)
    (cols : Fin (K*L)→ Fin R×Fin S) (h2 : (2:F)≠ 0)
    (hnat : Function.Injective fun a : Nat=>(a:F)) :
    numericDet (fun i j=>centeredEntry hL a1 a2 C m i (cols j)) (completeChoices F (K*L)) =
      numericDet (fun i j=>laurentEntry hL pascalChoose a1 a2 m i (cols j))
        (completeChoices F (K*L)) := by
  simp only [complete_numeric_det_eq]
  apply determinant_unit_triangular _ _ h2
  intro i
  let k := (decodeRow hL i).1.val
  let l := (decodeRow hL i).2
  let prev (t : Fin k) : Fin (K*L) :=
    encodeRow (⟨t.val,Nat.lt_trans t.isLt (decodeRow hL i).1.isLt⟩,l)
  have earlier (t : Fin k) : (prev t).val< i.val := by
    change t.val*L+l.val< i.val
    have h := Nat.mul_lt_mul_of_pos_right t.isLt hL
    have e : k*L+l.val=i.val := congrArg Fin.val (encode_decode hL i)
    omega
  obtain ⟨v,hv⟩ := centered_monomial_triangular C k hnat
  refine ⟨(List.finRange k).map (fun t=>(prev t,v t)),?_,?_⟩
  · intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact earlier z
  intro j
  let x := (cols j).1.val*m+(cols j).2.val
  let W := (a1^(cols j).1.val*a2^(cols j).2.val)^l.val
  have ev := hv (x:F)
  simp only [centered_monomial_evaluation,ev_binCombo,binPoly_nat_eval _ _ hnat] at ev
  have hs :
      sparseRowCombo (fun i j=>laurentEntry hL pascalChoose a1 a2 m i (cols j))
        ((List.finRange k).map (fun t=>(prev t,v t))) j =
        ((List.finRange k).map (fun t=>v t*(pascalChoose x t.val:F))).sum*W := by
    unfold sparseRowCombo
    rw [←CubicDeterminantListLaws.sum_map_mul_right,List.map_map]
    apply congrArg (fun p : List F=>p.sum)
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def,laurentEntry,prev,decode_encode]
    change v t*((pascalChoose x t.val:F)*W)=v t*(pascalChoose x t.val:F)*W
    exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm
  rw [hs]
  change (((CubicDeterminantConstants.fac k:Nat):F)⁻¹*((x:F)-C)^k)*W =
    (pascalChoose x k:F)*W+
      ((List.finRange k).map (fun t=>v t*(pascalChoose x t.val:F))).sum*W
  rw [ev,Lean.Grind.Semiring.right_distrib]

variable [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem actual_centered_laurent_minor {K L : Nat} (hL : 0< L) (a1 a2 u s C : F)
    (m R S2 : Nat)
    (two : (2:F)≠ 0) (hnat : Function.Injective fun a : Nat=>(a:F))
    (h1 : a1≠ 0) (hu : 1< u) (hs : s=1 ∨ s= -1)
    (ratio : a2*(u*(u-s))=(u+s)*(u+s))
    (hms : S2≤ m) (hcard : (K-1)*L< R*S2) :
    ∃ cols : Fin (K*L)→ Fin R×Fin (S2+L-1), Function.Injective cols ∧
      numericDet (fun i j=>centeredEntry hL a1 a2 C m i (cols j))
      (completeChoices F (K*L))≠ 0 := by
  obtain ⟨cols,inj,ne⟩ := CubicActualRankAndCoefficients.actual_laurent_minor_complete
    hL a1 a2 u s m R S2 two hnat h1 hu hs ratio hms hcard
  exact ⟨cols,inj,by rwa [centered_minor_eq hL a1 a2 C m cols two hnat]⟩

end CubicActualCentering

namespace CubicExponentialCentering

open Lean.Grind CubicActualSelectedMinor CubicSyntheticRoots CubicActualCentering
  CubicNumericActualDet

local instance cubicBoundNatCast19 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast20 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

structure ExpLaws (exp : F→ F) : Prop where
  zero : exp 0=1
  add : ∀ x y,exp (x+y)=exp x*exp y

theorem pow_exp (exp : F→ F) (he : ExpLaws exp) (a : F) (n : Nat) :
    (exp a)^n=exp ((n:F)*a) := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,he.zero]
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,ih,Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.one_mul,he.add]

theorem exp_sum {I : Type} (exp : F→ F) (he : ExpLaws exp) (s : List I) (f : I→ F) :
    (s.map (fun i=>exp (f i))).prod=exp ((s.map f).sum) := by
  induction s with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,he.zero]
  | cons a as ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,he.add,ih]

theorem determinant_col_scale {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F)
    (choices : List (SignedChoice F n)) :
    numericDet (fun i j=>M i j*v j) choices=
      numericDet M choices*((List.finRange n).map v).prod := by
  unfold numericDet
  rw [←CubicSyntheticRoots.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p _
  unfold numericChoice
  rw [prod_map_mul]
  grind only

theorem determinant_row_scale {n : Nat} (M : Fin n→ Fin n→ F) (v : Fin n→ F) :
    numericDet (fun i j=>v i*M i j) (completeChoices F n)=
      ((List.finRange n).map v).prod*numericDet M (completeChoices F n) := by
  simp only [complete_numeric_det_eq]
  exact CubicDeterminantListLaws.canonical_det_scale v M

theorem scalar_int_sum {I : Type} (xs : List I) (f : I→ Int) :
    (((xs.map f).sum:Int):F)=(xs.map (fun i=>(f i:F))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Ring.intCast_zero]
  | cons a as ih => simp only [List.map_cons,List.sum_cons,Lean.Grind.Ring.intCast_add,ih]

def phaseAvg (L : Nat) : F := ((L:F)-1)*(2:F)⁻¹

def tau {K L : Nat} (hL : 0< L) (i : Fin (K*L)) : F :=
  ((decodeRow hL i).2.val:F)-phaseAvg L

theorem tau_total_zero {K L : Nat} (hL : 0< L) (two : (2:F)≠ 0) :
    ((List.finRange (K*L)).map (tau hL : Fin (K*L)→ F)).sum=0 := by
  let k := fun i : Fin (K*L)=>i.val/L
  let l := fun i : Fin (K*L)=>i.val%L
  have ri : Function.Injective (fun i=>(k i,l i)) := by
    intro i j e
    have d := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    have ii := Nat.mod_add_div i.val L
    have jj := Nat.mod_add_div j.val L
    change i.val/L=j.val/L at d
    change i.val%L=j.val%L at m
    rw [d,m,jj] at ii
    exact Fin.ext ii.symm
  have rows := CubicLaurentWindow.row_full_rect k l rfl ri
    (fun i => (Nat.div_lt_iff_lt_mul hL).mpr i.isLt) (fun i => Nat.mod_lt _ hL)
  let f := fun a : Nat×Nat => CubicCapacity.cent L a.2
  have sumEq : ((List.finRange (K*L)).map (fun i=>CubicCapacity.cent L (l i))).sum=0 := by
    change (List.map _ _).sum=0
    have e : CubicCapacity.island (CubicLaurentWindow.rowPairs k l) f=0 := by
      rw [CubicCapacity.island_perm _ rows]
      rw [CubicLaurentWindow.rect_sum_second]
      change (K:Int)*CubicCapacity.sumCent L=0
      rw [(CubicCapacity.centered_sum_and_sq L).1,Int.mul_zero]
    simpa only [CubicCapacity.island,CubicLaurentWindow.rowPairs,List.map_map,Function.comp_def,f] using e
  have eq : (tau hL : Fin (K*L)→ F) = fun i=>((CubicCapacity.cent L (l i):Int):F)*(2:F)⁻¹ := by
    funext i
    have z := Lean.Grind.Ring.intCast_add (α:=F) 1 1
    change ((2:Int):F)=((1:Int):F)+((1:Int):F) at z
    rw [Lean.Grind.Ring.intCast_one] at z
    have iTwo : ((2:Int):F)=(2:F) := by grind only
    simp only [tau,phaseAvg,CubicCapacity.cent,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
      Lean.Grind.Ring.intCast_natCast,Lean.Grind.Ring.intCast_one,iTwo]
    change (l i:F)-((L:F)-1)*(2:F)⁻¹ =
      ((2:F)*(l i:F)-(L:F)+1)*(2:F)⁻¹
    have g := Lean.Grind.Field.mul_inv_cancel two
    grind only
  rw [eq,CubicDeterminantListLaws.sum_map_mul_right,←scalar_int_sum,sumEq,
    Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul]

def centeredExpArray {K L R S : Nat} (hL : 0< L) (exp : F→ F)
    (ell lam C Z Y : F) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) :
    Fin (K*L)→ Fin (K*L)→ F :=
  fun i j =>
    (((CubicDeterminantConstants.fac (decodeRow hL i).1.val:Nat):F)⁻¹*
      (Z*(((cols j).1.val*m+(cols j).2.val:Nat):F)-Z*C)^(decodeRow hL i).1.val)*
    exp (Z*tau hL i*ell*(((cols j).1.val*m+(cols j).2.val:Nat):F)-Z*tau hL i*ell*C-
      Y*tau hL i*((cols j).1.val:F)*lam)

theorem exponential_entry_factor {K L R S : Nat} (hL : 0< L) (exp : F→ F)
    (he : ExpLaws exp) (ell lam C : F) (m : Nat)
    (cols : Fin (K*L)→ Fin R×Fin S) (i j : Fin (K*L)) :
    centeredEntry hL (exp ((m:F)*ell-lam)) (exp ell) C m i (cols j)=
      exp (tau hL i*C*ell)*
      (centeredExpArray hL exp ell lam C 1 1 m cols i j*
       exp (phaseAvg L*(((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell))) := by
  unfold centeredExpArray centeredEntry
  simp only [Lean.Grind.Semiring.one_mul]
  simp only [pow_exp _ he,←he.add,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_mul]
  have e : (tau hL i*C*ell+
     (tau hL i*ell*(((cols j).1.val:F)*(m:F)+((cols j).2.val:F))-tau hL i*ell*C-
      tau hL i*((cols j).1.val:F)*lam+
      phaseAvg L*(((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell))) =
      ((decodeRow hL i).2.val:F)*
      (((cols j).1.val:F)*((m:F)*ell-lam)+((cols j).2.val:F)*ell) := by
    unfold tau
    grind only
  have h := congrArg exp e
  simp only [he.add] at h
  grind only

theorem centered_exponential_determinant {K L R S : Nat} (hL : 0< L) (exp : F→ F)
    (he : ExpLaws exp) (ell lam C : F) (m : Nat)
    (cols : Fin (K*L)→ Fin R×Fin S) (two : (2:F)≠ 0)
    (hnat : Function.Injective fun a : Nat=>(a:F)) :
    numericDet (fun i j=>laurentEntry hL pascalChoose (exp ((m:F)*ell-lam)) (exp ell) m i (cols j))
      (completeChoices F (K*L)) =
      exp (phaseAvg L*(((List.finRange (K*L)).map (fun j=>((cols j).1.val:F))).sum*
              ((m:F)*ell-lam)+((List.finRange (K*L)).map (fun j=>((cols j).2.val:F))).sum*ell))*
      numericDet (centeredExpArray hL exp ell lam C 1 1 m cols) (completeChoices F (K*L)) := by
  rw [←centered_minor_eq hL _ _ C m cols two hnat]
  simp only [exponential_entry_factor hL exp he]
  rw [determinant_row_scale,determinant_col_scale,exp_sum _ he,exp_sum _ he]
  rw [CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_right,
    tau_total_zero hL two,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul,he.zero,Lean.Grind.Semiring.one_mul,
    CubicDeterminantListLaws.sum_map_mul_left,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_right,
    Lean.Grind.CommSemiring.mul_comm]

end CubicExponentialCentering

namespace CubicFactorialCauchy

open Lean.Grind
open CubicDeterminantConstants (fac)
local instance cubicBoundNatCast21 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
def ecoef (a : F) (n : Nat) : F := a^n*(fac n:F)⁻¹

set_option maxHeartbeats 1500000 in
def conv (a b : Nat→ F) (D : Nat) : F :=
  ((List.range (D+1)).map (fun i=>a i*b (D-i))).sum

set_option maxHeartbeats 1500000 in
def shift (k : Nat) (f : Nat→ F) (D : Nat) : F := if k≤ D then f (D-k) else 0

set_option maxHeartbeats 1500000 in
theorem ecoef_zero (a : F) : ecoef a 0=1 := by
  simp only [ecoef,Lean.Grind.Semiring.pow_zero,fac,Lean.Grind.Semiring.natCast_one,Lean.Grind.Field.inv_one,Lean.Grind.Semiring.mul_one]

set_option maxHeartbeats 1500000 in
theorem nat_cast_succ_nonzero (n : Nat) (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((n+1:Nat):F)≠ 0 := by
  intro e
  have h := hn (e.trans Lean.Grind.Semiring.natCast_zero.symm)
  omega

set_option maxHeartbeats 1500000 in
theorem ecoef_derivative (a : F) (n : Nat) (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((n+1:Nat):F)*ecoef a (n+1)=a*ecoef a n := by
  have q := Lean.Grind.Field.mul_inv_cancel (nat_cast_succ_nonzero n hn)
  rw [ecoef,ecoef,fac,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Field.inv_mul,Lean.Grind.Semiring.pow_succ]
  grind only

set_option maxHeartbeats 1500000 in
theorem conv_succ_left_weight (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((List.range (n+1+1)).map (fun i : Nat=>(i:F)*ecoef a i*ecoef b (n+1-i))).sum =
    a*conv (ecoef a) (ecoef b) n := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def, List.sum_cons,
    Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,AddCommMonoid.zero_add]
  unfold conv
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i _
  have h : n+1-i.succ=n-i := by omega
  rw [h]
  change (((i+1:Nat):F)*ecoef a (i+1))*ecoef b (n-i)=_
  rw [ecoef_derivative a i hn,Lean.Grind.Semiring.mul_assoc]

set_option maxHeartbeats 1500000 in
theorem conv_succ_right_weight (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    ((List.range (n+1+1)).map (fun i=>((n+1-i:Nat):F)*ecoef a i*ecoef b (n+1-i))).sum =
    b*conv (ecoef a) (ecoef b) n := by
  rw [List.range_succ,CubicSyntheticRoots.field_list_sum_append]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_self,
    Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]
  unfold conv
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i hi
  have e : n+1-i=(n-i)+1 := by have h := List.mem_range.mp hi; omega
  rw [e]
  have h := ecoef_derivative b (n-i) hn
  grind only

set_option maxHeartbeats 1500000 in
theorem conv_exp_eq (a b : F) (n : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    conv (ecoef a) (ecoef b) n=ecoef (a+b) n := by
  induction n with
  | zero =>
    simp [conv,ecoef_zero,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.add_zero]
  | succ n ih =>
    have spl : ((n+1:Nat):F)*conv (ecoef a) (ecoef b) (n+1) =
        ((List.range (n+1+1)).map (fun i : Nat=>(i:F)*ecoef a i*ecoef b (n+1-i))).sum+
        ((List.range (n+1+1)).map (fun i=>((n+1-i:Nat):F)*ecoef a i*ecoef b (n+1-i))).sum := by
      unfold conv
      rw [←CubicDeterminantListLaws.sum_map_mul_left,←CubicDeterminantListLaws.sum_map_add]
      apply congrArg (fun l : List F=>l.sum)
      apply List.map_congr_left
      intro i hi
      have e : i+(n+1-i)=n+1 := Nat.add_sub_of_le (Nat.le_of_lt_succ (List.mem_range.mp hi))
      have ec := congrArg (fun x : Nat=>(x:F)) e
      rw [Lean.Grind.Semiring.natCast_add] at ec
      grind only
    rw [conv_succ_left_weight a b n hn,conv_succ_right_weight a b n hn,ih] at spl
    have ds := ecoef_derivative (a+b) n hn
    have nz := nat_cast_succ_nonzero n hn
    have hc := Lean.Grind.Field.inv_mul_cancel nz
    grind only

set_option maxHeartbeats 1500000 in
theorem shift_zero (f : Nat→ F) : shift 0 f=f := by
  funext n
  simp [shift]

set_option maxHeartbeats 1500000 in
theorem conv_shift_left (a b : Nat→ F) (k D : Nat) :
    conv (shift k a) b D=shift k (conv a b) D := by
  induction k generalizing D with
  | zero => rw [shift_zero,shift_zero]
  | succ k ih =>
    cases D with
    | zero => simp [conv,shift,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]
    | succ D =>
      unfold conv
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
      have z : shift (k+1) a 0=0 := by simp [shift]
      rw [z,Lean.Grind.Semiring.zero_mul,AddCommMonoid.zero_add]
      have e : ((List.range (D+1)).map (fun x=>shift (k+1) a x.succ*b (D+1-x.succ))).sum =
          conv (shift k a) b D := by
        unfold conv
        apply congrArg (fun l : List F=>l.sum)
        apply List.map_congr_left
        intro i hi
        simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      rw [e,ih]
      simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,conv]

set_option maxHeartbeats 1500000 in
theorem conv_shift_right (a b : Nat→ F) (k D : Nat) :
    conv a (shift k b) D=shift k (conv a b) D := by
  induction k generalizing D with
  | zero => rw [shift_zero,shift_zero]
  | succ k ih =>
    cases D with
    | zero => simp [conv,shift,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
    | succ D =>
      unfold conv
      rw [List.range_succ,CubicSyntheticRoots.field_list_sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.sub_self]
      have z : shift (k+1) b 0=0 := by simp [shift]
      simp only [z,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]
      have e : ((List.range (D+1)).map (fun x=>a x*shift (k+1) b (D+1-x))).sum =
          conv a (shift k b) D := by
        unfold conv
        apply congrArg (fun l : List F=>l.sum)
        apply List.map_congr_left
        intro i hi
        have e : D+1-i=(D-i)+1 := by have h := List.mem_range.mp hi; omega
        simp only [shift,e,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      rw [e,ih]
      simp only [shift,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,conv]

set_option maxHeartbeats 1500000 in
theorem shift_add (k l : Nat) (a : Nat→ F) (D : Nat) :
    shift k (shift l a) D=shift (k+l) a D := by
  unfold shift
  by_cases h : k≤ D
  · by_cases h' : l≤ D-k
    · have c : k+l≤ D := by omega
      have e : D-k-l=D-(k+l) := by omega
      simp only [h,h',c,e,if_true]
    · have c : ¬ k+l≤ D := by omega
      simp only [h,h',c,if_true,if_false]
  · have c : ¬ k+l≤ D := by omega
    simp only [h,c,if_false]

set_option maxHeartbeats 1500000 in
theorem conv_shifted_exp (a b : F) (k l D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    conv (shift k (ecoef a)) (shift l (ecoef b)) D=shift (k+l) (ecoef (a+b)) D := by
  have e : conv (shift k (ecoef a)) (shift l (ecoef b)) =
      shift k (shift l (conv (ecoef a) (ecoef b))) := by
    funext j
    rw [conv_shift_left]
    apply congrArg (fun v=>shift k v j)
    funext t
    rw [conv_shift_right]
  rw [e,shift_add]
  apply congrArg (fun v=>shift (k+l) v D)
  funext j
  exact conv_exp_eq a b j hn

end CubicFactorialCauchy

namespace CubicCompositionCauchy

open Lean.Grind CubicFactorialCauchy
open CubicDeterminantConstants (degreeCompositions degAt)
local instance cubicBoundNatCast22 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
def composition {n : Nat} (a : Fin n→ Nat→ F) (D : Nat) : F :=
  ((degreeCompositions n D).map (fun ds=>
    ((List.finRange n).map (fun i=>a i (degAt ds i))).prod)).sum

set_option maxHeartbeats 1500000 in
theorem compose_succ {n : Nat} (a : Fin (n+1)→ Nat→ F) (D : Nat) :
    composition a D=conv (a 0) (composition (fun i : Fin n=>a i.succ)) D := by
  unfold composition conv
  rw [degreeCompositions,CubicDeterminantPivot.field_sum_flatMap]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro t h
  rw [←CubicDeterminantListLaws.sum_map_mul_left,List.map_map]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro ds hs
  simp only [Function.comp_def,List.finRange_succ,List.map_cons,List.map_map,List.prod_cons]
  rfl

set_option maxHeartbeats 1500000 in
theorem compose_row_constant {n : Nat} (a : Fin n→ Nat→ F) (c : Fin n→ F) (D : Nat) :
    composition (fun i d=>c i*a i d) D=((List.finRange n).map c).prod*composition a D := by
  unfold composition
  simp only [CubicDeterminantListLaws.product_map_pair,←CubicDeterminantListLaws.sum_map_mul_left]

set_option maxHeartbeats 1500000 in
theorem compose_shifted_exp {n : Nat} (a : Fin n→ F) (k : Fin n→ Nat) (D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    composition (fun i=>shift (k i) (ecoef (a i))) D=
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map a).sum) D := by
  induction n generalizing D with
  | zero =>
    cases D with
    | zero => simp [composition,degreeCompositions,shift,ecoef_zero,Lean.Grind.Semiring.add_zero]
    | succ D =>
      simp only [composition,degreeCompositions,Nat.succ_ne_zero,if_false,List.map_nil,List.sum_nil,
        List.finRange_zero,shift_zero,ecoef,Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul]
  | succ n ih =>
    simp only [List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,List.sum_cons]
    rw [compose_succ]
    have e : composition (fun i : Fin n=>shift (k i.succ) (ecoef (a i.succ))) =
        shift ((List.finRange n).map (fun i=>k i.succ)).sum
          (ecoef ((List.finRange n).map (fun i=>a i.succ)).sum) := by
      funext t
      exact ih (fun i=>a i.succ) (fun i=>k i.succ) t
    rw [e,conv_shifted_exp _ _ _ _ _ hn]

set_option maxHeartbeats 1500000 in
theorem compose_exp {n : Nat} (a : Fin n→ F) (D : Nat)
    (hn : Function.Injective fun x : Nat=>(x:F)) :
    composition (fun i=>ecoef (a i)) D=ecoef ((List.finRange n).map a).sum D := by
  have t := compose_shifted_exp a (fun _=>0) D hn
  have h : ((List.finRange n).map (fun _=>(0:Nat))).sum=0 := by
    have g (l : List (Fin n)) : (l.map (fun _=>(0:Nat))).sum=0 := by
      induction l with
      | nil => rfl
      | cons i is ih => simp [ih]
    exact g _
  simpa only [h,shift_zero] using t

set_option maxHeartbeats 1500000 in
def bicomp {n : Nat} (a b : Fin n→ Nat→ F) (D C : Nat) : F :=
  ((degreeCompositions n D).map (fun ds=>
    ((degreeCompositions n C).map (fun cs=>
      ((List.finRange n).map (fun i=>a i (degAt ds i)*b i (degAt cs i))).prod)).sum)).sum

set_option maxHeartbeats 1500000 in
theorem bicomp_factor {n : Nat} (a b : Fin n→ Nat→ F) (D C : Nat) :
    bicomp a b D C=composition a D*composition b C := by
  unfold bicomp composition
  rw [←CubicDeterminantListLaws.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro ds hd
  rw [←CubicDeterminantListLaws.sum_map_mul_left]
  simp only [CubicDeterminantListLaws.product_map_pair]

set_option maxHeartbeats 1500000 in
theorem bicomp_row_constant {n : Nat} (a b : Fin n→ Nat→ F) (c : Fin n→ F) (D C : Nat) :
    bicomp (fun i d=>c i*a i d) b D C=((List.finRange n).map c).prod*bicomp a b D C := by
  rw [bicomp_factor,bicomp_factor,compose_row_constant,Lean.Grind.Semiring.mul_assoc]

end CubicCompositionCauchy

namespace CubicActualCauchyCoefficient

open Lean.Grind CubicFactorialCauchy CubicCompositionCauchy
  CubicBivariateTaylor CubicSyntheticRoots CubicNumericActualDet CubicCompletePermutations
  CubicExponentialCentering
open CubicDeterminantConstants (fac degreeCompositions degAt taylorRowWeight)

local instance cubicBoundNatCast23 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast24 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
def rowPrefactor (m z : F) (k : Nat) : F := (m*z)^k*(fac k:F)⁻¹

set_option maxHeartbeats 1500000 in
theorem cell_coefficient {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (ds cs : List Nat) (i j : Fin n) :
    bivariateRows m a b k z r ds cs i j =
      (rowPrefactor m (z j) (k i)*shift (k i) (ecoef (a i*z j)) (degAt ds i))*
        ecoef (b i*r j) (degAt cs i) := by
  let d := degAt ds i
  let c := degAt cs i
  change bivariateRowWeight m (a i) (b i) (k i) d c*(z j^d*r j^c)=
    (rowPrefactor m (z j) (k i)*shift (k i) (ecoef (a i*z j)) d)*ecoef (b i*r j) c
  by_cases e : k i≤ d
  · simp only [bivariateRowWeight,taylorRowWeight,rowPrefactor,shift,ecoef,e,if_true,
      Lean.Grind.CommSemiring.mul_pow]
    have po : z j^d=z j^(k i)*z j^(d-k i) := by
      rw [←Lean.Grind.Semiring.pow_add,Nat.add_sub_of_le e]
    rw [po]
    grind only
  · simp only [bivariateRowWeight,taylorRowWeight,shift,e,if_false,
      Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul]

set_option maxHeartbeats 1500000 in
theorem numeric_det_complete_row_term {n : Nat} (M : Fin n→ Fin n→ F) :
    numericDet M (completeChoices F n)=
      ((completePerms n).map (fun p=>(p.sign:F)*
        ((List.finRange n).map (fun i=>M i (p.fn i))).prod)).sum := by
  simp only [numericDet,completeChoices,List.map_map,Function.comp_def,
    CubicCanonicalNorm.column_choice_equals_row_choice]

set_option maxHeartbeats 1500000 in
theorem perm_coefficient_merged {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (D C : Nat) (p : CubicPermutationWindow.SignedPermutation n)
    (hnat : Function.Injective fun x : Nat=>(x:F)) :
    ((degreeCompositions n D).map (fun ds=>
      ((degreeCompositions n C).map (fun cs=>
        ((List.finRange n).map (fun i=>bivariateRows m a b k z r ds cs i (p.fn i))).prod)).sum)).sum =
      ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) D*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum C := by
  simp only [cell_coefficient]
  change bicomp (fun i d=>rowPrefactor m (z (p.fn i)) (k i)*shift (k i) (ecoef (a i*z (p.fn i))) d)
    (fun i c=>ecoef (b i*r (p.fn i)) c) D C=_
  rw [bicomp_row_constant,bicomp_factor,compose_shifted_exp _ _ _ hnat,compose_exp _ _ hnat,
    ←Lean.Grind.Semiring.mul_assoc]

set_option maxHeartbeats 1500000 in
def mergedCoefficient {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (D C : Nat) : F :=
  ((completePerms n).map (fun p=>(p.sign:F)*
    (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) D*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum C))).sum

set_option maxHeartbeats 1500000 in
theorem finite_coeff_eq_merged {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (D C : Nat) (hnat : Function.Injective fun x : Nat=>(x:F)) :
    finiteBivarCoefficient (fun M=>numericDet M (completeChoices F n))
      m a b k z r D C=mergedCoefficient m a b k z r D C := by
  let f := fun ds cs (p : CubicPermutationWindow.SignedPermutation n)=>
      ((List.finRange n).map (fun i=>bivariateRows m a b k z r ds cs i (p.fn i))).prod
  let ps := completePerms n
  let dd := degreeCompositions n D
  let cc := degreeCompositions n C
  simp only [finiteBivarCoefficient,numeric_det_complete_row_term]
  change (dd.map (fun ds=>(cc.map (fun cs=>(ps.map (fun p=>(p.sign:F)*f ds cs p)).sum)).sum)).sum=_
  have h : (dd.map (fun ds=>(cc.map (fun cs=>(ps.map (fun p=>(p.sign:F)*f ds cs p)).sum)).sum)).sum =
      (dd.map (fun ds=>(ps.map (fun p=>(cc.map (fun cs=>(p.sign:F)*f ds cs p)).sum)).sum)).sum := by
    apply congrArg (fun l : List F=>l.sum)
    apply List.map_congr_left
    intro ds _
    exact CubicDeterminantListLaws.sum_exchange cc ps (fun cs p=>(p.sign:F)*f ds cs p)
  rw [h,CubicDeterminantListLaws.sum_exchange]
  unfold mergedCoefficient
  change (ps.map (fun p=>(dd.map (fun ds=>(cc.map (fun cs=>(p.sign:F)*f ds cs p)).sum)).sum)).sum=_
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  simp only [CubicDeterminantListLaws.sum_map_mul_left]
  rw [show (dd.map (fun ds=>(cc.map (fun cs=>f ds cs p)).sum)).sum = _ from
    perm_coefficient_merged m a b k z r D C p hnat]

set_option maxHeartbeats 1500000 in
theorem merged_coefficient_zero_below_gap {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (D C : Nat) (hnat : Function.Injective fun x : Nat=>(x:F))
    (two : (2:F)≠ 0) (low : 160000*D+82400*n*C+80000*n< 70591*n^2) :
    mergedCoefficient m a b k z r D C=0 := by
  rw [←finite_coeff_eq_merged m a b k z r D C hnat]
  exact CubicActualRankAndCoefficients.actual_bivariate_complete_determinant_zero
    m a b k z r D C two low

set_option maxHeartbeats 1500000 in
def exponentialMatrix {n : Nat} (exp : F→ F) (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (Z Y : F) : Fin n→ Fin n→ F :=
  fun i j=>(Z*(m*z j))^(k i)*(fac (k i):F)⁻¹*exp (Z*(a i*z j)+Y*(b i*r j))

set_option maxHeartbeats 1500000 in
theorem actual_exponential_matrix {K L R S : Nat} (hL : 0< L) (exp : F→ F)
    (ell lam C Z Y : F) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) :
    centeredExpArray hL exp ell lam C Z Y m cols =
      exponentialMatrix exp 1 (fun i=>tau hL i*ell) (fun i=> -(tau hL i*lam))
        (fun i=>(CubicActualSelectedMinor.decodeRow hL i).1.val)
        (fun j=>(((cols j).1.val*m+(cols j).2.val:Nat):F)-C) (fun j=>((cols j).1.val:F)) Z Y := by
  funext i j
  simp only [centeredExpArray,exponentialMatrix,Lean.Grind.Semiring.one_mul]
  let x := (((cols j).1.val*m+(cols j).2.val:Nat):F)
  let k := (CubicActualSelectedMinor.decodeRow hL i).1.val
  let t := (tau hL i : F)
  have ea : Z*x-Z*C=Z*(x-C) := by grind only
  have eb : Z*t*ell*x-Z*t*ell*C-Y*t*((cols j).1.val:F)*lam=
      Z*(t*ell*(x-C))+Y*(-(t*lam)*((cols j).1.val:F)) := by grind only
  change ((fac k:F)⁻¹*(Z*x-Z*C)^k)*exp (Z*t*ell*x-Z*t*ell*C-Y*t*((cols j).1.val:F)*lam)=
    (Z*(x-C))^k*(fac k:F)⁻¹*exp (Z*(t*ell*(x-C))+Y*(-(t*lam)*((cols j).1.val:F)))
  rw [ea,eb,Lean.Grind.CommSemiring.mul_comm ((fac k:F)⁻¹) ((Z*(x-C))^k)]

set_option maxHeartbeats 1500000 in
theorem product_pow_sum {I : Type} (xs : List I) (x : F) (k : I→ Nat) :
    (xs.map (fun i=>x^(k i))).prod=x^(xs.map k).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,Lean.Grind.Semiring.pow_zero]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,Lean.Grind.Semiring.pow_add]

set_option maxHeartbeats 1500000 in
theorem permutation_exponential_merge {n : Nat} (exp : F→ F) (he : ExpLaws exp)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (Z Y : F)
    (p : CubicPermutationWindow.SignedPermutation n) :
    ((List.finRange n).map (fun i=>exponentialMatrix exp m a b k z r Z Y i (p.fn i))).prod =
      (Z^((List.finRange n).map k).sum*
        ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
      exp (Z*((List.finRange n).map (fun i=>a i*z (p.fn i))).sum+
        Y*((List.finRange n).map (fun i=>b i*r (p.fn i))).sum) := by
  have e : ((List.finRange n).map (fun i=>exponentialMatrix exp m a b k z r Z Y i (p.fn i))) =
      ((List.finRange n).map (fun i=>(Z^(k i)*rowPrefactor m (z (p.fn i)) (k i))*
        exp (Z*(a i*z (p.fn i))+Y*(b i*r (p.fn i))))) := by
    apply List.map_congr_left
    intro i hi
    simp only [exponentialMatrix,Lean.Grind.CommSemiring.mul_pow,rowPrefactor,Lean.Grind.Semiring.mul_assoc]
  rw [e,CubicDeterminantListLaws.product_map_pair,CubicDeterminantListLaws.product_map_pair,
    product_pow_sum,exp_sum _ he,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_left,CubicDeterminantListLaws.sum_map_mul_left]

set_option maxHeartbeats 1500000 in
theorem complete_exponential_determinant_value {n : Nat} (exp : F→ F) (he : ExpLaws exp)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (Z Y : F) :
    numericDet (exponentialMatrix exp m a b k z r Z Y) (completeChoices F n) =
      ((completePerms n).map (fun p=>(p.sign:F)*
        ((Z^((List.finRange n).map k).sum*
          ((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
        exp (Z*((List.finRange n).map (fun i=>a i*z (p.fn i))).sum+
          Y*((List.finRange n).map (fun i=>b i*r (p.fn i))).sum)))).sum := by
  rw [numeric_det_complete_row_term]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  rw [permutation_exponential_merge _ he]

end CubicActualCauchyCoefficient

namespace CubicFiniteMagnitude

open Lean.Grind Std CubicFactorialCauchy
open CubicDeterminantConstants (fac)
local instance cubicBoundNatCast25 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
structure Magnitude (mag : F→ E) : Prop where
  zero : mag 0=0
  one : mag 1=1
  nonnegative : ∀ z,0≤ mag z
  sum_le : ∀ z w,mag (z+w)≤ mag z+mag w
  multiply : ∀ z w,mag (z*w)=mag z*mag w
  inverse : ∀ z,mag z⁻¹=(mag z)⁻¹
  naturals : ∀ n : Nat,mag (n:F)=(n:E)

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_pow (mag : F→ E) (hm : Magnitude mag) (z : F) (n : Nat) :
    mag (z^n)=(mag z)^n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,hm.one]
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,hm.multiply,ih]

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_ecoef (mag : F→ E) (hm : Magnitude mag) (z : F) (n : Nat) :
    mag (ecoef z n)=ecoef (mag z) n := by
  simp only [ecoef,hm.multiply,hm.inverse,hm.naturals,magnitude_pow mag hm]

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_shift_ecoef (mag : F→ E) (hm : Magnitude mag) (z : F) (k d : Nat) :
    mag (shift k (ecoef z) d)=shift k (ecoef (mag z)) d := by
  by_cases h : k≤ d <;> simp only [shift,h,if_true,if_false,hm.zero,magnitude_ecoef mag hm]

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_prod {I : Type} (mag : F→ E) (hm : Magnitude mag)
    (xs : List I) (f : I→ F) :
    mag ((xs.map f).prod)=(xs.map (fun i=>mag (f i))).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,hm.one]
  | cons a xs ih => simp only [List.map_cons,List.prod_cons,hm.multiply,ih]

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem sum_order {I : Type} (s : List I) (f g : I→ E) (h : ∀ x∈ s,f x≤ g x) :
    (s.map f).sum≤ (s.map g).sum := by
  induction s with
  | nil => exact IsPreorder.le_refl _
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons]
    exact OrderedAdd.add_le_add (h a List.mem_cons_self) (ih (fun x hx=>h x (List.mem_cons_of_mem a hx)))

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_sum {I : Type} (mag : F→ E) (hm : Magnitude mag)
    (xs : List I) (f : I→ F) :
    mag ((xs.map f).sum)≤ (xs.map (fun i=>mag (f i))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,hm.zero]; exact IsPreorder.le_refl _
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact IsPreorder.le_trans _ _ _ (hm.sum_le _ _) (OrderedAdd.add_le_add (IsPreorder.le_refl _) ih)

set_option maxHeartbeats 1500000 in
theorem integer_power_mul {A : Type} [Lean.Grind.Field A] (x : A) (u v : Nat) :
    x^(u*v)=(x^u)^v := by
  induction v with
  | zero => simp only [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
  | succ v ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,ih,Lean.Grind.Semiring.pow_succ]

set_option maxHeartbeats 1500000 in
theorem pow_le_of_one_lt (x : E) (hx : 1< x) (u v : Nat) (h : u≤ v) : x^u≤ x^v := by
  rcases Nat.lt_or_eq_of_le h with h|h
  · exact Preorder.le_of_lt (CubicOrderedAlgebra.powers_strict_inc x hx u v h)
  · subst v
    exact IsPreorder.le_refl _

set_option maxHeartbeats 1500000 in
def rectSum {A : Type} [Lean.Grind.Field A] (xs ys : List Nat) (f : Nat→ Nat→ A) : A :=
  (xs.map (fun d=>(ys.map (f d)).sum)).sum

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem rect_sum_order (xs ys : List Nat) (f g : Nat→ Nat→ E)
    (h : ∀ d∈ xs,∀ c∈ ys,f d c≤ g d c) :
    rectSum xs ys f≤ rectSum xs ys g := by
  apply sum_order
  intro d hd
  exact sum_order ys _ _ (h d hd)

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem magnitude_rect_sum (mag : F→ E) (hm : Magnitude mag) (xs ys : List Nat)
    (f : Nat→ Nat→ F) :
    mag (rectSum xs ys f)≤ rectSum xs ys (fun d c=>mag (f d c)) := by
  unfold rectSum
  apply IsPreorder.le_trans _ _ _ (magnitude_sum mag hm xs _)
  apply sum_order
  intro d hd
  exact magnitude_sum mag hm ys (f d)

set_option maxHeartbeats 1500000 in
theorem rect_sum_const_left {A : Type} [Lean.Grind.Field A] (xs ys : List Nat) (a : A)
    (f : Nat→ Nat→ A) :
    a*rectSum xs ys f=rectSum xs ys (fun d c=>a*f d c) := by
  simp only [rectSum,CubicDeterminantListLaws.sum_map_mul_left]

set_option maxHeartbeats 1500000 in
theorem rect_sum_exchange {A I : Type} [Lean.Grind.Field A] (xs ys : List Nat) (is : List I)
    (f : Nat→ Nat→ I→ A) :
    rectSum xs ys (fun d c=>(is.map (f d c)).sum) =
      (is.map (fun i=>rectSum xs ys (fun d c=>f d c i))).sum := by
  unfold rectSum
  have e : (xs.map (fun d=>(ys.map (fun c=>(is.map (f d c)).sum)).sum)).sum =
      (xs.map (fun d=>(is.map (fun i=>(ys.map (fun c=>f d c i)).sum)).sum)).sum := by
    apply congrArg (fun p : List A=>p.sum)
    apply List.map_congr_left
    intro d hd
    exact CubicDeterminantListLaws.sum_exchange ys is (f d)
  rw [e,CubicDeterminantListLaws.sum_exchange]

set_option maxHeartbeats 1500000 in
theorem rect_norm_gap (mag : F→ E) (hm : Magnitude mag) (xs ys : List Nat)
    (f : Nat→ Nat→ F) (w : Nat→ Nat→ Nat) (scale : E) (s1 : 1< scale) (H : Nat)
    (zero_low : ∀ d∈ xs,∀ c∈ ys,w d c< H→ f d c=0) :
    scale^H*mag (rectSum xs ys f)≤
      rectSum xs ys (fun d c=>scale^(w d c)*mag (f d c)) := by
  have hs : 0≤ scale^H :=
    Preorder.le_of_lt (CubicOrderedAlgebra.power_positive scale
      (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one s1) H)
  have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (magnitude_rect_sum mag hm xs ys f) hs
  rw [rect_sum_const_left] at h
  apply IsPreorder.le_trans _ _ _ h
  apply rect_sum_order
  intro d hd c hc
  by_cases low : w d c< H
  · simp only [zero_low d hd c hc low,hm.zero,Lean.Grind.Semiring.mul_zero]
    exact IsPreorder.le_refl _
  · exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (pow_le_of_one_lt scale s1 H _ (by omega))
      (hm.nonnegative _)

end CubicFiniteMagnitude

namespace CubicActualMajorant

open Lean.Grind Std CubicFactorialCauchy CubicFiniteMagnitude CubicActualCauchyCoefficient
open CubicCompletePermutations (completePerms)
open CubicDeterminantConstants (fac)
local instance cubicBoundNatCast26 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast27 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
def gapWeight (n d c : Nat) : Nat := 160000*d+82400*n*c
set_option maxHeartbeats 1500000 in
def gapThreshold (n : Nat) : Nat := 70591*n^2-80000*n

set_option maxHeartbeats 1500000 in
def partialExp (x : E) (D : Nat) : E := ((List.range (D+1)).map (ecoef x)).sum

set_option maxHeartbeats 1500000 in
def exposedTerm {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (p : CubicPermutationWindow.SignedPermutation n) (d c : Nat) : F :=
  (p.sign:F)*
    (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod*
      shift ((List.finRange n).map k).sum (ecoef ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum) d*
      ecoef ((List.finRange n).map (fun i=>b i*r (p.fn i))).sum c)

set_option maxHeartbeats 1500000 in
def prefNorm {n : Nat} (mag : F→ E) (m : F) (k : Fin n→ Nat) (z : Fin n→ F)
    (p : CubicPermutationWindow.SignedPermutation n) : E :=
  mag (p.sign:F)*mag (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)

set_option maxHeartbeats 1500000 in
def argNorm {n : Nat} (mag : F→ E) (a z : Fin n→ F)
    (p : CubicPermutationWindow.SignedPermutation n) : E :=
  mag (((List.finRange n).map (fun i=>a i*z (p.fn i))).sum)

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem exp_coeff_scale (q x : E) (d : Nat) : q^d*ecoef x d=ecoef (q*x) d := by
  rw [ecoef,ecoef,Lean.Grind.CommSemiring.mul_pow,Lean.Grind.Semiring.mul_assoc]

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem exp_shift_scale (q x : E) (P d : Nat) :
    q^d*shift P (ecoef x) d=q^P*shift P (ecoef (q*x)) d := by
  by_cases h : P≤ d
  · simp only [shift,h,if_true]
    have e : q^d=q^P*q^(d-P) := by rw [←Lean.Grind.Semiring.pow_add,Nat.add_sub_of_le h]
    rw [e,Lean.Grind.Semiring.mul_assoc,exp_coeff_scale]
  · simp only [shift,h,if_false,Lean.Grind.Semiring.mul_zero]

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem sum_shift_ecoef (x : E) (P D : Nat) :
    ((List.range (D+1)).map (shift P (ecoef x))).sum=shift P (partialExp x) D := by
  have h := conv_shift_left (ecoef x) (fun _=>(1:E)) P D
  have e : conv (ecoef x) (fun _=>(1:E))=partialExp x := by
    funext t
    simp only [conv,Lean.Grind.Semiring.mul_one,partialExp]
  rw [e] at h
  simpa only [conv,Lean.Grind.Semiring.mul_one] using h

set_option maxHeartbeats 1500000 in
theorem power_nonnegative (x : E) (hx : 0≤ x) (d : Nat) : 0≤ x^d := by
  induction d with
  | zero => simpa only [Lean.Grind.Semiring.pow_zero] using (Preorder.le_of_lt (Lean.Grind.OrderedRing.zero_lt_one (R:=E)))
  | succ d ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hx

set_option maxHeartbeats 1500000 in
theorem coefficient_nonnegative (x : E) (hx : 0≤ x) (d : Nat) : 0≤ ecoef x d := by
  exact Lean.Grind.OrderedRing.mul_nonneg (power_nonnegative x hx d)
    (Lean.Grind.Field.IsOrdered.inv_nonneg_iff.mpr Lean.Grind.OrderedRing.natCast_nonneg)

set_option maxHeartbeats 1500000 in
theorem partial_exp_nonnegative (x : E) (hx : 0≤ x) (d : Nat) : 0≤ partialExp x d := by
  unfold partialExp
  have z (s : List Nat) : 0≤ (s.map (ecoef x)).sum := by
    induction s with
    | nil => exact IsPreorder.le_refl _
    | cons a s ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := OrderedAdd.add_le_add (coefficient_nonnegative x hx a) ih
      simpa only [Lean.Grind.Semiring.add_zero] using h
  exact z _

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem term_weight_exact {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (q : E)
    (p : CubicPermutationWindow.SignedPermutation n) (d c : Nat) :
    q^(gapWeight n d c)*mag (exposedTerm m a b k z r p d c) =
      (prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        shift ((List.finRange n).map k).sum (ecoef (q^160000*argNorm mag a z p)) d)*
      ecoef (q^(82400*n)*argNorm mag b r p) c := by
  simp only [gapWeight,Lean.Grind.Semiring.pow_add,integer_power_mul q 160000 d,
    integer_power_mul q (82400*n) c,exposedTerm,hm.multiply,
    magnitude_shift_ecoef mag hm,magnitude_ecoef mag hm]
  let R := q^160000
  let Y := q^(82400*n)
  let P := ((List.finRange n).map k).sum
  let A := argNorm mag a z p
  let B := argNorm mag b r p
  change R^d*Y^c*(mag (p.sign:F)*
    (mag (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
      shift P (ecoef A) d*ecoef B c))=_
  calc
    _ = (prefNorm mag m k z p*(R^d*shift P (ecoef A) d))*(Y^c*ecoef B c) := by
      unfold prefNorm
      grind only
    _ = _ := by rw [exp_shift_scale,exp_coeff_scale,←Lean.Grind.Semiring.mul_assoc (prefNorm mag m k z p) (R^P)]
omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem rectangular_product (xs ys : List Nat) (a : E) (f g : Nat→ E) :
    rectSum xs ys (fun d c=>(a*f d)*g c)=
      (a*(xs.map f).sum)*(ys.map g).sum := by
  unfold rectSum
  have h : (xs.map (fun d=>(ys.map (fun c=>(a*f d)*g c)).sum)).sum =
      (xs.map (fun d=>(a*f d)*(ys.map g).sum)).sum := by
    apply congrArg (fun l : List E=>l.sum)
    apply List.map_congr_left
    intro d hd
    rw [CubicDeterminantListLaws.sum_map_mul_left]
  rw [h,CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_mul_left]

set_option maxHeartbeats 1500000 in
def actualPartialBound {n : Nat} (mag : F→ E) (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (q : E) (D C : Nat) : E :=
  ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
    shift ((List.finRange n).map k).sum (partialExp (q^160000*argNorm mag a z p)) D*
    partialExp (q^(82400*n)*argNorm mag b r p) C)).sum

set_option maxHeartbeats 1500000 in
theorem actual_weighted_partial_bound {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (D C : Nat)
    (hnat : Function.Injective fun x : Nat=>(x:F)) (two : (2:F)≠ 0) :
    q^(gapThreshold n)*mag (rectSum (List.range (D+1)) (List.range (C+1))
          (mergedCoefficient m a b k z r)) ≤
      actualPartialBound mag m a b k z r q D C := by
  let ds := List.range (D+1)
  let cs := List.range (C+1)
  let ps := completePerms n
  let f := mergedCoefficient m a b k z r
  have zeroL : ∀ d∈ ds,∀ c∈ cs,gapWeight n d c< gapThreshold n→ f d c=0 := by
    intro d hd c hc low
    have low' : 160000*d+82400*n*c+80000*n< 70591*n^2 := by
      simp only [gapWeight,gapThreshold] at low
      omega
    exact merged_coefficient_zero_below_gap m a b k z r d c hnat two low'
  have h := rect_norm_gap mag hm ds cs f (gapWeight n) q hq (gapThreshold n) zeroL
  apply IsPreorder.le_trans _ _ _ h
  have h2 : rectSum ds cs (fun d c=>q^(gapWeight n d c)*mag (f d c))≤
      rectSum ds cs (fun d c=>(ps.map (fun p=>q^(gapWeight n d c)*mag (exposedTerm m a b k z r p d c))).sum) := by
    apply rect_sum_order
    intro d hd c hc
    rw [CubicDeterminantListLaws.sum_map_mul_left]
    apply Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left _ (Preorder.le_of_lt
      (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq) _))
    exact magnitude_sum mag hm ps (fun p=>exposedTerm m a b k z r p d c)
  apply IsPreorder.le_trans _ _ _ h2
  rw [rect_sum_exchange]
  unfold actualPartialBound
  apply sum_order
  intro p hp
  simp only [term_weight_exact mag hm,rectangular_product,ds,cs,sum_shift_ecoef,partialExp]
  exact IsPreorder.le_refl _

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem shift_partial_bound (x : E) (P D : Nat) (M : E) (hM : 0≤ M)
    (h : ∀ t,partialExp x t≤ M) :
    shift P (partialExp x) D≤ M := by
  unfold shift
  by_cases e : P≤ D
  · simpa only [e,if_true] using h (D-P)
  · simpa only [e,if_false] using hM

set_option maxHeartbeats 1500000 in
theorem bound_partial_by_majorants {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (D C : Nat)
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→ E)
    (hM1 : ∀ p,0≤ M1 p)
    (h1 : ∀ p t,partialExp (q^160000*argNorm mag a z p) t≤ M1 p)
    (h2 : ∀ p t,partialExp (q^(82400*n)*argNorm mag b r p) t≤ M2 p) :
    actualPartialBound mag m a b k z r q D C≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  unfold actualPartialBound
  apply sum_order
  intro p hp
  have q0 := Preorder.le_of_lt (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq)
  let v := prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum
  have v0 : 0≤ v := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (hm.nonnegative _) (hm.nonnegative _))
    (power_nonnegative _ (power_nonnegative _ q0 _) _)
  refine IsPreorder.le_trans _ (v*M1 p*partialExp (q^(82400*n)*argNorm mag b r p) C) _ ?_ ?_
  · exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (shift_partial_bound _ _ _ _ (hM1 p) (h1 p)) v0)
      (partial_exp_nonnegative _ (Lean.Grind.OrderedRing.mul_nonneg (power_nonnegative _ q0 _) (hm.nonnegative _)) _)
  · exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (h2 p C) (Lean.Grind.OrderedRing.mul_nonneg v0 (hM1 p))

end CubicActualMajorant

namespace CubicMagnitudeLimit

open Lean.Grind Std CubicFiniteMagnitude
local instance cubicBoundNatCast28 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
def Approaches (mag : F→ E) (f : Nat→ F) (x : F) : Prop :=
  ∀ ε : E,0< ε→∃ N : Nat,∀ n≥ N,mag (f n-x)< ε

set_option maxHeartbeats 1500000 in
theorem mag_neg (mag : F→ E) (hm : Magnitude mag) (x : F) : mag (-x)=mag x := by
  have m := hm.multiply (-1) (-1)
  have e : (-1:F)*(-1)=1 := by grind only
  rw [e,hm.one] at m
  have p := hm.nonnegative (-1)
  have h1 := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have nz : mag (-1)+1≠ 0 := by grind only
  have eq := Lean.Grind.Field.mul_inv_cancel nz
  have c : mag (-1)=1 := by grind only
  have t : -x=(-1:F)*x := by grind only
  rw [t,hm.multiply,c,Lean.Grind.Semiring.one_mul]

set_option maxHeartbeats 1500000 in
theorem mag_sub_reverse (mag : F→ E) (hm : Magnitude mag) (x y : F) :
    mag (x-y)=mag (y-x) := by
  have z : x-y=-(y-x) := by grind only
  rw [z,mag_neg mag hm]

omit [LE E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem approaches_after_index_shift (mag : F→ E) (f : Nat→ F) (x : F) (P : Nat)
    (h : Approaches mag f x) : Approaches mag (CubicFactorialCauchy.shift P f) x := by
  intro ε he
  obtain ⟨T,hT⟩ := h ε he
  refine ⟨P+T,?_⟩
  intro n hn
  have p : P≤ n := by omega
  simpa only [CubicFactorialCauchy.shift,p,if_true] using hT (n-P) (by omega)

omit [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem approaches_constant (mag : F→ E) (hm : Magnitude mag) (x : F) :
    Approaches mag (fun _=>x) x := by
  intro ε he
  refine ⟨0,?_⟩
  intro n hn
  have t : x-x=0 := by grind only
  simpa only [t,hm.zero] using he

set_option maxHeartbeats 1500000 in
theorem approaches_add (mag : F→ E) (hm : Magnitude mag) (f g : Nat→ F) (x y : F)
    (hf : Approaches mag f x) (hg : Approaches mag g y) :
    Approaches mag (fun n=>f n+g n) (x+y) := by
  intro ε he
  have two : (0:E)< 2 := by have h := Lean.Grind.OrderedRing.zero_lt_one (R:=E); grind only
  have u : (2:E)*2⁻¹=1 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two)
  let d := ε*(2:E)⁻¹
  have d0 : 0< d := Lean.Grind.OrderedRing.mul_pos he (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr two)
  have da : d+d=ε := by unfold d; grind only
  obtain ⟨A,hA⟩ := hf d d0
  obtain ⟨B,hB⟩ := hg d d0
  refine ⟨max A B,?_⟩
  intro n hn
  have fa := hA n (Nat.le_trans (Nat.le_max_left A B) hn)
  have gb := hB n (Nat.le_trans (Nat.le_max_right A B) hn)
  have r : f n+g n-(x+y)=(f n-x)+(g n-y) := by grind only
  rw [r,←da]
  exact Preorder.lt_of_le_of_lt (hm.sum_le _ _) (OrderedAdd.add_lt_add fa gb)

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem perturbation_ball (mag : F→ E) (hm : Magnitude mag) (x z : F) :
    mag z≤ mag x+mag (z-x) := by
  have e : z=x+(z-x) := by grind only
  have h := hm.sum_le x (z-x)
  simpa only [←e] using h

set_option maxHeartbeats 1500000 in
theorem approaches_mul (mag : F→ E) (hm : Magnitude mag) (f g : Nat→ F) (x y : F)
    (hf : Approaches mag f x) (hg : Approaches mag g y) :
    Approaches mag (fun n=>f n*g n) (x*y) := by
  intro ε he
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  let B1 := 2+mag x
  let B2 := 1+mag y
  have b1 : 0< B1 := by
    have hx := hm.nonnegative x
    unfold B1
    grind only
  have b2 : 0< B2 := by
    have hy := hm.nonnegative y
    unfold B2
    grind only
  have b0 : 0< B1+B2 := by grind only
  have bli := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt b0)
  let d := ε*(B1+B2)⁻¹
  have d0 : 0< d := Lean.Grind.OrderedRing.mul_pos he (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr b0)
  have db : B1*d+B2*d=ε := by unfold d; grind only
  obtain ⟨T,hT⟩ := hf 1 one
  obtain ⟨U,hU⟩ := hf d d0
  obtain ⟨V,hV⟩ := hg d d0
  refine ⟨max T (max U V),?_⟩
  intro n hn
  have hb := hT n (by omega)
  have hu := hU n (by omega)
  have hv := hV n (by omega)
  have bx : mag (f n)≤ B1 := by
    have u := perturbation_ball mag hm x (f n)
    unfold B1
    grind only
  have by' : mag y≤ B2 := by unfold B2; grind only
  have e : f n*g n-x*y=f n*(g n-y)+(f n-x)*y := by grind only
  have a := hm.sum_le (f n*(g n-y)) ((f n-x)*y)
  rw [hm.multiply,hm.multiply] at a
  have d1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right bx (hm.nonnegative (g n-y))
  have d2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left by' (hm.nonnegative (f n-x))
  have da1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hv b1
  have da2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hu b2
  rw [Lean.Grind.CommSemiring.mul_comm d B2] at da2
  rw [e,←db]
  exact Preorder.lt_of_le_of_lt
    (IsPreorder.le_trans _ _ _ a (OrderedAdd.add_le_add d1 d2)) (OrderedAdd.add_lt_add da1 da2)

set_option maxHeartbeats 1500000 in
theorem approaches_sum {I : Type} (mag : F→ E) (hm : Magnitude mag) (xs : List I)
    (f : I→ Nat→ F) (x : I→ F) (h : ∀ i∈ xs,Approaches mag (f i) (x i)) :
    Approaches mag (fun n=>(xs.map (fun i=>f i n)).sum) (xs.map x).sum := by
  induction xs with
  | nil => exact approaches_constant mag hm 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact approaches_add mag hm (f a) _ (x a) _ (h a List.mem_cons_self)
      (ih (fun i hi=>h i (List.mem_cons_of_mem a hi)))

set_option maxHeartbeats 1500000 in
theorem norm_upper_of_approaches (mag : F→ E) (hm : Magnitude mag) (f : Nat→ F) (x : F)
    (lim : Approaches mag f x) (a M : E) (a0 : 0< a) (h : ∀ n,a*mag (f n)≤ M) :
    a*mag x≤ M := by
  apply Classical.byContradiction
  intro bad
  have gap : 0< a*mag x-M := by grind only
  let ε := (a*mag x-M)*a⁻¹
  have ε0 : 0< ε := Lean.Grind.OrderedRing.mul_pos gap (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr a0)
  have aε : a*ε=a*mag x-M := by
    unfold ε
    have c := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt a0)
    grind only
  obtain ⟨T,hT⟩ := lim ε ε0
  have ht := hT T (Nat.le_refl _)
  have hx := perturbation_ball mag hm (f T) x
  rw [mag_sub_reverse mag hm x (f T)] at hx
  have ha := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hx (Preorder.le_of_lt a0)
  have he := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left ht a0
  have hT' := h T
  grind only

end CubicMagnitudeLimit

namespace CubicDeterminantLimit

open Lean.Grind Std CubicFiniteMagnitude CubicMagnitudeLimit CubicActualMajorant
  CubicActualCauchyCoefficient CubicExponentialCentering
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
open CubicFactorialCauchy (shift ecoef)
local instance cubicBoundNatCast29 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast30 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
def prefValue {n : Nat} (m : F) (k : Fin n→ Nat) (z : Fin n→ F)
    (p : CubicPermutationWindow.SignedPermutation n) : F :=
  (p.sign:F)*((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod

set_option maxHeartbeats 1500000 in
def argValue {n : Nat} (a z : Fin n→ F) (p : CubicPermutationWindow.SignedPermutation n) : F :=
  ((List.finRange n).map (fun i=>a i*z (p.fn i))).sum

set_option maxHeartbeats 1500000 in
theorem merged_rectangular_value {n : Nat}
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (D C : Nat) :
    rectSum (List.range (D+1)) (List.range (C+1)) (mergedCoefficient m a b k z r) =
      ((completePerms n).map (fun p=>prefValue m k z p*
        shift ((List.finRange n).map k).sum (partialExp (argValue a z p)) D*
        partialExp (argValue b r p) C)).sum := by
  unfold mergedCoefficient
  rw [rect_sum_exchange]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro p hp
  simp only [argValue,prefValue,←Lean.Grind.Semiring.mul_assoc,rectangular_product,sum_shift_ecoef,partialExp]

set_option maxHeartbeats 1500000 in
def TaylorHypothesis (mag : F→ E) (exp : F→ F) : Prop :=
  ∀ z : F,Approaches mag (partialExp z) (exp z)

set_option maxHeartbeats 1500000 in
theorem actual_determinant_taylor_limit {n : Nat}
    (mag : F→ E) (hm : Magnitude mag) (exp : F→ F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) :
    Approaches mag (fun D=>rectSum (List.range (D+1)) (List.range (D+1))
      (mergedCoefficient m a b k z r))
      (numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n)) := by
  have v : numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n) =
      ((completePerms n).map (fun p=>prefValue m k z p*exp (argValue a z p)*exp (argValue b r p))).sum := by
    rw [complete_exponential_determinant_value exp he]
    simp only [Lean.Grind.Semiring.one_pow,Lean.Grind.Semiring.one_mul,prefValue,argValue,he.add,Lean.Grind.Semiring.mul_assoc]
  rw [v]
  simp only [merged_rectangular_value]
  apply approaches_sum mag hm
  intro p hp
  apply approaches_mul mag hm
  · apply approaches_mul mag hm
    · exact approaches_constant mag hm _
    · exact approaches_after_index_shift mag _ _ _ (hTaylor _)
  · exact hTaylor _

set_option maxHeartbeats 1500000 in
theorem actual_determinant_weighted_majorant {n : Nat}
    (mag : F→ E) (hm : Magnitude mag) (exp : F→ F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (two : (2:F)≠ 0) (hnat : Function.Injective fun v : Nat=>(v:F))
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→ E)
    (hM1 : ∀ p,0≤ M1 p)
    (h1 : ∀ p t,partialExp (q^160000*argNorm mag a z p) t≤ M1 p)
    (h2 : ∀ p t,partialExp (q^(82400*n)*argNorm mag b r p) t≤ M2 p) :
    q^(gapThreshold n)*mag (numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n))≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^160000)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  have lim := actual_determinant_taylor_limit mag hm exp he hTaylor m a b k z r
  refine norm_upper_of_approaches mag hm _ _ lim _ _
    (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq) _) ?_
  intro n'
  exact IsPreorder.le_trans _ _ _
    (actual_weighted_partial_bound mag hm m a b k z r q hq n' n' hnat two)
    (bound_partial_by_majorants mag hm m a b k z r q hq n' n' M1 M2 hM1 h1 h2)

end CubicDeterminantLimit

namespace CubicCanonicalArchCapacity

open Lean.Grind Std CubicLaurentWindow CubicPermutationWindow CubicCapacity

set_option maxHeartbeats 1500000 in
def rowDegree {K L : Nat} (i : Fin (K*L)) : Nat := i.val/L
set_option maxHeartbeats 1500000 in
def rowPhase {K L : Nat} (i : Fin (K*L)) : Nat := i.val%L

set_option maxHeartbeats 1500000 in
theorem canonical_rows {K L : Nat} (hL : 0< L) :
    (rowPairs (rowDegree (K:=K) (L:=L)) rowPhase).Perm (rect K L) := by
  have ri : Function.Injective (fun i : Fin (K*L)=>(rowDegree i,rowPhase i)) := by
    intro i j e
    have d := congrArg Prod.fst e
    have m := congrArg Prod.snd e
    have a := Nat.mod_add_div i.val L
    have b := Nat.mod_add_div j.val L
    change i.val/L=j.val/L at d
    change i.val%L=j.val%L at m
    rw [d,m,b] at a
    exact Fin.ext a.symm
  exact row_full_rect rowDegree rowPhase rfl ri
    (fun i => (Nat.div_lt_iff_lt_mul hL).mpr i.isLt) (fun i => Nat.mod_lt _ hL)

set_option maxHeartbeats 1500000 in
theorem swap_grid_nodup {K L R S : Nat} (cols : Fin (K*L)→ Fin R×Fin S)
    (hc : Function.Injective cols) (wIsSecond : Bool) :
    (colPairs (fun j=>if wIsSecond then (cols j).1.val else (cols j).2.val)
      (fun j=>if wIsSecond then (cols j).2.val else (cols j).1.val)).Nodup := by
  cases wIsSecond
  · apply pair_list_nodup
    intro i j e
    exact hc (Prod.ext (Fin.ext (congrArg Prod.snd e)) (Fin.ext (congrArg Prod.fst e)))
  · apply pair_list_nodup
    intro i j e
    exact hc (Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))

set_option maxHeartbeats 1500000 in
theorem signed_square_nat_abs (d : Int) : (d.natAbs:Int)^2=d^2 := by
  rcases Int.natAbs_eq d with h|h
  · rw [←h]
  · have e : d^2=(-((d.natAbs:Int)))^2 := congrArg (fun z:Int=>z^2) h
    rw [e]
    grind only

set_option maxHeartbeats 1500000 in
theorem column_capacity_coordinate {K L R S : Nat} (cols : Fin (K*L)→ Fin R×Fin S)
    (hc : Function.Injective cols) (p : SignedPermutation (K*L))
    (a b : Nat) (ha : 0< a) (hb : 0< b) (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int))) :
    b*(doubledCenter L rowPhase (fun j=>(cols j).1.val) p).natAbs < a*(K*L)*L*R ∧
    b*(doubledCenter L rowPhase (fun j=>(cols j).2.val) p).natAbs < a*(K*L)*L*S := by
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  have rows := canonical_rows (K:=K) hL
  have sndPart {U V : Nat} (r w : Fin (K*L)→ Nat) (hU : 0< U) (hV : 0< V)
      (h : (b:Int)^2*((U:Int)*(V:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
      (nd : (colPairs r w).Nodup) (hr : ∀ i,r i< U) (hw : ∀ i,w i< V) :
      b*(doubledCenter L rowPhase w p).natAbs < a*(K*L)*L*V := by
    let d := doubledCenter L rowPhase w p
    have cs := exact_laurent_centered_capacity rowDegree rowPhase r w p rows nd
      (pair_list_subset_rect r w U V hr hw)
    have hsq : 36*(d.natAbs:Int)^2≤ ((K:Int)*(L:Int))*((L:Int)^2-1)*(U:Int)*(V:Int)*((V:Int)^2-1) := by
      rw [signed_square_nat_abs d]
      unfold rowVal colVal at cs
      have e : ((K:Int)*(L:Int))*((L:Int)^2-1)*(U:Int)*(V:Int)*((V:Int)^2-1)=
          ((K:Int)*(L:Int)*((L:Int)^2-1))*((U:Int)*(V:Int)*((V:Int)^2-1)) := by grind only
      rw [e]
      exact cs
    have T := capacity_ratio_bound (d.natAbs:Int) ((K:Int)*(L:Int)) (L:Int) U V a b (by omega)
      (Int.mul_pos (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) hsq h
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul] using T
  have shapeSwap : (b:Int)^2*((S:Int)*(R:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)) := by
    rwa [Int.mul_comm (S:Int) (R:Int)]
  exact ⟨sndPart w r hS hR shapeSwap (swap_grid_nodup cols hc false)
      (fun j=>(cols j).2.isLt) (fun j=>(cols j).1.isLt),
    sndPart r w hR hS shape (swap_grid_nodup cols hc true)
      (fun j=>(cols j).1.isLt) (fun j=>(cols j).2.isLt)⟩

set_option maxHeartbeats 1500000 in
theorem rect_sum_first (K L : Nat) :
    island (rect K L) (fun p=>(p.1:Int))=(L:Int)*island (List.range K) (fun k=>(k:Int)) := by
  have H (s : List Nat) :
      island (s.flatMap (fun k=>(List.range L).map (fun j=>(k,j)))) (fun p=>(p.1:Int)) =
      (L:Int)*island s (fun k=>(k:Int)) := by
    induction s with
    | nil => simp [island]
    | cons k s ih =>
      unfold island at ih ⊢
      rw [List.flatMap_cons,List.map_append,List.sum_append_int,ih]
      simp only [List.map_map,Function.comp_def,List.map_cons,List.sum_cons]
      have e := island_const (List.range L) (k:Int)
      simp only [island,List.length_range] at e
      rw [e,Int.mul_add]
  exact H (List.range K)

set_option maxHeartbeats 1500000 in
theorem twice_range_index_sum (K : Nat) :
    2*island (List.range K) (fun k=>(k:Int))=(K:Int)*((K:Int)-1) := by
  induction K with
  | zero => decide
  | succ K ih =>
    unfold island at ih ⊢
    rw [List.range_succ,List.map_append,List.sum_append_int]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,
      Int.natCast_add,Int.natCast_one]
    grind only

set_option maxHeartbeats 1500000 in
theorem canonical_total_degree {K L : Nat} (hK : 0< K) (hL : 0< L) :
    2*((List.finRange (K*L)).map (rowDegree (K:=K) (L:=L))).sum=(K-1)*(K*L) := by
  let z := ((List.finRange (K*L)).map (rowDegree (K:=K) (L:=L))).sum
  have e : (z:Int)=(L:Int)*island (List.range K) (fun k=>(k:Int)) := by
    dsimp only [z]
    rw [int_cast_nat_sum,List.map_map]
    have h := (island_perm (fun (q : Nat×Nat)=>(q.1:Int)) (canonical_rows (K:=K) hL)).trans
      (rect_sum_first K L)
    simpa only [island,rowPairs,List.map_map,Function.comp_def] using h
  have fact := twice_range_index_sum K
  have f : 2*(z:Int)=((K:Int)-1)*((K:Int)*(L:Int)) := by rw [e]; grind only
  have hcast : ((2*z:Nat):Int)=(((K-1)*(K*L):Nat):Int) := by
    simp only [Int.natCast_mul]
    change 2*(z:Int)=((K-1:Nat):Int)*((K:Int)*(L:Int))
    rw [Int.ofNat_sub (by omega : 1≤ K)]
    exact f
  exact Int.ofNat.inj hcast

end CubicCanonicalArchCapacity

namespace CubicPermutationMajorant

open Lean.Grind Std CubicCompletePermutations CubicFiniteMagnitude CubicMagnitudeLimit
open CubicDeterminantConstants (fac)
open CubicActualCauchyCoefficient (rowPrefactor)
open CubicActualMajorant (prefNorm)
local instance cubicBoundNatCast31 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast32 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem count_enumerate {I : Type} (xs : List I) : (enumerate xs).length=fac xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [enumerate,List.length_flatMap]
    have l : ((enumerate xs).map
        (fun t=>((List.range (t.length+1)).map (fun i=>t.insertIdx i a)).length)) =
        (enumerate xs).map (fun _=>xs.length+1) := by
      apply List.map_congr_left
      intro t ht
      rw [List.length_map,List.length_range,((enum_mem_perm xs t).mp ht).length_eq]
    have s (l : List (List I)) : (l.map (fun _=>xs.length+1)).sum=(xs.length+1)*l.length := by
      induction l with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]; omega
    rw [l,s,ih,List.length_cons,fac]

set_option maxHeartbeats 1500000 in
theorem complete_count (n : Nat) : (completePerms n).length=fac n := by
  rw [completePerms,List.length_map,List.length_attach,enumPermLists,count_enumerate,List.length_finRange]

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
theorem magnitude_int_cast (mag : F→ E) (hm : Magnitude mag) (z : Int) :
    mag (z:F)=(z.natAbs:E) := by
  rcases Int.natAbs_eq z with h|h
  · have e := congrArg (fun x : Int=>(x:F)) h
    rw [Lean.Grind.Ring.intCast_natCast] at e
    rw [e,hm.naturals]
  · have e := congrArg (fun x : Int=>(x:F)) h
    rw [Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_natCast] at e
    rw [e,mag_neg mag hm,hm.naturals]

set_option maxHeartbeats 1500000 in
theorem actual_perm_sign_magnitude {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (p : CubicPermutationWindow.SignedPermutation n) (hp : p∈ completePerms n) :
    mag (p.sign:F)=1 := by
  unfold completePerms at hp
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  change mag (((-1:Int)^inversions w.val:Int):F)=1
  rw [Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,magnitude_pow mag hm,mag_neg mag hm,hm.one,
    Lean.Grind.Semiring.one_pow]

set_option maxHeartbeats 1500000 in
theorem pref_norm_product {n : Nat} (mag : F→ E) (hm : Magnitude mag) (m : F)
    (k : Fin n→ Nat) (z : Fin n→ F) (p : CubicPermutationWindow.SignedPermutation n)
    (hp : p∈ completePerms n) :
    prefNorm mag m k z p=
      ((List.finRange n).map (fun i=>
        (mag (m*z (p.fn i)))^(k i)*(fac (k i):E)⁻¹)).prod := by
  rw [prefNorm,actual_perm_sign_magnitude mag hm p hp,Lean.Grind.Semiring.one_mul,magnitude_prod mag hm]
  simp only [rowPrefactor,hm.multiply,magnitude_pow mag hm,hm.inverse,hm.naturals]

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem perm_sum_uniform {n : Nat} (f : CubicPermutationWindow.SignedPermutation n→ E) (V : E)
    (h : ∀ p∈ completePerms n,f p≤ V) :
    ((completePerms n).map f).sum≤ (fac n:E)*V := by
  have t := sum_order (completePerms n) f (fun _=>V) h
  have e (xs : List (CubicPermutationWindow.SignedPermutation n)) :
      (xs.map (fun _=>V)).sum=(xs.length:E)*V := by
    induction xs with
    | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul]
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Lean.Grind.Semiring.natCast_succ]
      grind only
  rwa [e,complete_count] at t

end CubicPermutationMajorant

namespace CubicArchArgumentBridge

open Lean.Grind Std CubicCanonicalArchCapacity CubicExponentialCentering CubicPermutationWindow
  CubicFiniteMagnitude CubicMagnitudeLimit CubicPermutationMajorant CubicDeterminantLimit
open CubicActualMajorant (argNorm)
local instance cubicBoundNatCast33 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast34 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
theorem tau_as_integer {K L : Nat} (hL : 0< L) (i : Fin (K*L)) (two : (2:F)≠ 0) :
    tau hL i=((CubicCapacity.cent L (rowPhase i):Int):F)*(2:F)⁻¹ := by
  have z := Lean.Grind.Ring.intCast_add (α:=F) 1 1
  change ((2:Int):F)=((1:Int):F)+((1:Int):F) at z
  rw [Lean.Grind.Ring.intCast_one] at z
  have iTwo : ((2:Int):F)=(2:F) := by grind only
  simp only [tau,phaseAvg,CubicCapacity.cent,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_natCast,Lean.Grind.Ring.intCast_one,iTwo]
  change (rowPhase i:F)-((L:F)-1)*(2:F)⁻¹ =
    ((2:F)*(rowPhase i:F)-(L:F)+1)*(2:F)⁻¹
  have g := Lean.Grind.Field.mul_inv_cancel two
  grind only

set_option maxHeartbeats 1500000 in
def phaseDot {K L : Nat} (hL : 0< L) (v : Fin (K*L)→ Nat) (p : SignedPermutation (K*L)) : F :=
  ((List.finRange (K*L)).map (fun i=>tau hL i*(v (p.fn i):F))).sum

set_option maxHeartbeats 1500000 in
theorem phase_dot_as_integer {K L : Nat} (hL : 0< L) (v : Fin (K*L)→ Nat)
    (p : SignedPermutation (K*L)) (two : (2:F)≠ 0) :
    (phaseDot hL v p:F)=((doubledCenter L rowPhase v p:Int):F)*(2:F)⁻¹ := by
  unfold phaseDot doubledCenter
  rw [scalar_int_sum,←CubicDeterminantListLaws.sum_map_mul_right]
  apply congrArg (fun l : List F=>l.sum)
  apply List.map_congr_left
  intro i hi
  rw [tau_as_integer hL i two,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_natCast]
  change (((CubicCapacity.cent L (rowPhase i):Int):F)*(2:F)⁻¹)*(v (p.fn i):F)=
    (((CubicCapacity.cent L (rowPhase i):Int):F)*(v (p.fn i):F))*(2:F)⁻¹
  grind only

set_option maxHeartbeats 1500000 in
def columnZ {K L : Nat} (r w : Fin (K*L)→ Nat) (m : Nat) (C : F) (j : Fin (K*L)) : F :=
  ((r j*m+w j:Nat):F)-C

set_option maxHeartbeats 1500000 in
theorem main_arg_center {K L : Nat} (hL : 0< L) (r w : Fin (K*L)→ Nat) (m : Nat) (C ell : F)
    (p : SignedPermutation (K*L)) (two : (2:F)≠ 0) :
    argValue (fun i=>tau hL i*ell) (columnZ r w m C) p =
      ((m:F)*phaseDot hL r p+phaseDot hL w p)*ell := by
  have eq : (fun i=>tau hL i*ell*columnZ r w m C (p.fn i)) =
      fun i=>((m:F)*(tau hL i*(r (p.fn i):F))+tau hL i*(w (p.fn i):F)+(-C)*tau hL i)*ell := by
    funext i
    simp only [columnZ,Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_mul]
    grind only
  unfold argValue phaseDot
  rw [eq]
  simp only [CubicDeterminantListLaws.sum_map_mul_right,CubicDeterminantListLaws.sum_map_add,
    CubicDeterminantListLaws.sum_map_mul_left,tau_total_zero hL two,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.add_zero]

set_option maxHeartbeats 1500000 in
theorem error_arg_center {K L : Nat} (hL : 0< L) (r : Fin (K*L)→ Nat) (lam : F)
    (p : SignedPermutation (K*L)) :
    argValue (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p = phaseDot hL r p*(-lam) := by
  have eq : (fun i=> -(tau hL i*lam)*(r (p.fn i):F))=
      fun i=>(tau hL i*(r (p.fn i):F))*(-lam) := by funext i; grind only
  unfold argValue phaseDot
  rw [eq,CubicDeterminantListLaws.sum_map_mul_right]

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
theorem cast_nat_strict {a b : Nat} (h : a< b) : (a:E)< (b:E) := by
  have e : (a+1)+(b-(a+1))=b := Nat.add_sub_of_le h
  have t := congrArg (fun j : Nat=>(j:E)) e
  simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] at t
  have u := Lean.Grind.OrderedRing.natCast_nonneg (R:=E) (a:=b-(a+1))
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  grind only

set_option maxHeartbeats 1500000 in
def geometricG (a b K L T : Nat) : E :=
  ((a:E)*(b:E)⁻¹)*((K*L:Nat):E)*(L:E)*(T:E)*(2:E)⁻¹

omit [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem mag_two (mag : F→ E) (hm : Magnitude mag) : mag (2:F)=(2:E) := by
  have h := hm.naturals (1+1)
  simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] at h
  have f : (2:F)=1+1 := by grind only
  have e : (2:E)=1+1 := by grind only
  rw [f,e]
  exact h

set_option maxHeartbeats 1500000 in
theorem mag_phase_dot_bound {K L : Nat} (mag : F→ E) (hm : Magnitude mag)
    (hL : 0< L) (v : Fin (K*L)→ Nat) (p : SignedPermutation (K*L)) (two : (2:F)≠ 0)
    (a b T : Nat) (hb : 0< b)
    (hCap : b*(doubledCenter L rowPhase v p).natAbs< a*(K*L)*L*T) :
    mag (phaseDot hL v p) < geometricG a b K L T := by
  rw [phase_dot_as_integer hL v p two,hm.multiply,magnitude_int_cast mag hm,hm.inverse,mag_two mag hm]
  unfold geometricG
  have bpos : (0:E)< (b:E) := by
    have h : ((0:Nat):E)< (b:E) := cast_nat_strict hb
    rwa [Lean.Grind.Semiring.natCast_zero] at h
  have invB := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt bpos)
  have h0 : 0< (2:E) := by have h := Lean.Grind.OrderedRing.zero_lt_one (R:=E); grind only
  have calcB : (b:E)*(((a:E)*(b:E)⁻¹)*((K*L:Nat):E)*(L:E)*(T:E))=
      (a:E)*((K*L:Nat):E)*(L:E)*(T:E) := by grind only
  have hs : (b:E)*((doubledCenter L rowPhase v p).natAbs:E)<
      (a:E)*((K*L:Nat):E)*(L:E)*(T:E) := by
    have h : ((b*(doubledCenter L rowPhase v p).natAbs:Nat):E)< ((a*(K*L)*L*T:Nat):E) :=
      cast_nat_strict hCap
    simp only [Lean.Grind.Semiring.natCast_mul] at h ⊢
    exact h
  rw [←calcB] at hs
  exact Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right
    ((Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_left bpos).mp hs)
    (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr h0)

set_option maxHeartbeats 1500000 in
theorem actual_argument_capacity {K L R S : Nat} (mag : F→ E) (hm : Magnitude mag)
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*L)→ Fin R×Fin S) (hc : Function.Injective cols) (p : SignedPermutation (K*L))
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (m : Nat) (C ell lam : F) (two : (2:F)≠ 0) :
    let r := fun j : Fin (K*L)=>(cols j).1.val
    let w := fun j : Fin (K*L)=>(cols j).2.val
    argNorm mag (fun i=>tau hL i*ell) (columnZ r w m C) p≤
      mag ell*((m:E)*geometricG a b K L R+geometricG a b K L S) ∧
    argNorm mag (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p≤ mag lam*geometricG a b K L R := by
  dsimp
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  have caps := column_capacity_coordinate cols hc p a b ha hb hK hL hR hS shape
  have Rcap := mag_phase_dot_bound mag hm hL r p two a b R hb caps.1
  have Scap := mag_phase_dot_bound mag hm hL w p two a b S hb caps.2
  change mag (argValue (fun i=>tau hL i*ell) (columnZ r w m C) p)≤ _ ∧
    mag (argValue (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p)≤ _
  rw [main_arg_center hL r w m C ell p two,error_arg_center hL r lam p,
    hm.multiply,hm.multiply,mag_neg mag hm]
  constructor
  · have h := hm.sum_le ((m:F)*phaseDot hL r p) (phaseDot hL w p)
    rw [hm.multiply,hm.naturals] at h
    have u := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt Rcap)
      (Lean.Grind.OrderedRing.natCast_nonneg (R:=E) (a:=m))
    have v := IsPreorder.le_trans _ _ _ h (OrderedAdd.add_le_add u (Preorder.le_of_lt Scap))
    rw [Lean.Grind.CommSemiring.mul_comm (mag ell)]
    exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right v (hm.nonnegative ell)
  · rw [Lean.Grind.CommSemiring.mul_comm (mag lam)]
    exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt Rcap) (hm.nonnegative lam)

end CubicArchArgumentBridge

namespace CubicCanonicalArchMajorant

open Lean.Grind Std CubicCanonicalArchCapacity CubicArchArgumentBridge CubicFiniteMagnitude
  CubicExponentialCentering CubicActualCauchyCoefficient CubicDeterminantLimit
  CubicActualMajorant CubicPermutationMajorant
open CubicDeterminantConstants (fac)
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)

local instance cubicBoundNatCast35 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
structure ScalarMajorant (realExpo : E→ E) : Prop where
  nonnegative : ∀ x,0≤ realExpo x
  monotone : ∀ x y,x≤ y→ realExpo x≤ realExpo y
  taylor_upper : ∀ x,0≤ x→∀ n,partialExp x n≤ realExpo x

set_option maxHeartbeats 1500000 in
def centerW {K L R S : Nat} (m : Nat) (C : F) (cols : Fin (K*L)→ Fin R×Fin S)
    (j : Fin (K*L)) : F :=
  columnZ (fun j=>(cols j).1.val) (fun j=>(cols j).2.val) m C j

set_option maxHeartbeats 1500000 in
theorem canonical_centered_arch_bound {K L R S : Nat} (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*L)→ Fin R×Fin S) (hc : Function.Injective cols)
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (mag : F→ E) (hm : Magnitude mag) (exp : F→ F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp) (realExp : E→ E) (hr : ScalarMajorant realExp)
    (m : Nat) (ell lam C : F) (two : (2:F)≠ 0)
    (hnat : Function.Injective fun v : Nat=>(v:F))
    (q V : E) (hq : 1< q) (V0 : 0≤ V)
    (poly : ∀ p∈ completePerms (K*L),
      ((List.finRange (K*L)).map (fun i=>
        (mag (centerW m C cols (p.fn i)))^(rowDegree i)*(fac (rowDegree i):E)⁻¹)).prod≤ V) :
    q^(gapThreshold (K*L))*mag (numericDet (centeredExpArray hL exp ell lam C 1 1 m cols)
        (completeChoices F (K*L))) ≤
      (fac (K*L):E)*(V*(q^160000)^((List.finRange (K*L)).map rowDegree).sum*
        realExp (q^160000*(mag ell*((m:E)*geometricG a b K L R+geometricG a b K L S)))*
        realExp (q^(82400*(K*L))*(mag lam*geometricG a b K L R))) := by
  let rho := q^160000
  let y0 := q^(82400*(K*L))
  let P := ((List.finRange (K*L)).map rowDegree).sum
  let A := fun i : Fin (K*L)=>tau hL i*ell
  let B := fun i : Fin (K*L)=> -(tau hL i*lam)
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let zr := centerW m C cols
  let G1 : E := geometricG a b K L R
  let G2 : E := geometricG a b K L S
  let pm := mag ell*((m:E)*G1+G2)
  let qm := mag lam*G1
  let M1 := fun p=>realExp (rho*argNorm mag A zr p)
  let M2 := fun p=>realExp (y0*argNorm mag B (fun j=>(r j:F)) p)
  have q0 : 0≤ q := Preorder.le_of_lt (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq)
  have rho0 : 0≤ rho := power_nonnegative _ q0 _
  have y00 : 0≤ y0 := power_nonnegative _ q0 _
  have hM1 : ∀ p,0≤ M1 p := fun p=>hr.nonnegative _
  have hM2 : ∀ p,0≤ M2 p := fun p=>hr.nonnegative _
  have h1 (p) (t : Nat) :
      partialExp (rho*argNorm mag A zr p) t≤ M1 p :=
    hr.taylor_upper _ (Lean.Grind.OrderedRing.mul_nonneg rho0 (hm.nonnegative _)) t
  have h2 (p) (t : Nat) :
      partialExp (y0*argNorm mag B (fun j=>(r j:F)) p) t≤ M2 p :=
    hr.taylor_upper _ (Lean.Grind.OrderedRing.mul_nonneg y00 (hm.nonnegative _)) t
  rw [actual_exponential_matrix hL exp]
  have h := actual_determinant_weighted_majorant mag hm exp he hTaylor
    1 A B rowDegree zr (fun j=>(r j:F)) q hq two hnat M1 M2 hM1 h1 h2
  refine IsPreorder.le_trans _ _ _ h ?_
  change ((completePerms (K*L)).map (fun p=>prefNorm mag 1 rowDegree zr p*rho^P*M1 p*M2 p)).sum≤
    (fac (K*L):E)*(V*rho^P*realExp (rho*pm)*realExp (y0*qm))
  apply perm_sum_uniform
  intro p hp
  have cap := actual_argument_capacity mag hm hK hL hR hS cols hc p a b ha hb shape m C ell lam two
  have mp : M1 p≤ realExp (rho*pm) :=
    hr.monotone _ _ (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left cap.1 rho0)
  have mq : M2 p≤ realExp (y0*qm) :=
    hr.monotone _ _ (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left cap.2 y00)
  have pv : prefNorm mag 1 rowDegree zr p≤ V := by
    rw [pref_norm_product mag hm 1 rowDegree zr p hp]
    simpa only [Lean.Grind.Semiring.one_mul,zr] using poly p hp
  have P0 := power_nonnegative rho rho0 P
  have U0 := Lean.Grind.OrderedRing.mul_nonneg V0 P0
  calc
    _ ≤ V*rho^P*M1 p*M2 p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right pv P0) (hM1 p))
      (hM2 p)
    _ ≤ V*rho^P*realExp (rho*pm)*M2 p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left mp U0) (hM2 p)
    _ ≤ _ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left mq (Lean.Grind.OrderedRing.mul_nonneg U0 (hr.nonnegative _))

end CubicCanonicalArchMajorant

namespace CubicBivariate750ExactLean

open CubicDeterminantConstants (expLo expHi)

set_option maxHeartbeats 1500000 in
def t0 : Rat := 750
set_option maxHeartbeats 1500000 in
def x0 : Rat := 331/50
set_option maxHeartbeats 1500000 in
def m0 : Rat := 13300
set_option maxHeartbeats 1500000 in
def K0 : Rat := 11100
set_option maxHeartbeats 1500000 in
def L : Rat := 6
set_option maxHeartbeats 1500000 in
def delta : Rat := 601/200
set_option maxHeartbeats 1500000 in
def rho : Rat := 129/10
set_option maxHeartbeats 1500000 in
def mu : Rat := 103/200
set_option maxHeartbeats 1500000 in
def c0 : Rat := 3953/500
set_option maxHeartbeats 1500000 in
def r0 : Rat := 53/8
set_option maxHeartbeats 1500000 in
def s0 : Rat := 22911/200000
set_option maxHeartbeats 1500000 in
def g : Rat := 1689/10000
set_option maxHeartbeats 1500000 in
def rPlus : Rat := r0+1/x0
set_option maxHeartbeats 1500000 in
def sPlus : Rat := s0+L/m0
set_option maxHeartbeats 1500000 in
def Q0 : Rat := rPlus*sPlus*c0/L
set_option maxHeartbeats 1500000 in
def logGamma0 : Rat := 889/50
set_option maxHeartbeats 1500000 in
def logRho0 : Rat := 2557/1000
set_option maxHeartbeats 1500000 in
def scaleSlack : Rat := 3951/500
set_option maxHeartbeats 1500000 in
def sigma : Rat := 1-(1-mu)^2/2
set_option maxHeartbeats 1500000 in
def expCost : Rat := g*L*c0*(rPlus*rho*delta/t0+sPlus*(4+rho*delta/t0/x0))

set_option maxHeartbeats 1500000 in
theorem root_and_first_log_endpoints :
    expHi 331 50< t0 ∧
    1< (1000002:Rat)/1000000*(1-1/t0^2) ∧
    1+1/(3*t0^2)< (1000001:Rat)/1000000 ∧
    ((1000002:Rat)/1000000)/t0< 1/749 ∧
    3*((1000002:Rat)/1000000)/(1-1/749)< delta := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem lambda_and_gamma_endpoints :
    3*((1000001:Rat)/1000000)/(1-((1000001:Rat)/1000000)/t0^13)< 4 ∧
    2< t0^15 ∧
    5/t0^13< 1/1000 ∧
    expHi 889 50< t0^3/8 ∧
    m0< (3*logGamma0-1/1000)*t0/delta := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem actual_rank_and_ceiling_endpoints :
    L/c0< r0*s0 ∧ 1< Q0 ∧ Q0< (6*g)^2 ∧ rPlus< 7 ∧ sPlus< 1 ∧
    K0< m0*x0/c0 ∧ L/c0+L/(m0*x0)< 1 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem band_and_mu_endpoints :
    Q0-1+2*sPlus*c0/(L*x0)< 8/100 ∧
    1/(4*(K0-1))< 3/100000 ∧
    315/1000< CubicBivariateTaylor.twentyBandGain ∧
    1/3< mu ∧ mu< 1 ∧ sigma=70591/80000 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem two_log_radius_endpoints :
    scaleSlack/(mu*L)=1317/515 ∧
    rho< expLo 1317 515 ∧ expHi 2557 1000< rho ∧
    ((67:Rat)/10)/m0 < 1-scaleSlack/c0 ∧ 5*g*L*7/2< 20 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem unbounded_error_endpoints :
    20< expLo 3 1 ∧ m0< expLo 10 1 ∧ 10< (38/25)*x0 ∧ x0< expLo 2 1 ∧ 4< x0 ∧
    scaleSlack+3+(2-(67/10)+(38/25))*x0< 0 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem determinant_growth_endpoints :
    K0< expLo 47 5 ∧ (47/5)+(1/2)< (1/1000)*K0 ∧
    c0/2*(r0+sPlus/x0)< expLo 3269 1000 ∧ L*K0< expLo 56 5 ∧
    2*(56/5)/K0+2/(L*K0^2)< 21/10000 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem final_normalized_constants :
    expCost< 13/2 ∧
    (21/10000)+(477/100)-(315/1000)+(13/2)< (sigma*L-1)*logRho0 ∧
    (sigma*L-1)*logRho0=(439223561:Rat)/40000000 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem exact_cube_cutoff : 750^3=421875000 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem exact_six_phase_exponent_gap (K : Nat) (hK : 0< K) :
    160000*((List.finRange (K*6)).map CubicCanonicalArchCapacity.rowDegree).sum+
      2061276*K^2=CubicActualMajorant.gapThreshold (K*6) := by
  let P := ((List.finRange (K*6)).map CubicCanonicalArchCapacity.rowDegree).sum
  have hp : 2*P=(K-1)*(K*6) :=
    CubicCanonicalArchCapacity.canonical_total_degree hK (by decide : 0< 6)
  have ep : 160000*P=80000*((K-1)*(K*6)) := by omega
  have hsub : (K-1).succ=K := by omega
  have sum : (K-1)*(K*6)+(K*6)=K*(K*6) := by rw [←Nat.succ_mul,hsub]
  have t : 160000*P+2061276*K^2+80000*(K*6)=70591*(K*6)^2 := by
    rw [ep]
    calc
      _ = 80000*((K-1)*(K*6)+(K*6))+2061276*K^2 := by grind only
      _ = _ := by rw [sum]; grind only
  change 160000*P+2061276*K^2=70591*(K*6)^2-80000*(K*6)
  rw [←t,Nat.add_sub_cancel]

end CubicBivariate750ExactLean

namespace CubicOrderCore

set_option maxHeartbeats 1500000 in
structure C where
  a : Int
  b : Int
  c : Int

set_option maxHeartbeats 1500000 in
def scalar (n : Int) : C := ⟨n, 0, 0⟩

set_option maxHeartbeats 1500000 in
def add (z w : C) : C := ⟨z.a + w.a, z.b + w.b, z.c + w.c⟩

set_option maxHeartbeats 1500000 in
def sub (z w : C) : C := ⟨z.a - w.a, z.b - w.b, z.c - w.c⟩

set_option maxHeartbeats 1500000 in
def mul (q : Int) (z w : C) : C :=
  ⟨z.a*w.a - q*(z.b*w.c + z.c*w.b),
   z.a*w.b + z.b*w.a + z.b*w.c + z.c*w.b - q*z.c*w.c,
   z.a*w.c + z.b*w.b + z.c*w.a + z.c*w.c⟩

set_option maxHeartbeats 1500000 in
inductive I where | i0 | i1 | i2

set_option maxHeartbeats 1500000 in
def matrix (q : Int) (z : C) : I → I → Int
  | .i0, .i0 => z.a
  | .i0, .i1 => -q*z.c
  | .i0, .i2 => -q*z.b
  | .i1, .i0 => z.b
  | .i1, .i1 => z.a + z.c
  | .i1, .i2 => z.b - q*z.c
  | .i2, .i0 => z.c
  | .i2, .i1 => z.b
  | .i2, .i2 => z.a + z.c

set_option maxHeartbeats 1500000 in
def matrixMul (A B : I → I → Int) (i j : I) : Int :=
  A i .i0 * B .i0 j + A i .i1 * B .i1 j + A i .i2 * B .i2 j

set_option maxHeartbeats 1500000 in
def norm (q : Int) (z : C) : Int :=
  z.a * ((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
  + q*z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
  - q*z.b*(z.b*z.b - (z.a+z.c)*z.c)

set_option maxHeartbeats 1500000 in
def adjFirst (q : Int) (z : C) : C :=
  ⟨(z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b,
   (z.b-q*z.c)*z.c - z.b*(z.a+z.c),
   z.b*z.b - (z.a+z.c)*z.c⟩

set_option maxHeartbeats 1500000 in
theorem eq_fields {x y : C} (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) :
    x=y := by
  cases x
  cases y
  congr <;> assumption

set_option maxHeartbeats 1500000 in
theorem mul_assoc (q : Int) (x y z : C) :
    mul q (mul q x y) z = mul q x (mul q y z) := by
  apply eq_fields <;> simp only [mul] <;> grind

set_option maxHeartbeats 1500000 in
theorem mul_comm (q : Int) (x y : C) : mul q x y=mul q y x := by
  apply eq_fields <;> simp only [mul] <;> grind

set_option maxHeartbeats 1500000 in
theorem matrix_mul (q : Int) (x y : C) (i j : I) :
    matrix q (mul q x y) i j = matrixMul (matrix q x) (matrix q y) i j := by
  cases i <;> cases j <;> simp only [matrix,matrixMul,mul] <;> grind

set_option maxHeartbeats 1500000 in
theorem norm_mul (q : Int) (x y : C) :
    norm q (mul q x y) = norm q x * norm q y := by
  simp only [norm,mul]
  grind

set_option maxHeartbeats 1500000 in
theorem adjugate_check (q : Int) (z : C) :
    mul q z (adjFirst q z) = scalar (norm q z) := by
  apply eq_fields <;> simp only [adjFirst,norm,mul,scalar] <;> grind

set_option maxHeartbeats 1500000 in
theorem norm_dvd_of_const_dvd (q : Int) (z : C) (h : q ∣ z.a) : q ∣ norm q z := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d*((z.a+z.c)*(z.a+z.c) - (z.b-q*z.c)*z.b)
   + z.c*(z.b*(z.a+z.c) - (z.b-q*z.c)*z.c)
   - z.b*(z.b*z.b - (z.a+z.c)*z.c), ?_⟩
  simp only [norm]
  grind

set_option maxHeartbeats 1500000 in
theorem residue_mul (q : Int) (x y : C) :
    q ∣ (mul q x y).a-x.a*y.a := by
  refine ⟨-(x.b*y.c+x.c*y.b), ?_⟩
  simp only [mul]
  grind

set_option maxHeartbeats 1500000 in
theorem cubic_factor (p q : Int) :
    mul q ⟨p,-1,0⟩ ⟨p*p-1,p,1⟩ = scalar (p*p*p-p+q) := by
  apply eq_fields <;> simp only [mul,scalar] <;> grind

set_option maxHeartbeats 1500000 in
theorem norm_beta_sign (q s : Int) (h : s=1 ∨ s = -1) :
    norm q ⟨s,1,0⟩ = -q := by
  rcases h with h|h <;> rw [h] <;> simp only [norm] <;> grind

set_option maxHeartbeats 1500000 in
theorem norm_common_denominator (q s : Int) (hs : s=1 ∨ s = -1) :
    norm q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) = q*q := by
  rw [norm_mul, norm_beta_sign q s hs]
  simp only [norm]
  grind

set_option maxHeartbeats 1500000 in
def pow (q : Int) (z : C) : Nat → C
  | 0 => scalar 1
  | n+1 => mul q z (pow q z n)

set_option maxHeartbeats 1500000 in
theorem mul_add (q : Int) (x y z : C) :
    mul q x (add y z) = add (mul q x y) (mul q x z) := by
  apply eq_fields <;> simp only [mul,add] <;> grind

set_option maxHeartbeats 1500000 in
theorem mul_sub_left (q : Int) (x y z : C) :
    mul q (sub x y) z = sub (mul q x z) (mul q y z) := by
  apply eq_fields <;> simp only [mul,sub] <;> grind

set_option maxHeartbeats 1500000 in
theorem mul_sub_right (q : Int) (x y z : C) :
    mul q x (sub y z) = sub (mul q x y) (mul q x z) := by
  apply eq_fields <;> simp only [mul,sub] <;> grind

set_option maxHeartbeats 1500000 in
theorem mul_left_comm (q : Int) (x y z : C) :
    mul q x (mul q y z) = mul q y (mul q x z) := by
  rw [← mul_assoc, mul_comm q x y, mul_assoc]

set_option maxHeartbeats 1500000 in
theorem scalar_mul_scalar (q a b : Int) :
    mul q (scalar a) (scalar b) = scalar (a*b) := by
  apply eq_fields <;> simp [mul,scalar]

set_option maxHeartbeats 1500000 in
theorem mul_scalar_zero (q : Int) (x : C) :
    mul q x (scalar 0) = scalar 0 := by
  apply eq_fields <;> simp [mul,scalar]

set_option maxHeartbeats 1500000 in
theorem sub_self_zero (x : C) : sub x x = scalar 0 := by
  apply eq_fields <;> simp [sub,scalar]

set_option maxHeartbeats 1500000 in
theorem add_sub_telescope (x y z : C) :
    add (sub x y) (sub y z) = sub x z := by
  apply eq_fields <;> simp only [sub,add] <;> grind

set_option maxHeartbeats 1500000 in
theorem sub_sub_cancel (x y : C) : sub x (sub x y)=y := by
  apply eq_fields <;> simp only [sub] <;> grind

set_option maxHeartbeats 1500000 in
theorem pow_scalar (q a : Int) (n : Nat) :
    pow q (scalar a) n = scalar (a^n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [pow, ih, scalar_mul_scalar, Int.pow_succ]
    have e : a * a^n = a^n * a := Int.mul_comm _ _
    rw [e]

set_option maxHeartbeats 1500000 in
theorem norm_pow (q : Int) (x : C) (n : Nat) :
    norm q (pow q x n) = norm q x ^ n := by
  induction n with
  | zero => simp [pow,norm,scalar]
  | succ n ih =>
    rw [pow, norm_mul,ih,Int.pow_succ,Int.mul_comm]

set_option maxHeartbeats 1500000 in
theorem difference_of_powers (q : Int) (x y : C) (n : Nat) :
    ∃ w : C, mul q (sub x y) w = sub (pow q x n) (pow q y n) := by
  induction n with
  | zero =>
    refine ⟨scalar 0, ?_⟩
    rw [mul_scalar_zero]
    simp [pow,sub_self_zero]
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨add (pow q x n) (mul q y w), ?_⟩
    rw [mul_add, mul_sub_left, mul_left_comm q (sub x y) y w, hw, mul_sub_right]
    exact add_sub_telescope _ _ _

set_option maxHeartbeats 1500000 in
theorem int_mul_pow (a b : Int) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
    grind

set_option maxHeartbeats 1500000 in
theorem integral_unit_equation (p q s H : Int) (m : Nat)
    (he : p*p*p-p+q = q^m) (hs : p-s=q*H) :
    ∃ z : C, mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m := by
  obtain ⟨w, hw⟩ := difference_of_powers q (scalar (p-s)) ⟨-s,1,0⟩ m
  have d : sub (scalar (p-s)) ⟨-s,1,0⟩ = ⟨p,-1,0⟩ := by
    apply eq_fields <;> simp [sub,scalar]
  rw [d, pow_scalar] at hw
  refine ⟨sub (mul q (scalar (H^m)) ⟨p*p-1,p,1⟩) w, ?_⟩
  rw [mul_sub_right, mul_left_comm, cubic_factor, he, scalar_mul_scalar, hw]
  have hpow : H^m*q^m = (p-s)^m := by
    rw [hs, int_mul_pow, Int.mul_comm]
  rw [hpow, sub_sub_cancel]

set_option maxHeartbeats 1500000 in
theorem norm_p_minus_beta (p q : Int) :
    norm q ⟨p,-1,0⟩ = p*p*p-p+q := by
  simp only [norm]
  grind

set_option maxHeartbeats 1500000 in
theorem neg_pow_even (q : Int) (m : Nat) (hm : m%2=0) :
    (-q)^m = q^m := by
  let j := m/2
  have h : m=2*j := by unfold j; omega
  have h2 : (-q)^(2:Nat)=q^2 := by grind
  calc
    (-q)^m = (-q)^(2*j) := congrArg (fun n : Nat => (-q)^n) h
    _ = ((-q)^2)^j := Int.pow_mul
    _ = (q^2)^j := congrArg (fun y : Int => y^j) h2
    _ = q^(2*j) := Int.pow_mul.symm
    _ = q^m := congrArg (fun n : Nat => q^n) h.symm

set_option maxHeartbeats 1500000 in
theorem norm_integral_unit (p q s : Int) (m : Nat) (z : C)
    (hq : q≠ 0) (he : p*p*p-p+q = q^m) (hs : s=1 ∨ s = -1)
    (hm : m%2=0) (hz : mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m) :
    norm q z=1 := by
  have hs' : -s=1 ∨ -s = -1 := by rcases hs with h|h <;> omega
  have h := congrArg (norm q) hz
  rw [norm_mul,norm_p_minus_beta,he,norm_pow,norm_beta_sign q (-s) hs',neg_pow_even q m hm] at h
  have hn : q^m ≠ 0 := Int.pow_ne_zero hq
  apply Int.eq_of_mul_eq_mul_left hn
  simpa using h

set_option maxHeartbeats 1500000 in
theorem residue_pow (q : Int) (x : C) (m : Nat) :
    q ∣ (pow q x m).a - x.a^m := by
  induction m with
  | zero => simp [pow, scalar]
  | succ m ih =>
    rw [pow, Int.pow_succ]
    have s := residue_mul q x (pow q x m)
    have t := Int.dvd_mul_of_dvd_right (b := x.a) ih
    have e : (mul q x (pow q x m)).a-x.a^m*x.a =
        ((mul q x (pow q x m)).a-x.a*(pow q x m).a) +
        x.a*((pow q x m).a-x.a^m) := by grind
    rw [e]
    exact Int.dvd_add s t

set_option maxHeartbeats 1500000 in
theorem residue_cancel_sign (q s a z : Int) (hs : s=1 ∨ s = -1)
    (hsa : q ∣ a-s) (haz : q ∣ a*z-1) : q ∣ z-s := by
  have h1 := Int.dvd_mul_of_dvd_left (c := z) hsa
  have h2 := Int.dvd_sub haz h1
  have eq2 : (a*z-1)-(a-s)*z=s*z-1 := by grind
  rw [eq2] at h2
  have h3 := Int.dvd_mul_of_dvd_right (b := s) h2
  have eq3 : s*(s*z-1)=z-s := by rcases hs with h|h <;> rw [h] <;> grind
  exact eq3 ▸ h3

set_option maxHeartbeats 1500000 in
theorem residue_integral_unit (p q s : Int) (m : Nat) (z : C)
    (hs : s=1 ∨ s = -1) (hd : q ∣ p-s) (hm : m%2=0)
    (hz : mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m) : q ∣ z.a-s := by
  have h1 := residue_mul q ⟨p,-1,0⟩ z
  rw [hz] at h1
  change q ∣ (pow q ⟨-s,1,0⟩ m).a-p*z.a at h1
  have h2 := residue_pow q ⟨-s,1,0⟩ m
  change q ∣ (pow q ⟨-s,1,0⟩ m).a-(-s)^m at h2
  have signPow : (-s)^m=1 := by
    rw [neg_pow_even s m hm]
    rcases hs with h|h
    · rw [h]; exact Int.one_pow
    · rw [h,neg_pow_even 1 m hm]; exact Int.one_pow
  rw [signPow] at h2
  have h3 := Int.dvd_sub h2 h1
  have eq3 : ((pow q ⟨-s,1,0⟩ m).a-1) -
      ((pow q ⟨-s,1,0⟩ m).a-p*z.a) = p*z.a-1 := by grind
  rw [eq3] at h3
  exact residue_cancel_sign q s p z.a hs hd h3

set_option maxHeartbeats 1500000 in
theorem residue_of_inverse (q s : Int) (z w : C) (hs : s=1 ∨ s = -1)
    (hz : q ∣ z.a-s) (hzw : mul q z w = scalar 1) : q ∣ w.a-s := by
  have d := residue_mul q z w
  rw [hzw] at d
  change q ∣ 1-z.a*w.a at d
  have eq : 0-(1-z.a*w.a)=z.a*w.a-1 := by grind
  have d0 : q ∣ (0:Int) := Int.dvd_zero _
  have d1 := Int.dvd_sub d0 d
  rw [eq] at d1
  exact residue_cancel_sign q s z.a w.a hs hz d1

set_option maxHeartbeats 1500000 in
theorem norm_unit_shift_dvd (q s : Int) (z : C) (h : q ∣ z.a-s) :
    q ∣ norm q (sub z (scalar s)) := by
  exact norm_dvd_of_const_dvd q (sub z (scalar s)) h

set_option maxHeartbeats 1500000 in
theorem integral_unit_packet (p q s H : Int) (m : Nat)
    (hq : q≠ 0) (he : p*p*p-p+q = q^m) (hs : s=1 ∨ s= -1)
    (hd : p-s=q*H) (hm : m%2=0) :
    ∃ z w : C, mul q ⟨p,-1,0⟩ z = pow q ⟨-s,1,0⟩ m ∧
      mul q z w = scalar 1 ∧ norm q z=1 ∧
      q ∣ norm q (sub z (scalar s)) ∧ q ∣ norm q (sub w (scalar s)) := by
  obtain ⟨z,hz⟩ := integral_unit_equation p q s H m he hd
  have n := norm_integral_unit p q s m z hq he hs hm hz
  let w := adjFirst q z
  have zw : mul q z w = scalar 1 := by
    unfold w
    rw [adjugate_check,n]
  have zr := residue_integral_unit p q s m z hs ⟨H,hd⟩ hm hz
  have wr := residue_of_inverse q s z w hs zr zw
  exact ⟨z,w,hz,zw,n,norm_unit_shift_dvd q s z zr,norm_unit_shift_dvd q s w wr⟩

set_option maxHeartbeats 1500000 in
theorem norm_cleared_denominator (q s : Int) (z : C) (D : Nat)
    (hs : s=1 ∨ s= -1) :
    norm q (mul q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z)
      = q^(2*D) * norm q z := by
  rw [norm_mul,norm_pow,norm_common_denominator q s hs,Int.pow_mul]
  have h : q*q=q^2 := by grind
  rw [h]

end CubicOrderCore

namespace CubicOrderCore
section ConjugateBridge

variable {F : Type} [Lean.Grind.CommRing F]
local instance cubicBoundIntCast36 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
def evalAt (a b c x : F) : F := a+b*x+c*x*x

set_option maxHeartbeats 1500000 in
def symmNorm (a b c s1 s2 s3 : F) : F :=
  a*a*a
  +a*a*(b*s1+c*(s1*s1-2*s2))
  +a*(b*b*s2+b*c*(s1*s2-3*s3)+c*c*(s2*s2-2*s1*s3))
  +s3*(b*b*b+b*b*c*s1+b*c*c*s2+c*c*c*s3)

set_option maxHeartbeats 1500000 in
theorem product_eval_symmetric (a b c x y z : F) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z =
      symmNorm a b c (x+y+z) (x*y+x*z+y*z) (x*y*z) := by
  unfold evalAt symmNorm
  grind only

set_option maxHeartbeats 1500000 in
def normFormula (q a b c : F) : F :=
  a*((a+c)*(a+c)-(b-q*c)*b)
  +q*c*(b*(a+c)-(b-q*c)*c)
  -q*b*(b*b-(a+c)*c)

set_option maxHeartbeats 1500000 in
theorem product_eval_cubic (q a b c x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    evalAt a b c x * evalAt a b c y * evalAt a b c z = normFormula q a b c := by
  rw [product_eval_symmetric,h1,h2,h3]
  unfold symmNorm normFormula
  grind only

set_option maxHeartbeats 1500000 in
theorem eval_mul_generic (q a b c d e f x : F) (h : x*x*x-x+q=0) :
    evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
      (a*f+b*e+c*d+c*f) x = evalAt a b c x * evalAt d e f x := by
  have G :
      evalAt (a*d-q*(b*f+c*e)) (a*e+b*d+b*f+c*e-q*c*f)
        (a*f+b*e+c*d+c*f) x - evalAt a b c x * evalAt d e f x
        = -(b*f+c*e+c*f*x)*(x*x*x-x+q) := by unfold evalAt; grind only
  rw [h,Lean.Grind.Semiring.mul_zero] at G
  grind only

set_option maxHeartbeats 1500000 in
def evalInt (z : C) (x : F) : F :=
  evalAt (z.a:F) (z.b:F) (z.c:F) x

set_option maxHeartbeats 1500000 in
theorem evalInt_mul (q : Int) (z w : C) (x : F) (h : x*x*x-x+(q:F)=0) :
    evalInt (mul q z w) x=evalInt z x * evalInt w x := by
  simp only [evalInt,mul,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact eval_mul_generic _ _ _ _ _ _ _ _ h

set_option maxHeartbeats 1500000 in
theorem evalInt_norm (q : Int) (a : C) (x y z : F)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F)) :
    evalInt a x * evalInt a y * evalInt a z = (norm q a : F) := by
  simp only [evalInt,norm,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_add]
  exact product_eval_cubic _ _ _ _ _ _ _ h1 h2 h3

set_option maxHeartbeats 1500000 in
theorem explicit_cubic_symmetric (q u v w : F)
    (hc : u*u*u-u=q) (hs : v+w=u) (hp : v*w=u*u-1) :
    (-u)+v+w=0 ∧ (-u)*v+(-u)*w+v*w= -1 ∧ (-u)*v*w= -q := by
  grind only

set_option maxHeartbeats 1500000 in
theorem cleared_minor_norm_product (q s : Int) (D : Nat) (a : C) (x y z d1 d2 d3 : F)
    (hs : s=1 ∨ s= -1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hx : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) x*d1=evalInt a x)
    (hy : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) y*d2=evalInt a y)
    (hz : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z*d3=evalInt a z) :
    ((q ^ (2*D) : Int):F)*(d1*d2*d3)=(norm q a:F) := by
  let den := pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D
  have dn : norm q den=q^(2*D) := by
    change norm q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D)=q^(2*D)
    rw [norm_pow,norm_common_denominator q s hs,Int.pow_mul]
    have sq : q*q=q^2 := by grind only
    rw [sq]
  have Hden := evalInt_norm q den x y z h1 h2 h3
  rw [dn] at Hden
  rw [←Hden,←evalInt_norm q a x y z h1 h2 h3,←hx,←hy,←hz]
  change _ = evalInt den x*d1*(evalInt den y*d2)*(evalInt den z*d3)
  grind only

end ConjugateBridge

section FieldBridge

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundIntCast37 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem quadratic_three_roots_zero (a b c x y z : F)
    (hxy : x≠ y) (hxz : x≠ z) (hyz : y≠ z)
    (hx : evalAt a b c x=0) (hy : evalAt a b c y=0) (hz : evalAt a b c z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  unfold evalAt at hx hy hz
  have p1 : (x-y)*(b+c*(x+y))=0 := by grind only
  have p2 : (x-z)*(b+c*(x+z))=0 := by grind only
  have e1 : b+c*(x+y)=0 := by
    rcases Lean.Grind.Field.of_mul_eq_zero p1 with h|h
    · exact False.elim (hxy (by grind only))
    · exact h
  have e2 : b+c*(x+z)=0 := by
    rcases Lean.Grind.Field.of_mul_eq_zero p2 with h|h
    · exact False.elim (hxz (by grind only))
    · exact h
  have p3 : c*(y-z)=0 := by grind only
  rcases Lean.Grind.Field.of_mul_eq_zero p3 with h|h
  · grind only
  · exact False.elim (hyz (by grind only))

set_option maxHeartbeats 1500000 in
theorem norm_num_nonzero_natAbs (q : Int) (a : C) (t v : F)
    (hf : t*v=(norm q a:F)) (ht : t≠ 0) (hv : v≠ 0) :
    1≤ (norm q a).natAbs := by
  apply Nat.succ_le_of_lt
  apply Int.natAbs_pos.mpr
  intro h
  rw [h,Lean.Grind.Ring.intCast_zero] at hf
  exact (Lean.Grind.Field.of_mul_eq_zero hf).elim ht hv

end FieldBridge

set_option maxHeartbeats 1500000 in
theorem odd_cubic_ratio_forces_even (q a b : Int) (hq : q%2=1)
    (h : a*a*a-a*(b*b)=q*(b*b*b)) : a%2=0 ∧ b%2=0 := by
  have p := congrArg (fun z : Int => z%2) h
  have ac : (a*a*a)%2=(((a%2)*(a%2))%2)*(a%2)%2 := by
    rw [Int.mul_emod (a*a) a,Int.mul_emod a a]
  have bc : (b*b*b)%2=(((b%2)*(b%2))%2)*(b%2)%2 := by
    rw [Int.mul_emod (b*b) b,Int.mul_emod b b]
  change (a*a*a-a*(b*b))%2=(q*(b*b*b))%2 at p
  rw [Int.sub_emod,ac,Int.mul_emod a (b*b),Int.mul_emod b b,Int.mul_emod q (b*b*b),bc,hq] at p
  have ar : a%2=0 ∨ a%2=1 := by omega
  have br : b%2=0 ∨ b%2=1 := by omega
  rcases ar with ea|ea <;> rcases br with eb|eb <;> simp [ea,eb] at p ⊢

set_option maxHeartbeats 1500000 in
theorem no_odd_cubic_rational_ratio (q a b : Int) (hq : q%2=1) (hb : b≠ 0) :
    a*a*a-a*(b*b)≠ q*(b*b*b) := by
  have aux (n : Nat) : ∀ a b : Int, 0< b.natAbs → b.natAbs=n →
        a*a*a-a*(b*b)=q*(b*b*b) → False := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b bp hn eq
      obtain ⟨ea,eb⟩ := odd_cubic_ratio_forces_even q a b hq eq
      let A := a/2
      let B := b/2
      have hA : 2*A=a := by dsimp [A]; omega
      have hB : 2*B=b := by dsimp [B]; omega
      have hn' : 2*B.natAbs=n := by
        rw [←hn,←hB,Int.natAbs_mul]
        rfl
      have ep := eq
      rw [←hA,←hB] at ep
      have eq' : A*A*A-A*(B*B)=q*(B*B*B) := by grind only
      exact ih B.natAbs (by omega) A B (by omega) rfl eq'
  intro eq
  exact aux b.natAbs a b (Int.natAbs_pos.mpr hb) rfl eq

section RootEvalInjective

variable {F : Type} [Lean.Grind.CommRing F]
local instance cubicBoundIntCast38 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem no_int_linear_relation_at_odd_cubic_root (q a b : Int) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hb : b≠ 0) (hx : x*x*x-x+(q:F)=0) :
    (a:F)+(b:F)*x≠ 0 := by
  intro hl
  have eq : (a:F)*(a:F)*(a:F)-(a:F)*((b:F)*(b:F)) =
      (q:F)*((b:F)*(b:F)*(b:F)) := by
    have hh : ((b:F)*x)*((b:F)*x)*((b:F)*x) -
        ((b:F)*x)*((b:F)*(b:F))+(q:F)*((b:F)*(b:F)*(b:F))=0 := by
      grind only
    have hr : (b:F)*x= -(a:F) := by grind only
    rw [hr] at hh
    grind only
  apply no_odd_cubic_rational_ratio q a b hq hb
  apply hci
  simpa only [Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul] using eq

set_option maxHeartbeats 1500000 in
theorem evalInt_zero_at_odd_cubic_root (q : Int) (z : C) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hx : x*x*x-x+(q:F)=0)
    (he : evalInt z x=0) : z=scalar 0 := by
  by_cases hc : z.c=0
  · have hl : (z.a:F)+(z.b:F)*x=0 := by
      simpa only [evalInt,evalAt,hc,Lean.Grind.Ring.intCast_zero,
        Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero] using he
    by_cases hb : z.b=0
    · have ha : z.a=0 := hci (by
        simpa only [hb,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul,
          Lean.Grind.Semiring.add_zero] using hl)
      exact eq_fields ha hb hc
    · exact False.elim (no_int_linear_relation_at_odd_cubic_root q z.a z.b x hci hq hb hx hl)
  · let L := z.b*z.b-z.a*z.c-z.c*z.c
    let M := z.a*z.b+z.c*z.c*q
    have hf : (M:F)+(L:F)*x=0 := by
      have hid : (z.c:F)*(z.c:F)*(x*x*x-x+(q:F))-
          ((z.c:F)*x-(z.b:F))*evalInt z x=(M:F)+(L:F)*x := by
        simp only [M,L,evalInt,evalAt,Lean.Grind.Ring.intCast_add,
          Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul]
        grind only
      rw [hx,he] at hid
      grind only
    by_cases hL : L=0
    · have hM : M=0 := hci (by
        simpa only [hL,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul,
          Lean.Grind.Semiring.add_zero] using hf)
      have sat : z.b*z.b*z.b-z.b*(z.c*z.c)=(-q)*(z.c*z.c*z.c) := by
        have e : z.b*L+z.c*M =
            z.b*z.b*z.b-z.b*(z.c*z.c)+q*(z.c*z.c*z.c) := by
          simp only [L,M]
          grind only
        rw [hL,hM] at e
        grind only
      exact False.elim (no_odd_cubic_rational_ratio (-q) z.b z.c (by simpa using hq) hc sat)
    · exact False.elim (no_int_linear_relation_at_odd_cubic_root q M L x hci hq hL hx hf)

set_option maxHeartbeats 1500000 in
theorem evalInt_odd_cubic_injective (q : Int) (x : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hx : x*x*x-x+(q:F)=0) :
    Function.Injective (fun z : C => evalInt z x) := by
  intro a b h
  change evalInt a x=evalInt b x at h
  have e : evalInt (sub a b) x=0 := by
    have s : evalInt (sub a b) x=evalInt a x-evalInt b x := by
      simp only [evalInt,evalAt,sub,Lean.Grind.Ring.intCast_sub]
      grind only
    rw [s,h]
    grind only
  have a0 := evalInt_zero_at_odd_cubic_root q (sub a b) x hci hq hx e
  apply eq_fields
  · have w := congrArg C.a a0
    change a.a-b.a=0 at w
    omega
  · have w := congrArg C.b a0
    change a.b-b.b=0 at w
    omega
  · have w := congrArg C.c a0
    change a.c-b.c=0 at w
    omega

end RootEvalInjective

section SameClearedMinor

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundIntCast39 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem evalInt_scalar_zero (x : F) : evalInt (scalar 0) x=0 := by
  simp only [evalInt,scalar,evalAt,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

set_option maxHeartbeats 1500000 in
theorem one_minor_all_conjugates (q s : Int) (D : Nat) (a : C) (x y z d1 d2 d3 : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx0 : x*x*x-x+(q:F)=0) (hy0 : y*y*y-y+(q:F)=0) (hz0 : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hx : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) x*d1=evalInt a x)
    (hy : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) y*d2=evalInt a y)
    (hz : evalInt (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D) z*d3=evalInt a z)
    (h01 : d1≠ 0) :
    d2≠ 0 ∧ d3≠ 0 ∧ 1≤ (norm q a).natAbs ∧
      ((q ^ (2*D) : Int):F)*(d1*d2*d3)=(norm q a:F) := by
  let B := pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D
  have hqn : q≠ 0 := by omega
  have eqB : norm q B=q^(2*D) := by
    change norm q (pow q (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) D)=q^(2*D)
    rw [norm_pow,norm_common_denominator q s hs,Int.pow_mul]
    have sq : q*q=q^2 := by grind only
    rw [sq]
  have hB0 : evalInt B x≠ 0 := by
    intro h
    have e := evalInt_zero_at_odd_cubic_root q B x hci hq hx0 h
    rw [e] at eqB
    have t : norm q (scalar 0)=0 := by simp [norm,scalar]
    rw [t] at eqB
    exact Int.pow_ne_zero hqn eqB.symm
  have ha : a≠ scalar 0 := by
    intro h
    rw [h,evalInt_scalar_zero] at hx
    exact (Lean.Grind.Field.of_mul_eq_zero hx).elim hB0 h01
  have h02 : d2≠ 0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at hy
    exact ha (evalInt_zero_at_odd_cubic_root q a y hci hq hy0 hy.symm)
  have h03 : d3≠ 0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at hz
    exact ha (evalInt_zero_at_odd_cubic_root q a z hci hq hz0 hz.symm)
  have eq := cleared_minor_norm_product q s D a x y z d1 d2 d3 hs h1 h2 h3 hx hy hz
  refine ⟨h02,h03,norm_num_nonzero_natAbs q a _ _ eq ?_ ?_,eq⟩
  · intro e
    exact Int.pow_ne_zero hqn (hci (e.trans (Lean.Grind.Ring.intCast_zero).symm))
  · intro e
    rcases Lean.Grind.Field.of_mul_eq_zero e with f|f
    · exact (Lean.Grind.Field.of_mul_eq_zero f).elim h01 h02
    · exact h03 f

end SameClearedMinor

set_option maxHeartbeats 1500000 in
structure MinorTerm where
  coeff : Int
  uexp : Nat
  aexp : Nat

set_option maxHeartbeats 1500000 in
def clearTerm (q : Int) (U A B : C) (nmin D : Nat) (t : MinorTerm) : C :=
  mul q (mul q (mul q (scalar t.coeff) (pow q U t.uexp))
    (pow q A (t.aexp-nmin))) (pow q B (D-(t.aexp-nmin)))

set_option maxHeartbeats 1500000 in
def clearTermList (q : Int) (U A B : C) (nmin D : Nat) : List MinorTerm → C
  | [] => scalar 0
  | t::ts => add (clearTerm q U A B nmin D t) (clearTermList q U A B nmin D ts)

section ClearList

variable {F : Type} [Lean.Grind.CommRing F]
local instance cubicBoundIntCast40 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem evalInt_add (z w : C) (x : F) : evalInt (add z w) x=evalInt z x+evalInt w x := by
  simp only [evalInt,evalAt,add,Lean.Grind.Ring.intCast_add]
  grind only

set_option maxHeartbeats 1500000 in
theorem evalInt_scalar (a : Int) (x : F) : evalInt (scalar a) x=(a:F) := by
  simp only [evalInt,evalAt,scalar,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

set_option maxHeartbeats 1500000 in
theorem evalInt_pow (q : Int) (z : C) (x : F) (hx : x*x*x-x+(q:F)=0) (n : Nat) :
    evalInt (pow q z n) x=(evalInt z x)^n := by
  induction n with
  | zero => simp only [pow,evalInt_scalar,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]
  | succ n ih =>
    rw [pow,evalInt_mul q _ _ _ hx,ih,Lean.Grind.Semiring.pow_succ]
    grind only

set_option maxHeartbeats 1500000 in
def termValue (U alpha : F) (t : MinorTerm) : F :=
  (t.coeff:F)*U^t.uexp*alpha^t.aexp

set_option maxHeartbeats 1500000 in
def termValueList (U alpha : F) : List MinorTerm → F
  | [] => 0
  | t::ts => termValue U alpha t+termValueList U alpha ts

set_option maxHeartbeats 1500000 in
theorem clearTerm_eval (q : Int) (U A B : C) (x alpha : F) (nmin D : Nat) (t : MinorTerm)
    (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hl : nmin≤ t.aexp) (hh : t.aexp≤ nmin+D) :
    (evalInt B x)^D*termValue (evalInt U x) alpha t =
      alpha^nmin*evalInt (clearTerm q U A B nmin D t) x := by
  simp only [termValue,clearTerm,evalInt_mul q _ _ _ hx,evalInt_pow q _ _ hx,evalInt_scalar]
  let d := t.aexp-nmin
  have ea : alpha^t.aexp=alpha^nmin*alpha^d := by
    rw [←Lean.Grind.Semiring.pow_add]
    have e : nmin+d=t.aexp := by dsimp [d]; omega
    rw [e]
  have eb : (evalInt B x)^D=(evalInt B x)^d*(evalInt B x)^(D-d) := by
    rw [←Lean.Grind.Semiring.pow_add]
    have e : d+(D-d)=D := by dsimp [d]; omega
    rw [e]
  have er : alpha^d*(evalInt B x)^d=(evalInt A x)^d := by
    rw [←Lean.Grind.CommSemiring.mul_pow,hr]
  rw [ea,eb]
  change _ = alpha^nmin*((t.coeff:F)*(evalInt U x)^t.uexp*(evalInt A x)^d*(evalInt B x)^(D-d))
  rw [←er]
  grind only

set_option maxHeartbeats 1500000 in
theorem clearTermList_evaluation (q : Int) (U A B : C) (x alpha : F) (nmin D : Nat)
    (terms : List MinorTerm) (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hR : ∀ t∈ terms, nmin≤ t.aexp ∧ t.aexp≤ nmin+D) :
    (evalInt B x)^D*termValueList (evalInt U x) alpha terms =
      alpha^nmin*evalInt (clearTermList q U A B nmin D terms) x := by
  induction terms with
  | nil => simp only [termValueList,clearTermList,evalInt_scalar,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.mul_zero]
  | cons t ts ih =>
    have ⟨hl,hh⟩ := hR t List.mem_cons_self
    simp only [termValueList,clearTermList,evalInt_add,Lean.Grind.Semiring.left_distrib]
    rw [clearTerm_eval q U A B x alpha nmin D t hx hr hl hh,
      ih (fun u hu => hR u (List.mem_cons_of_mem t hu))]

end ClearList

section ClearScaled

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundIntCast41 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem clearTermList_normalized (q : Int) (U A B : C) (x alpha d : F) (nmin D : Nat)
    (terms : List MinorTerm) (hx : x*x*x-x+(q:F)=0) (hr : alpha*evalInt B x=evalInt A x)
    (hA : alpha≠ 0) (hR : ∀ t∈ terms, nmin≤ t.aexp ∧ t.aexp≤ nmin+D)
    (hd : termValueList (evalInt U x) alpha terms=alpha^nmin*d) :
    evalInt (pow q B D) x*d=evalInt (clearTermList q U A B nmin D terms) x := by
  have e := clearTermList_evaluation q U A B x alpha nmin D terms hx hr hR
  rw [hd] at e
  rw [evalInt_pow q B x hx D]
  have eq : alpha^nmin*((evalInt B x)^D*d-
      evalInt (clearTermList q U A B nmin D terms) x)=0 := by grind only
  rcases Lean.Grind.Field.of_mul_eq_zero eq with ha|ha
  · exact False.elim (hA (Lean.Grind.Field.of_pow_eq_zero _ _ ha))
  · grind only

end ClearScaled

set_option maxHeartbeats 1500000 in
def combineTerms (a b : MinorTerm) : MinorTerm :=
  ⟨a.coeff*b.coeff,a.uexp+b.uexp,a.aexp+b.aexp⟩

set_option maxHeartbeats 1500000 in
def productTerm : List MinorTerm → MinorTerm
  | [] => ⟨1,0,0⟩
  | a::as => combineTerms a (productTerm as)

section DeterminantMonomialNorm

variable {F : Type} [Lean.Grind.Field F]
local instance cubicBoundIntCast42 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
theorem termValue_mul (U alpha : F) (a b : MinorTerm) :
    termValue U alpha (combineTerms a b)=termValue U alpha a*termValue U alpha b := by
  simp only [termValue,combineTerms,Lean.Grind.Ring.intCast_mul,Lean.Grind.Semiring.pow_add]
  grind only

set_option maxHeartbeats 1500000 in
theorem termValue_product (U alpha : F) (terms : List MinorTerm) :
    termValue U alpha (productTerm terms) = (terms.map (termValue U alpha)).prod := by
  induction terms with
  | nil =>
    simp only [termValue,productTerm,List.map_nil,List.prod_nil,Lean.Grind.Ring.intCast_one,
      Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]
  | cons t ts ih =>
    change termValue U alpha (combineTerms t (productTerm ts)) =
      termValue U alpha t*(ts.map (termValue U alpha)).prod
    rw [termValue_mul,ih]

set_option maxHeartbeats 1500000 in
theorem determinant_monomial_norm (q s : Int) (U : C) (nmin D : Nat)
    (terms : List MinorTerm) (x y z ax ay az dx dy dz : F)
    (hci : Function.Injective fun a : Int => (a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hR : ∀ t∈ terms, nmin≤ t.aexp ∧ t.aexp≤ nmin+D)
    (hra : ax*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=evalInt (pow q ⟨-s,1,0⟩ 2) x)
    (hrb : ay*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) y=evalInt (pow q ⟨-s,1,0⟩ 2) y)
    (hrc : az*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) z=evalInt (pow q ⟨-s,1,0⟩ 2) z)
    (ha : termValueList (evalInt U x) ax terms=ax^nmin*dx)
    (hb : termValueList (evalInt U y) ay terms=ay^nmin*dy)
    (hc : termValueList (evalInt U z) az terms=az^nmin*dz)
    (hne : dx≠ 0) :
    let a := clearTermList q U (pow q ⟨-s,1,0⟩ 2) (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) nmin D terms
    dy≠ 0 ∧ dz≠ 0 ∧ 1≤ (norm q a).natAbs ∧
      ((q^(2*D):Int):F)*
        (termValueList (evalInt U x) ax terms * termValueList (evalInt U y) ay terms *
          termValueList (evalInt U z) az terms)=(norm q a:F) := by
  let A := pow q ⟨-s,1,0⟩ 2
  let B := mul q ⟨0,1,0⟩ ⟨s,1,0⟩
  let a := clearTermList q U A B nmin D terms
  have hqn : q≠ 0 := by omega
  have ss : -s=1 ∨ -s= -1 := by rcases hs with h|h <;> rw [h] <;> decide
  have NA : norm q A=q*q := by
    change norm q (pow q ⟨-s,1,0⟩ 2)=q*q
    rw [norm_pow,norm_beta_sign q (-s) ss]
    grind only
  have NB : norm q B=q*q := norm_common_denominator q s hs
  have A0 (t : F) (ht : t*t*t-t+(q:F)=0) : evalInt A t≠ 0 := by
    intro hh
    have e := evalInt_zero_at_odd_cubic_root q A t hci hq ht hh
    rw [e] at NA
    have nz : norm q (scalar 0)=0 := by simp [norm,scalar]
    rw [nz] at NA
    exact Int.mul_ne_zero hqn hqn NA.symm
  have pn (t alpha : F) (ht : t*t*t-t+(q:F)=0)
      (h : alpha*evalInt B t=evalInt A t) : alpha≠ 0 := by
    intro he
    rw [he,Lean.Grind.Semiring.zero_mul] at h
    exact A0 t ht h.symm
  have c1 := clearTermList_normalized q U A B x ax dx nmin D terms hx hra (pn x ax hx hra) hR ha
  have c2 := clearTermList_normalized q U A B y ay dy nmin D terms hy hrb (pn y ay hy hrb) hR hb
  have c3 := clearTermList_normalized q U A B z az dz nmin D terms hz hrc (pn z az hz hrc) hR hc
  have cp := one_minor_all_conjugates q s D a x y z dx dy dz hci hq hs hx hy hz h1 h2 h3 c1 c2 c3 hne
  obtain ⟨nz2,nz3,normAbs,normEq⟩ := cp
  have ap := evalInt_norm q A x y z h1 h2 h3
  have bp := evalInt_norm q B x y z h1 h2 h3
  rw [NA] at ap
  rw [NB] at bp
  change ax*evalInt B x=evalInt A x at hra
  change ay*evalInt B y=evalInt A y at hrb
  change az*evalInt B z=evalInt A z at hrc
  have e : (ax*ay*az)*((q*q:Int):F) = ((q*q:Int):F) := by
    calc
      _ = (ax*ay*az)*(evalInt B x*evalInt B y*evalInt B z) :=
        congrArg (fun k : F => (ax*ay*az)*k) bp.symm
      _ = (ax*evalInt B x)*(ay*evalInt B y)*(az*evalInt B z) := by grind only
      _ = _ := by rw [hra,hrb,hrc,ap]
  have f : (ax*ay*az-1)*((q*q:Int):F)=0 := by grind only
  have alphaNorm : ax*ay*az=1 := by
    rcases Lean.Grind.Field.of_mul_eq_zero f with h|h
    · grind only
    · exact False.elim (Int.mul_ne_zero hqn hqn
        (hci (h.trans (Lean.Grind.Ring.intCast_zero).symm)))
  have alphaPow : ax^nmin*ay^nmin*az^nmin=1 := by
    rw [←Lean.Grind.CommSemiring.mul_pow,←Lean.Grind.CommSemiring.mul_pow,alphaNorm,
      Lean.Grind.Semiring.one_pow]
  have raw : termValueList (evalInt U x) ax terms*termValueList (evalInt U y) ay terms*
      termValueList (evalInt U z) az terms=dx*dy*dz := by
    rw [ha,hb,hc]
    calc
      _ = (ax^nmin*ay^nmin*az^nmin)*(dx*dy*dz) := by grind only
      _ = _ := by rw [alphaPow,Lean.Grind.Semiring.one_mul]
  refine ⟨nz2,nz3,normAbs,?_⟩
  rw [raw]
  exact normEq

end DeterminantMonomialNorm

end CubicOrderCore

namespace CubicCanonicalNorm

open Lean.Grind
local instance cubicBoundIntCast43 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

set_option maxHeartbeats 1500000 in
def toNormTerm (t : CubicPermutationWindow.MinorTerm) : CubicOrderCore.MinorTerm :=
  ⟨t.coeff,t.uexp,t.aexp⟩

section FieldBridge

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
theorem converted_term_sum (U alpha : F) (ts : List CubicPermutationWindow.MinorTerm) :
    CubicOrderCore.termValueList U alpha (ts.map toNormTerm) =
      (ts.map (CubicPermutationWindow.monomialValue U alpha)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,CubicOrderCore.termValueList,CubicOrderCore.termValue,
      CubicPermutationWindow.monomialValue,toNormTerm,ih]

set_option maxHeartbeats 1500000 in
def signedArrayValue {n : Nat} (coef : Fin n→ Fin n→ Int) (ell r w : Fin n→ Nat)
    (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) : F :=
  (ps.map (fun p => (p.sign:F)*((List.finRange n).map (fun i =>
    (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod)).sum

set_option maxHeartbeats 1500000 in
theorem value_is_converted_monomial_sum {n : Nat} (coef : Fin n→ Fin n→ Int)
    (ell r w : Fin n→ Nat) (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    CubicOrderCore.termValueList U alpha
      ((ps.map (CubicPermutationWindow.permutationTerm coef ell r w)).map toNormTerm) =
      signedArrayValue coef ell r w U alpha ps := by
  rw [converted_term_sum,CubicPermutationWindow.signed_permutation_sum_value]
  rfl

set_option maxHeartbeats 1500000 in
theorem pow_nonzero_of_nonzero (z : F) (h : z≠ 0) (n : Nat) : z^n≠ 0 := by
  induction n with
  | zero =>
    simp only [Lean.Grind.Semiring.pow_zero]
    exact Ne.symm Lean.Grind.Field.zero_ne_one
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    intro h0
    rcases Lean.Grind.Field.of_mul_eq_zero h0 with e|e
    · exact ih e
    · exact h e

set_option maxHeartbeats 1500000 in
theorem actual_canonical_minor_norm (q s : Int) (U : CubicOrderCore.C)
    (K L R S : Nat) (coef : Fin (K*L)→ Fin (K*L)→ Int)
    (capacityDen capacityNum : Int) (cols : Fin (K*L)→ Fin R×Fin S)
    (ci : Function.Injective cols)
    (ps : List (CubicPermutationWindow.SignedPermutation (K*L))) (psne : ps≠[])
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (hA : 0< capacityNum) (hB : 0< capacityDen)
    (shape : capacityDen^2*((R:Int)*(S:Int))< 36*capacityNum^2*((K:Int)*(L:Int)))
    (x y z ax ay az : F) (hci : Function.Injective fun a : Int=>(a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hra : ax*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) x)
    (hrb : ay*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) y=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) y)
    (hrc : az*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) z=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) z) :
    let e := fun i : Fin (K*L)=>i.val%L
    let r := fun j : Fin (K*L)=>(cols j).1.val
    let w := fun j : Fin (K*L)=>(cols j).2.val
    let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
    let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
    let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
    dx≠ 0 → ∃ D : Nat, ∃ N : Int,
      capacityDen*(D:Int)< capacityNum*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      dy≠ 0 ∧ dz≠ 0 ∧ 1≤ N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F) := by
  let e := fun i : Fin (K*L)=>i.val%L
  let r := fun j : Fin (K*L)=>(cols j).1.val
  let w := fun j : Fin (K*L)=>(cols j).2.val
  let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
  let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
  let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
  change dx≠ 0 → ∃ D : Nat, ∃ N : Int,
    capacityDen*(D:Int)< capacityNum*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
    dy≠ 0 ∧ dz≠ 0 ∧ 1≤ N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F)
  intro dxne
  have cap := CubicLaurentWindow.canonical_laurent_exponent_window K L R S coef
    capacityNum capacityDen cols ci ps psne hK hL hR hS hA hB shape
  obtain ⟨nmin,D,bd,hw⟩ := cap
  let terms := (ps.map (CubicPermutationWindow.permutationTerm coef e r w)).map toNormTerm
  have tr : ∀ t∈ terms,nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
    intro t mem
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp mem
    exact hw k km
  let A := CubicOrderCore.pow q ⟨-s,1,0⟩ 2
  have sa : -s=1 ∨ -s= -1 := by rcases hs with hh|hh <;> rw [hh] <;> decide
  have na : CubicOrderCore.norm q A=q*q := by
    unfold A
    rw [CubicOrderCore.norm_pow,CubicOrderCore.norm_beta_sign q (-s) sa]
    grind only
  have np := CubicOrderCore.evalInt_norm q A x y z h1 h2 h3
  rw [na] at np
  have qn : q≠ 0 := by omega
  have rab : ((q*q:Int):F)≠ 0 := fun z=>Int.mul_ne_zero qn qn (hci
    (z.trans (Lean.Grind.Ring.intCast_zero).symm))
  have ap : CubicOrderCore.evalInt A x≠ 0 ∧ CubicOrderCore.evalInt A y≠ 0 ∧
      CubicOrderCore.evalInt A z≠ 0 := by
    constructor
    · intro ha
      rw [ha,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul] at np
      exact rab np.symm
    · constructor
      · intro hb
        rw [hb,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul] at np
        exact rab np.symm
      · intro hc
        rw [hc,Lean.Grind.Semiring.mul_zero] at np
        exact rab np.symm
  have bx : ax≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hra
    exact ap.1 hra.symm
  have byy : ay≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hrb
    exact ap.2.1 hrb.symm
  have bz : az≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hrc
    exact ap.2.2 hrc.symm
  let tx := (ax^nmin)⁻¹*dx
  let ty := (ay^nmin)⁻¹*dy
  let tz := (az^nmin)⁻¹*dz
  have xv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U x) ax ps
  have yv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U y) ay ps
  have zv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U z) az ps
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U x) ax terms=dx at xv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U y) ay terms=dy at yv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U z) az terms=dz at zv
  have cx : ax^nmin*tx=dx := by
    unfold tx
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero ax bx _),Lean.Grind.Semiring.one_mul]
  have cy : ay^nmin*ty=dy := by
    unfold ty
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero ay byy _),Lean.Grind.Semiring.one_mul]
  have cz : az^nmin*tz=dz := by
    unfold tz
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero az bz _),Lean.Grind.Semiring.one_mul]
  have nz : tx≠ 0 := by
    intro t0
    rw [t0,Lean.Grind.Semiring.mul_zero] at cx
    exact dxne cx.symm
  obtain ⟨nz2,nz3,nn,ne⟩ := CubicOrderCore.determinant_monomial_norm q s U nmin D terms
    x y z ax ay az tx ty tz hci hq hs hx hy hz h1 h2 h3 tr hra hrb hrc
    (xv.trans cx.symm) (yv.trans cy.symm) (zv.trans cz.symm) nz
  refine ⟨D,_,bd,?_,?_,nn,?_⟩
  · intro zero
    change dy=0 at zero
    rw [zero] at cy
    exact nz2 ((Lean.Grind.Field.of_mul_eq_zero cy).resolve_left (pow_nonzero_of_nonzero ay byy _))
  · intro zero
    change dz=0 at zero
    rw [zero] at cz
    exact nz3 ((Lean.Grind.Field.of_mul_eq_zero cz).resolve_left (pow_nonzero_of_nonzero az bz _))
  · rw [xv,yv,zv] at ne
    exact ne

end FieldBridge

section DeterminantOrientation

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
theorem numeric_det_equals_canonical_expansion {n : Nat} (coef : Fin n→ Fin n→ Int)
    (ell r w : Fin n→ Nat) (U alpha : F) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    CubicSyntheticRoots.numericDet (rawLaurentArray coef ell r w U alpha) (ps.map castSignedChoice)=
      signedArrayValue coef ell r w U alpha ps := by
  simp only [CubicSyntheticRoots.numericDet,signedArrayValue,List.map_map,Function.comp_def,
    column_choice_equals_row_choice,rawLaurentArray]

end DeterminantOrientation
end CubicCanonicalNorm

namespace CubicActualRootValues

open Lean.Grind CubicOrderCore CubicFiniteMagnitude
local instance cubicBoundNatCast44 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast45 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
theorem eval_int_linear (a : Int) (x : F) : evalInt ⟨a,1,0⟩ x=(a:F)+x := by
  simp only [evalInt,evalAt,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

set_option maxHeartbeats 1500000 in
theorem eval_int_p_minus (p : Int) (x : F) : evalInt ⟨p,-1,0⟩ x=(p:F)-x := by
  simp only [evalInt,evalAt,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]
  grind only

set_option maxHeartbeats 1500000 in
theorem inverse_nat_power (x : F) (n : Nat) : (x⁻¹)^n=(x^n)⁻¹ := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Field.inv_one]
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Field.inv_mul,ih]

set_option maxHeartbeats 1500000 in
def alphaOne (q : Int) (U : C) (x : F) : F := evalInt (pow q U 3) x
set_option maxHeartbeats 1500000 in
def alphaTwo (q s : Int) (x : F) : F := (x-(s:F))^3*(-(q:F))⁻¹
set_option maxHeartbeats 1500000 in
def alphaError (p q : Int) (m : Nat) (x : F) : F := ((p:F)-x)^3*((q:F)^m)⁻¹

set_option maxHeartbeats 1500000 in
theorem alpha_two_cross (q s : Int) (x : F)
    (hs : s=1∨ s= -1) (hx : x*x*x-x+(q:F)=0) (hq : (q:F)≠ 0) :
    alphaTwo q s x*evalInt (mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=evalInt (pow q ⟨-s,1,0⟩ 2) x := by
  have ss : (s:F)^2=1 := by
    rcases hs with e|e
    · rw [e,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.one_pow]
    · rw [e,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
      grind only
  have xsign : ((-s:Int):F)+x=x-(s:F) := by rw [Lean.Grind.Ring.intCast_neg]; grind only
  rw [evalInt_mul _ _ _ _ hx,evalInt_pow _ _ _ hx,eval_int_linear,eval_int_linear,
    eval_int_linear, Lean.Grind.Ring.intCast_zero,AddCommMonoid.zero_add,xsign]
  have prod : (x-(s:F))*(x*((s:F)+x))= -(q:F) := by grind only
  have em : ((-(q:F))⁻¹)*(-(q:F))=1 := Lean.Grind.Field.inv_mul_cancel (by intro e; apply hq; grind only)
  unfold alphaTwo
  calc
    _ = (x-(s:F))^2*(((-(q:F))⁻¹)*((x-(s:F))*(x*((s:F)+x)))) := by grind only
    _ = _ := by rw [prod,em,Lean.Grind.Semiring.mul_one]

set_option maxHeartbeats 1500000 in
theorem unit_at_root (q p s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    (((p:F)-x)*evalInt U x)=(x-(s:F))^m := by
  rw [←eval_int_p_minus p x,←evalInt_mul _ _ _ _ hx,hu,evalInt_pow _ _ _ hx,eval_int_linear,
    Lean.Grind.Ring.intCast_neg]
  have e : -(s:F)+x=x-(s:F) := by grind only
  rw [e]

set_option maxHeartbeats 1500000 in
theorem unit_quotient_at_root (q p s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0) (hn : (p:F)-x≠ 0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    evalInt U x=(x-(s:F))^m*((p:F)-x)⁻¹ := by
  have h := unit_at_root q p s m U x hx hu
  have c := Lean.Grind.Field.mul_inv_cancel hn
  grind only

set_option maxHeartbeats 1500000 in
theorem norm_alpha_one_values (q : Int) (U : C) (x y z : F)
    (hU : norm q U=1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F)) :
    alphaOne q U x*alphaOne q U y*alphaOne q U z=1 := by
  have p := evalInt_norm q (pow q U 3) x y z h1 h2 h3
  rw [norm_pow,hU,Int.one_pow,Lean.Grind.Ring.intCast_one] at p
  exact p

set_option maxHeartbeats 1500000 in
theorem norm_alpha_two_values (q s : Int) (x y z : F) (hs : s=1∨ s= -1)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hq : (q:F)≠ 0) :
    alphaTwo q s x*alphaTwo q s y*alphaTwo q s z=1 := by
  have ss : -s=1∨ -s= -1 := by rcases hs with e|e <;> rw [e] <;> decide
  have p := evalInt_norm q ⟨-s,1,0⟩ x y z h1 h2 h3
  rw [norm_beta_sign q (-s) ss,Lean.Grind.Ring.intCast_neg,eval_int_linear,eval_int_linear,eval_int_linear,
    Lean.Grind.Ring.intCast_neg] at p
  have e : ∀ u : F, -(s:F)+u=u-(s:F) := by intro u; grind only
  simp only [e] at p
  have hx : (-(q:F))*( -(q:F))⁻¹=1 := Lean.Grind.Field.mul_inv_cancel (by intro h; apply hq; grind only)
  unfold alphaTwo
  calc
    _ = ((x-(s:F))*(y-(s:F))*(z-(s:F)))^3*((-(q:F))⁻¹)^3 := by
      simp only [Lean.Grind.CommSemiring.mul_pow]
      grind only
    _ = _ := by rw [←Lean.Grind.CommSemiring.mul_pow,p,hx,Lean.Grind.Semiring.one_pow]

set_option maxHeartbeats 1500000 in
theorem ratio_connects_alpha_one (p q s : Int) (m : Nat) (U : C) (x : F)
    (hx : x*x*x-x+(q:F)=0) (hm : m%2=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    alphaOne q U x*alphaError p q m x=(alphaTwo q s x)^m := by
  have powS := congrArg (fun t:F=>t^3) (unit_at_root q p s m U x hx hu)
  rw [Lean.Grind.CommSemiring.mul_pow] at powS
  have sign := congrArg (fun t : Int=>(t:F)) (neg_pow_even q m hm)
  rw [Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_pow] at sign
  unfold alphaOne alphaError alphaTwo
  rw [evalInt_pow _ _ _ hx,Lean.Grind.CommSemiring.mul_pow,inverse_nat_power,sign]
  have e : ((x-(s:F))^m)^3=((x-(s:F))^3)^m := by
    rw [←integer_power_mul,←integer_power_mul,Nat.mul_comm m 3]
  rw [←e,←powS]
  grind only

set_option maxHeartbeats 1500000 in
theorem real_alpha_ratio_cross (q s : Int) (u : F)
    (h : (-u)*(-u)*(-u)-(-u)+(q:F)=0) (hs : s=1∨ s= -1) (hq : (q:F)≠ 0) :
    alphaTwo q s (-u)*(u*(u-(s:F)))=(u+(s:F))*(u+(s:F)) := by
  have e := alpha_two_cross q s (-u) hs h hq
  rw [evalInt_mul _ _ _ _ h,evalInt_pow _ _ _ h,eval_int_linear,eval_int_linear,eval_int_linear,
    Lean.Grind.Ring.intCast_zero,AddCommMonoid.zero_add,Lean.Grind.Ring.intCast_neg] at e
  grind only

set_option maxHeartbeats 1500000 in
theorem no_ideal_unit_with_values (p q s H : Int) (m : Nat)
    (hq : q≠ 0) (he : p*p*p-p+q=q^m) (hs : s=1∨ s= -1)
    (hd : p-s=q*H) (hm : m%2=0) :
    ∃ U V : C, mul q U V=scalar 1 ∧ norm q U=1 ∧ norm q V=1 ∧
      (q∣ norm q (sub U (scalar s))) ∧ (q∣ norm q (sub V (scalar s))) ∧
      ∀ x : F, x*x*x-x+(q:F)=0 →
        (((p:F)-x)*evalInt U x=(x-(s:F))^m) ∧
        evalInt U x*evalInt V x=1 ∧
        alphaOne q U x*alphaError p q m x=(alphaTwo q s x)^m := by
  obtain ⟨U,V, hu,huv,nU,rU,rV⟩ := integral_unit_packet p q s H m hq he hs hd hm
  have z := congrArg (norm q) huv
  rw [norm_mul,nU,Int.one_mul] at z
  have nV : norm q V=1 := by simpa [CubicOrderCore.norm,CubicOrderCore.scalar] using z
  refine ⟨U,V,huv,nU,nV,rU,rV,?_⟩
  intro x hx
  have qv := congrArg (fun v=>evalInt v x) huv
  rw [evalInt_mul _ _ _ _ hx,evalInt_scalar,Lean.Grind.Ring.intCast_one] at qv
  exact ⟨unit_at_root q p s m U x hx hu,qv,ratio_connects_alpha_one p q s m U x hx hm hu⟩

end CubicActualRootValues

namespace CubicSameActualMinor

open Lean.Grind Std CubicOrderCore CubicActualRootValues CubicCanonicalArchCapacity
  CubicCanonicalNorm CubicExponentialCentering CubicActualSelectedMinor CubicFiniteMagnitude
open CubicSyntheticRoots (numericDet pascalChoose)
open CubicCompletePermutations (completePerms complete_perms_nonempty)
open CubicNumericActualDet (completeChoices)
open CubicPermutationMajorant (magnitude_int_cast)
open CubicArchArgumentBridge (cast_nat_strict)

local instance cubicBoundNatCast46 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast47 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
def canonicalCoef {K L R S : Nat} (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S)
    (i j : Fin (K*L)) : Int :=
  (pascalChoose ((cols j).1.val*m+(cols j).2.val) (rowDegree i):Int)

set_option maxHeartbeats 1500000 in
noncomputable def minorAt {K L R S : Nat} (hL : 0< L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (x : F) : F :=
  numericDet (fun i j=>laurentEntry hL pascalChoose (alphaOne q U x) (alphaTwo q s x) m i (cols j))
    (completeChoices F (K*L))

set_option maxHeartbeats 1500000 in
theorem literal_entry_in_raw_expansion {K L R S : Nat}
    (hL : 0< L) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (A B : F) (i j : Fin (K*L)) :
    laurentEntry hL pascalChoose A B m i (cols j) =
      rawLaurentArray (canonicalCoef m cols) rowPhase (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)
        A B i j := by
  simp only [laurentEntry,rawLaurentArray,canonicalCoef,decodeRow,rowDegree,rowPhase,Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.CommSemiring.mul_pow]
  rw [←integer_power_mul,←integer_power_mul,Nat.mul_comm (cols j).1.val (i.val%L),
    Nat.mul_comm (cols j).2.val (i.val%L),Lean.Grind.Semiring.mul_assoc]

set_option maxHeartbeats 1500000 in
theorem equivalent_signed_minor_at {K L R S : Nat} (hL : 0< L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (x : F) :
    minorAt hL q s U m cols x =
      signedArrayValue (canonicalCoef m cols) rowPhase (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)
        (alphaOne q U x) (alphaTwo q s x) (completePerms (K*L)) := by
  unfold minorAt
  simp only [literal_entry_in_raw_expansion hL m cols]
  exact numeric_det_equals_canonical_expansion (canonicalCoef m cols) rowPhase
    (fun j=>(cols j).1.val) (fun j=>(cols j).2.val) (alphaOne q U x) (alphaTwo q s x)
    (completePerms (K*L))

set_option maxHeartbeats 1500000 in
theorem exact_same_minor_norm {K L R S : Nat} (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (q s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Int) (ha : 0< a) (hb : 0< b)
    (shape : b^2*((R:Int)*(S:Int))< 36*a^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : q%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠ 0) :
    ∃ D : Nat, ∃ N : Int, b*(D:Int)< a*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      minorAt hL q s U m cols y≠ 0 ∧ minorAt hL q s U m cols z≠ 0 ∧ 1≤ N.natAbs ∧
      ((q^(2*D):Int):F)*(minorAt hL q s U m cols x*minorAt hL q s U m cols y*
        minorAt hL q s U m cols z)=(N:F) := by
  simp only [equivalent_signed_minor_at hL q s U m cols] at nz ⊢
  have h := actual_canonical_minor_norm q s (pow q U 3) K L R S (canonicalCoef m cols) b a
    cols ci (completePerms (K*L)) (complete_perms_nonempty (K*L)) hK hL hR hS ha hb shape
    x y z (alphaTwo q s x) (alphaTwo q s y) (alphaTwo q s z) hci hq hs hx hy hz hs1 hs2 hs3
    (alpha_two_cross q s x hs hx hq0) (alpha_two_cross q s y hs hy hq0)
    (alpha_two_cross q s z hs hz hq0)
  exact h nz

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
theorem same_minor_magnitude_lower {K L R S : Nat} (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : (q:Int)%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠ 0) (mag : F→ E) (hm : Magnitude mag) :
    ∃ D : Nat, b*D< a*(K*L)*L*S ∧
      minorAt hL q s U m cols y≠ 0 ∧ minorAt hL q s U m cols z≠ 0 ∧
      1≤ (q:E)^(2*D)*(mag (minorAt hL q s U m cols x)*mag (minorAt hL q s U m cols y)*
        mag (minorAt hL q s U m cols z)) := by
  have hqI : ((q:Int):F)≠ 0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hq0
  have hxI : x*x*x-x+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hx
  have hyI : y*y*y-y+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hy
  have hzI : z*z*z-z+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hz
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Lean.Grind.Ring.intCast_natCast] using hs3
  obtain ⟨D,N,cap,yne,zne,nabs,e⟩ := exact_same_minor_norm hK hL hR hS q s U m cols ci a b
    (by omega) (by omega) shape x y z hci hqI hq hs hxI hyI hzI hs1 hs2 hs3I nz
  refine ⟨D,?_,yne,zne,?_⟩
  · apply Int.ofNat_lt.mp
    simpa only [Int.natCast_mul] using cap
  · have v := congrArg mag e
    simp only [hm.multiply,Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_natCast,magnitude_pow mag hm,hm.naturals,
      magnitude_int_cast mag hm] at v
    rw [v,←Lean.Grind.Semiring.natCast_one]
    rcases Nat.lt_or_eq_of_le nabs with h|h
    · exact Preorder.le_of_lt (cast_nat_strict h)
    · rw [h]
      exact IsPreorder.le_refl _

end CubicSameActualMinor

namespace CubicCenterNormCancellation

open Lean.Grind Std CubicExponentialCentering CubicFiniteMagnitude
local instance cubicBoundNatCast48 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
def columnCenter (L m Rsum Wsum : Nat) (ell lam : F) : F :=
  phaseAvg L*((Rsum:F)*((m:F)*ell-lam)+(Wsum:F)*ell)

set_option maxHeartbeats 1500000 in
theorem squared_center_factor (L m Rsum Wsum : Nat) (hL : 0< L) (ell lam : F)
    (exp : F→ F) (he : ExpLaws exp) (two : (2:F)≠ 0) :
    (exp (columnCenter L m Rsum Wsum ell lam))^2=
      (exp ((m:F)*ell-lam))^((L-1)*Rsum)*(exp ell)^((L-1)*Wsum) := by
  rw [pow_exp exp he,pow_exp exp he,pow_exp exp he,←he.add]
  apply congrArg exp
  have d : (2:F)*phaseAvg L=(L:F)-1 := by
    unfold phaseAvg
    have inv := Lean.Grind.Field.mul_inv_cancel two
    grind only
  have castSub : ((L-1:Nat):F)=(L:F)-1 := by
    have l : L-1+1=L := by omega
    have t := congrArg (fun k : Nat=>(k:F)) l
    rw [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one] at t
    grind only
  simp only [Lean.Grind.Semiring.natCast_mul,castSub,Lean.Grind.Semiring.natCast_eq_ofNat 2]
  unfold columnCenter
  grind only

set_option maxHeartbeats 1500000 in
theorem three_centers_square (L m Rsum Wsum : Nat) (hL : 0< L) (two : (2:F)≠ 0)
    (ell1 ell2 ell3 lam1 lam2 lam3 : F)
    (exp : F→ F) (he : ExpLaws exp)
    (h1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1)
    (h2 : exp ell1*exp ell2*exp ell3=1) :
    (exp (columnCenter L m Rsum Wsum ell1 lam1)*
      exp (columnCenter L m Rsum Wsum ell2 lam2)*
      exp (columnCenter L m Rsum Wsum ell3 lam3))^2=1 := by
  simp only [Lean.Grind.CommSemiring.mul_pow,squared_center_factor L m Rsum Wsum hL _ _ exp he two]
  let n := (L-1)*Rsum
  let t := (L-1)*Wsum
  have e : ((exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3))^n)*
    ((exp ell1*exp ell2*exp ell3)^t)=1 := by rw [h1,h2,Lean.Grind.Semiring.one_pow,Lean.Grind.Semiring.one_pow,Lean.Grind.Semiring.one_mul]
  simp only [Lean.Grind.CommSemiring.mul_pow] at e
  dsimp only [n,t] at e
  grind only

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
theorem mag_square_one (mag : F→ E) (hm : Magnitude mag) (z : F) (h : z^2=1) :
    mag z=1 := by
  have t := congrArg mag h
  rw [magnitude_pow mag hm,hm.one] at t
  have p := hm.nonnegative z
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have c : mag z+1≠ 0 := by grind only
  have f := Lean.Grind.Field.mul_inv_cancel c
  grind only

set_option maxHeartbeats 1500000 in
theorem triple_center_factors_mag_one (L m Rsum Wsum : Nat) (hL : 0< L) (two : (2:F)≠ 0)
    (ell1 ell2 ell3 lam1 lam2 lam3 : F)
    (exp : F→ F) (he : ExpLaws exp)
    (h1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1)
    (h2 : exp ell1*exp ell2*exp ell3=1) (mag : F→ E) (hm : Magnitude mag) :
    mag (exp (columnCenter L m Rsum Wsum ell1 lam1))*
      mag (exp (columnCenter L m Rsum Wsum ell2 lam2))*
      mag (exp (columnCenter L m Rsum Wsum ell3 lam3))=1 := by
  have e := mag_square_one mag hm _ (three_centers_square L m Rsum Wsum hL two _ _ _ _ _ _ exp he h1 h2)
  simpa only [hm.multiply] using e

set_option maxHeartbeats 1500000 in
theorem centered_norm_product
    (d1 d2 d3 f1 f2 f3 c1 c2 c3 : F) (mag : F→ E) (hm : Magnitude mag)
    (h1 : d1=c1*f1) (h2 : d2=c2*f2) (h3 : d3=c3*f3)
    (h : mag c1*mag c2*mag c3=1) :
    mag d1*mag d2*mag d3=mag f1*mag f2*mag f3 := by
  rw [h1,h2,h3,hm.multiply,hm.multiply,hm.multiply]
  grind only

end CubicCenterNormCancellation

namespace CubicConcreteLogAlgebra

open Lean.Grind CubicActualRootValues CubicOrderCore CubicExponentialCentering
local instance cubicBoundNatCast49 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast50 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
variable {F : Type} [Lean.Grind.Field F]

set_option maxHeartbeats 1500000 in
theorem exp_value_nonzero (exp : F→ F) (he : ExpLaws exp) (u : F) : exp u≠ 0 := by
  have e : u+(-u)=0 := by grind only
  have h := he.add u (-u)
  rw [e,he.zero] at h
  intro z
  rw [z,Lean.Grind.Semiring.zero_mul] at h
  exact Lean.Grind.Field.zero_ne_one h.symm

set_option maxHeartbeats 1500000 in
theorem exp_minus (exp : F→ F) (he : ExpLaws exp) (u : F) : exp (-u)=(exp u)⁻¹ := by
  have e : u+(-u)=0 := by grind only
  have h := he.add u (-u)
  rw [e,he.zero] at h
  have c := Lean.Grind.Field.mul_inv_cancel (exp_value_nonzero exp he u)
  grind only

set_option maxHeartbeats 1500000 in
theorem exp_diff (exp : F→ F) (he : ExpLaws exp) (u v : F) : exp (u-v)=exp u*(exp v)⁻¹ := by
  have e : u-v=u+(-v) := by grind only
  rw [e,he.add,exp_minus exp he]

set_option maxHeartbeats 1500000 in
def smallEll (log : F→ F) (s x : F) : F :=
  2*log (1-s*x⁻¹)-log (1+s*x⁻¹)

set_option maxHeartbeats 1500000 in
def smallLambda (log : F→ F) (p x correction : F) : F :=
  3*log (1-x*p⁻¹)+correction

set_option maxHeartbeats 1500000 in
theorem explode_small_ell (exp log : F→ F) (he : ExpLaws exp) (s x : F)
    (hl1 : exp (log (1-s*x⁻¹))=1-s*x⁻¹)
    (hl2 : exp (log (1+s*x⁻¹))=1+s*x⁻¹) :
    exp (smallEll log s x)=(1-s*x⁻¹)^2*(1+s*x⁻¹)⁻¹ := by
  unfold smallEll
  rw [exp_diff exp he,Lean.Grind.Semiring.ofNat_eq_natCast 2,←pow_exp exp he,hl1,hl2]

set_option maxHeartbeats 1500000 in
theorem root_shifts_nonzero (q s : Int) (x : F) (hq : (q:F)≠ 0)
    (hs : s=1∨ s= -1) (hx : x*x*x-x+(q:F)=0) :
    x≠ 0 ∧ x-(s:F)≠ 0 ∧ x+(s:F)≠ 0 := by
  have ss : (s:F)*(s:F)=1 := by
    rcases hs with e|e
    · rw [e,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.one_mul]
    · rw [e,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]
      grind only
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [e] at hx
    exact hq (by grind only)
  · intro e
    have ex : x=(s:F) := by grind only
    rw [ex] at hx
    exact hq (by grind only)
  · intro e
    have ex : x= -(s:F) := by grind only
    rw [ex] at hx
    exact hq (by grind only)

set_option maxHeartbeats 1500000 in
theorem log_unit_second_equals_alpha (q s : Int) (x : F)
    (hq : (q:F)≠ 0) (hs : s=1∨ s= -1) (hx : x*x*x-x+(q:F)=0)
    (exp log : F→ F) (he : ExpLaws exp)
    (hl1 : exp (log (1-(s:F)*x⁻¹))=1-(s:F)*x⁻¹)
    (hl2 : exp (log (1+(s:F)*x⁻¹))=1+(s:F)*x⁻¹) :
    exp (smallEll log (s:F) x)=alphaTwo q s x := by
  obtain ⟨x0,xm,xp⟩ := root_shifts_nonzero q s x hq hs hx
  have X := Lean.Grind.Field.mul_inv_cancel x0
  have e := alpha_two_cross q s x hs hx hq
  rw [evalInt_mul _ _ _ _ hx,evalInt_pow _ _ _ hx,eval_int_linear,eval_int_linear,eval_int_linear,
    Lean.Grind.Ring.intCast_zero,AddCommMonoid.zero_add,Lean.Grind.Ring.intCast_neg] at e
  have cross : alphaTwo q s x*(x*(x+(s:F)))=(x-(s:F))^2 := by
    have hpp : (s:F)+x=x+(s:F) := by grind only
    have hmp : -(s:F)+x=x-(s:F) := by grind only
    rwa [hpp,hmp] at e
  have h1 : (1-(s:F)*x⁻¹)*x=x-(s:F) := by grind only
  have h2 : (1+(s:F)*x⁻¹)*x=x+(s:F) := by grind only
  have lm : 1+(s:F)*x⁻¹≠ 0 := by
    intro z
    rw [z,Lean.Grind.Semiring.zero_mul] at h2
    exact xp h2.symm
  have L := Lean.Grind.Field.mul_inv_cancel lm
  rw [explode_small_ell exp log he _ _ hl1 hl2]
  have m : (1-(s:F)*x⁻¹)^2*(1+(s:F)*x⁻¹)⁻¹*(x*(x+(s:F)))=(x-(s:F))^2 := by
    rw [←h2,←h1,Lean.Grind.CommSemiring.mul_pow]
    grind only
  have ne : x*(x+(s:F))≠ 0 := fun e=>(Lean.Grind.Field.of_mul_eq_zero e).elim x0 xp
  have p := Lean.Grind.Field.mul_inv_cancel ne
  grind only

set_option maxHeartbeats 1500000 in
theorem log_error_equals_alpha_error (p q : Int) (m : Nat) (x c : F) (p0 : (p:F)≠ 0)
    (exp log : F→ F) (he : ExpLaws exp)
    (hl : exp (log (1-x*(p:F)⁻¹))=1-x*(p:F)⁻¹)
    (hc : exp c=(p:F)^3*((q:F)^m)⁻¹) :
    exp (smallLambda log (p:F) x c)=alphaError p q m x := by
  unfold smallLambda alphaError
  rw [he.add,Lean.Grind.Semiring.ofNat_eq_natCast 3,←pow_exp exp he,hl,hc]
  have P := Lean.Grind.Field.mul_inv_cancel p0
  have t : (1-x*(p:F)⁻¹)*(p:F)=(p:F)-x := by grind only
  rw [←Lean.Grind.Semiring.mul_assoc,←Lean.Grind.CommSemiring.mul_pow,t]

set_option maxHeartbeats 1500000 in
theorem log_ratio_equals_alpha_one (p q s : Int) (m : Nat) (U : C) (x ell lam : F)
    (exp : F→ F) (he : ExpLaws exp) (hx : x*x*x-x+(q:F)=0) (even : m%2=0)
    (hu : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m)
    (h1 : exp ell=alphaTwo q s x) (h2 : exp lam=alphaError p q m x) :
    exp ((m:F)*ell-lam)=alphaOne q U x := by
  rw [exp_diff exp he,←pow_exp exp he,h1,h2]
  have h := ratio_connects_alpha_one p q s m U x hx even hu
  have q := Lean.Grind.Field.mul_inv_cancel (exp_value_nonzero exp he lam)
  rw [h2] at q
  grind only

end CubicConcreteLogAlgebra

namespace CubicClosedNormLink

open Lean.Grind Std CubicSameActualMinor CubicCenterNormCancellation CubicActualRootValues
  CubicExponentialCentering CubicFiniteMagnitude CubicCanonicalArchCapacity
open CubicOrderCore (C norm)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
local instance cubicBoundNatCast51 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast52 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
noncomputable def centeredAt {K L R S : Nat} (hL : 0< L) (exp : F→ F) (ell lam ctr : F)
    (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) : F :=
  numericDet (centeredExpArray hL exp ell lam ctr 1 1 m cols) (completeChoices F (K*L))

set_option maxHeartbeats 1500000 in
def rTotal {K L R S : Nat} (cols : Fin (K*L)→ Fin R×Fin S) : Nat :=
  ((List.finRange (K*L)).map (fun j=>(cols j).1.val)).sum

set_option maxHeartbeats 1500000 in
def wTotal {K L R S : Nat} (cols : Fin (K*L)→ Fin R×Fin S) : Nat :=
  ((List.finRange (K*L)).map (fun j=>(cols j).2.val)).sum

set_option maxHeartbeats 1500000 in
theorem nat_total_cast {I : Type} (xs : List I) (v : I→ Nat) :
    (((xs.map v).sum:Nat):F)=(xs.map (fun i=>(v i:F))).sum := by
  induction xs with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.natCast_zero]
  | cons j js ih => simp only [List.map_cons,List.sum_cons,Lean.Grind.Semiring.natCast_add,ih]

set_option maxHeartbeats 1500000 in
theorem same_minor_exact_center_prefactor {K L R S : Nat} (hL : 0< L)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S)
    (x ell lam ctr : F) (exp : F→ F) (he : ExpLaws exp)
    (two : (2:F)≠ 0) (hnat : Function.Injective fun t : Nat=>(t:F))
    (h1 : exp ((m:F)*ell-lam)=alphaOne q U x) (h2 : exp ell=alphaTwo q s x) :
    minorAt hL q s U m cols x =
      exp (columnCenter L m (rTotal cols) (wTotal cols) ell lam)*centeredAt hL exp ell lam ctr m cols := by
  unfold minorAt centeredAt columnCenter rTotal wTotal
  rw [←h1,←h2,centered_exponential_determinant hL exp he ell lam ctr m cols two hnat]
  simp only [nat_total_cast]

set_option maxHeartbeats 1500000 in
theorem same_centered_minor_norm_lower {K L R S : Nat}
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*L)→ Fin R×Fin S) (ci : Function.Injective cols)
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : (q:Int)%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (hU : norm q U=1) (nz : minorAt hL q s U m cols x≠ 0)
    (ell1 ell2 ell3 lam1 lam2 lam3 C : F)
    (exp : F→ F) (he : ExpLaws exp) (mag : F→ E) (hm : Magnitude mag)
    (two : (2:F)≠ 0) (hnat : Function.Injective fun t : Nat=>(t:F))
    (l1 : exp ((m:F)*ell1-lam1)=alphaOne q U x)
    (l2 : exp ((m:F)*ell2-lam2)=alphaOne q U y)
    (l3 : exp ((m:F)*ell3-lam3)=alphaOne q U z)
    (t1 : exp ell1=alphaTwo q s x)
    (t2 : exp ell2=alphaTwo q s y)
    (t3 : exp ell3=alphaTwo q s z) :
    ∃ D : Nat,b*D< a*(K*L)*L*S ∧
      1≤ (q:E)^(2*D)*(mag (centeredAt hL exp ell1 lam1 C m cols)*
        mag (centeredAt hL exp ell2 lam2 C m cols)*
        mag (centeredAt hL exp ell3 lam3 C m cols)) := by
  obtain ⟨D,cap,yne,zne,lower⟩ := same_minor_magnitude_lower hK hL hR hS q s U m cols ci a b
    ha hb shape x y z hci hq0 hq hs hx hy hz hs1 hs2 hs3 nz mag hm
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Lean.Grind.Ring.intCast_natCast] using hs3
  have v1 := norm_alpha_one_values q U x y z hU hs1 hs2 hs3I
  have hqI : ((q:Int):F)≠ 0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hq0
  have v2 := norm_alpha_two_values q s x y z hs hs1 hs2 hs3I hqI
  have mul1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1 := by
    rwa [l1,l2,l3]
  have mul2 : exp ell1*exp ell2*exp ell3=1 := by rwa [t1,t2,t3]
  have m1 := same_minor_exact_center_prefactor hL q s U m cols x ell1 lam1 C exp he two hnat l1 t1
  have m2 := same_minor_exact_center_prefactor hL q s U m cols y ell2 lam2 C exp he two hnat l2 t2
  have m3 := same_minor_exact_center_prefactor hL q s U m cols z ell3 lam3 C exp he two hnat l3 t3
  have unit := triple_center_factors_mag_one L m (rTotal cols) (wTotal cols) hL two
    ell1 ell2 ell3 lam1 lam2 lam3 exp he mul1 mul2 mag hm
  have result := centered_norm_product _ _ _ _ _ _ _ _ _ mag hm m1 m2 m3 unit
  rw [result] at lower
  exact ⟨D,cap,lower⟩

end CubicClosedNormLink

namespace CubicDiscreteLogBounds

open Lean.Grind Std
local instance cubicBoundNatCast53 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
structure LogLaws (log : E→ E) : Prop where
  one : log 1=0
  multiply : ∀ x y,0< x→ 0< y→ log (x*y)=log x+log y
  monotone : ∀ x y,0< x→ x≤ y→ log x≤ log y
  sub_one_upper : ∀ x,0< x→ log x≤ x-1

set_option maxHeartbeats 1500000 in
theorem log_inverse (log : E→ E) (h : LogLaws log) (x : E) (x0 : 0< x) :
    log x⁻¹= -(log x) := by
  have c := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have s := h.multiply x x⁻¹ x0 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr x0)
  rw [c,h.one] at s
  grind only

set_option maxHeartbeats 1500000 in
theorem log_quotient (log : E→ E) (h : LogLaws log) (x y : E) (x0 : 0< x) (y0 : 0< y) :
    log (x*y⁻¹)=log x-log y := by
  rw [h.multiply x y⁻¹ x0 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr y0),log_inverse log h y y0]
  grind only

set_option maxHeartbeats 1500000 in
theorem log_line_upper (log : E→ E) (h : LogLaws log) (x y : E) (x0 : 0< x) (y0 : 0< y) :
    log x≤ log y+(x-y)*y⁻¹ := by
  have t := h.sub_one_upper (x*y⁻¹)
    (Lean.Grind.OrderedRing.mul_pos x0 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr y0))
  rw [log_quotient log h x y x0 y0] at t
  have cy := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  grind only

set_option maxHeartbeats 1500000 in
theorem log_ratio_upper_from_one (log : E→ E) (h : LogLaws log)
    (x y : E) (y0 : 0< y) (yx : y≤ x) (logy : 1≤ log y) :
    log x≤ (x*y⁻¹)*log y := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cy := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have kpos := Lean.Grind.OrderedRing.mul_nonneg (by grind only : 0≤ x-y)
    (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr y0))
  have e := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left logy kpos
  rw [Lean.Grind.Semiring.mul_one] at e
  have v := OrderedAdd.add_le_add (IsPreorder.le_refl (log y)) e
  have w : log y+(x-y)*y⁻¹*log y=(x*y⁻¹)*log y := by
    clear t e v kpos h
    grind only
  rw [w] at v
  exact IsPreorder.le_trans _ _ _ t v

set_option maxHeartbeats 1500000 in
theorem log_ratio_monotone_tail (log : E→ E) (h : LogLaws log) (x y : E)
    (y0 : 0< y) (yx : y≤ x) (logy : 1≤ log y) :
    log x*x⁻¹≤ log y*y⁻¹ := by
  have x0 := Preorder.lt_of_lt_of_le y0 yx
  have t := log_ratio_upper_from_one log h x y y0 yx logy
  have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right t
    (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr x0))
  have cx := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have e : x*y⁻¹*log y*x⁻¹=log y*y⁻¹ := by
    calc
      x*y⁻¹*log y*x⁻¹ = (x*x⁻¹)*(log y*y⁻¹) := by grind only
      _ = _ := by rw [cx,Lean.Grind.Semiring.one_mul]
  rwa [e] at b

set_option maxHeartbeats 1500000 in
theorem two_log_upper_from_anchor (log : E→ E) (h : LogLaws log) (x y : E)
    (y2 : 2< y) (yx : y≤ x) (base : 2*log y< y) :
    2*log x< x := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have htwo : (0:E)< 2 := by grind only
  have y0 : 0< y := Preorder.lt_trans htwo y2
  have x0 : 0< x := Preorder.lt_of_lt_of_le y0 yx
  have t := log_line_upper log h x y x0 y0
  have cv := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt y0)
  have e := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right y2 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr y0)
  rw [cv] at e
  have e2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt e) (by grind only : 0≤ x-y)
  grind only

set_option maxHeartbeats 1500000 in
theorem log_positive_perturbation_lower (log : E→ E) (h : LogLaws log) (x : E) (x0 : 0≤ x) :
    x*(1+x)⁻¹≤ log (1+x) := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have a : 0< (1:E)+x := by grind only
  have t := h.sub_one_upper ((1+x)⁻¹) (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr a)
  rw [log_inverse log h (1+x) a] at t
  have c := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt a)
  grind only

set_option maxHeartbeats 1500000 in
def potential (log : E→ E) (x : E) : E :=
  ((2:E)⁻¹*x*x)*log x-(4:E)⁻¹*x*x

set_option maxHeartbeats 1500000 in
theorem potential_increment_sharp (log : E→ E) (h : LogLaws log) (x : E) (x1 : 1≤ x) :
    potential log (x+1)-potential log x≤ (x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have x0 :0< x := Preorder.lt_of_lt_of_le one x1
  have y0 : 0< x+1 := by grind only
  have y1 : (1:E)≤ x+1 := by grind only
  have two0 : (0:E)< 2 := by grind only
  have four0 : (0:E)< 4 := by grind only
  have ti := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have fi := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt four0)
  have xi := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have eq : potential log (x+1)-potential log x=
      (x+((2:E)⁻¹))*log (x+1)+
      (((2:E)⁻¹*x*x)*(log (x+1)-log x))-
      ((2*x+1)*(4:E)⁻¹) := by unfold potential; grind only
  rw [eq]
  have lelog := log_line_upper log h (x+1) x y0 x0
  have d : log (x+1)-log x≤ x⁻¹ := by grind only
  have nn : 0≤ (2:E)⁻¹*x*x := Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr two0)) (Preorder.le_of_lt x0))
    (Preorder.le_of_lt x0)
  have bound := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left d nn
  have hA := OrderedAdd.add_le_add (IsPreorder.le_refl ((x+((2:E)⁻¹))*log (x+1))) bound
  have hB := OrderedAdd.add_le_add hA (IsPreorder.le_refl (-((2*x+1)*(4:E)⁻¹)))
  have hD : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) =
      (x+(2:E)⁻¹)*log (x+1)-(4:E)⁻¹ := by grind only
  have hB' : (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*(log (x+1)-log x)-((2*x+1)*(4:E)⁻¹) ≤
      (x+(2:E)⁻¹)*log (x+1)+(2:E)⁻¹*x*x*x⁻¹-((2*x+1)*(4:E)⁻¹) := by
    simpa only [Lean.Grind.Ring.sub_eq_add_neg] using hB
  rwa [hD] at hB'

set_option maxHeartbeats 1500000 in
theorem potential_increment_le (log : E→ E) (h : LogLaws log) (x : E) (x1 : 1≤ x) :
    potential log (x+1)-potential log x≤ (x+1)*log (x+1) := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have y1 : (1:E)≤ x+1 := by grind only
  have ly := h.monotone 1 (x+1) one y1
  rw [h.one] at ly
  have two0 : (0:E)< 2 := by grind only
  have four0 : (0:E)< 4 := by grind only
  have ti := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two0)
  have invfour : (0:E)≤ (4:E)⁻¹ := Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr four0)
  have half : (2:E)⁻¹≤ 1 := by
    apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_left two0).mp
    rw [ti,Lean.Grind.Semiring.mul_one]
    grind only
  have z := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (show x+(2:E)⁻¹≤ x+1 by grind only) ly
  have t := potential_increment_sharp log h x x1
  grind only

end CubicDiscreteLogBounds

namespace CubicLogFactorial
open Lean.Grind Std CubicDiscreteLogBounds
local instance cubicBoundNatCast54 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
def nsum (f : Nat→ E) (n : Nat) : E := ((List.range n).map f).sum

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem sum_append (xs ys : List E) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp only [List.nil_append,List.sum_nil]; grind only
  | cons x xs ih =>
    simp only [List.cons_append,List.sum_cons,ih]
    grind only

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem nsum_zero (f : Nat→ E) : nsum f 0=0 := rfl

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem nsum_succ (f : Nat→ E) (n : Nat) : nsum f (n+1)=nsum f n+f n := by
  unfold nsum
  simp only [List.range_succ,List.map_append,sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Lean.Grind.Semiring.add_zero]

set_option maxHeartbeats 1500000 in
theorem cast_one_le (n : Nat) (hn : 1≤ n) : (1:E)≤ (n:E) := by
  simpa only [Lean.Grind.Semiring.natCast_one] using Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R:=E) 1 n hn

set_option maxHeartbeats 1500000 in
theorem potential_prefix (log : E→ E) (h : LogLaws log) (n : Nat) (hn : 0< n) :
    potential log (n:E)+(4:E)⁻¹≤ nsum (fun j=>(j:E)*log (j:E)) (n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases n0 : n=0
    · subst n
      rw [nsum_succ,nsum_succ,nsum_zero]
      simp only [Nat.zero_add,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.natCast_one,h.one,potential,
        Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_zero]
      grind only
    · have npos : 0< n := by omega
      have x1 := cast_one_le (E:=E) n (by omega)
      have v := potential_increment_le log h (n:E) x1
      have ih' := ih npos
      rw [nsum_succ]
      change potential log (((n+1):Nat):E)+(4:E)⁻¹ ≤
        nsum (fun j => (j:E)*log (j:E)) (n+1) + (((n+1):Nat):E)*log (((n+1):Nat):E)
      simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one]
      grind only

set_option maxHeartbeats 1500000 in
theorem potential_sharp_prefix (log : E→ E) (h : LogLaws log) (n : Nat) (hn : 0< n) :
    potential log (((n+1:Nat):E))+(4:E)⁻¹-((n:E)+(2:E)⁻¹)*log (((n+1:Nat):E))≤
      nsum (fun j=>(j:E)*log (j:E)) (n+1) := by
  have prev := potential_prefix log h n hn
  have step := potential_increment_sharp log h (n:E) (cast_one_le n (by omega))
  simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one]
  have four : (0:E)< 4 := by have t := Lean.Grind.OrderedRing.zero_lt_one (R:=E); grind only
  have f := Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr four)
  grind only

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem pow_pos_explicit (x : E) (h : 0< x) (n : Nat) : 0< x^n := by
  induction n with
  | zero => simpa only [Lean.Grind.Semiring.pow_zero] using Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ]
    exact Lean.Grind.OrderedRing.mul_pos ih h

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem log_pow (log : E→ E) (h : LogLaws log) (x : E) (hx : 0< x) (n : Nat) :
    log (x^n)=(n:E)*log x := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,h.one,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul]
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,h.multiply _ _ (pow_pos_explicit x hx n) hx,ih]
    simp only [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.one_mul]

set_option maxHeartbeats 1500000 in
def fac : Nat→ Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

set_option maxHeartbeats 1500000 in
theorem fac_pos (n : Nat) : 0< fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

set_option maxHeartbeats 1500000 in
structure ExpTermLaw (log exp : E→ E) : Prop where
  exp_pos : ∀ x,0< exp x
  log_exp : ∀ x,log (exp x)=x
  term_le : ∀ x,0≤ x→∀ j : Nat,x^j*((fac j:E)⁻¹)≤ exp x

set_option maxHeartbeats 1500000 in
theorem log_fac_term (log exp : E→ E) (h : LogLaws log) (he : ExpTermLaw log exp) (n : Nat) :
    (n:E)*log (n:E)-(n:E)≤ log (fac n:E) := by
  by_cases e : n=0
  · subst n
    simp only [fac,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.natCast_one,h.one,Lean.Grind.Semiring.zero_mul]
    grind only
  · have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
    have xn := cast_one_le (E:=E) n (by omega)
    have yn := cast_one_le (E:=E) (fac n) (fac_pos n)
    have xp := Preorder.lt_of_lt_of_le one xn
    have yp := Preorder.lt_of_lt_of_le one yn
    have pp := pow_pos_explicit (n:E) xp n
    have trm := he.term_le (n:E) (Preorder.le_of_lt xp) n
    have lp := h.monotone _ _ (Lean.Grind.OrderedRing.mul_pos pp (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr yp)) trm
    rw [log_quotient log h _ _ pp yp,he.log_exp,log_pow log h _ xp n] at lp
    grind only

omit [Std.LawfulOrderLT E] in
set_option maxHeartbeats 1500000 in
theorem nsum_mono (u v : Nat→ E) (n : Nat) (h : ∀ i,i< n→ u i≤ v i) :
    nsum u n≤ nsum v n := by
  induction n with
  | zero => exact IsPreorder.le_refl _
  | succ n ih =>
    rw [nsum_succ,nsum_succ]
    exact OrderedAdd.add_le_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem nsum_sub (u v : Nat→ E) (n : Nat) :
    nsum (fun j=>u j-v j) n=nsum u n-nsum v n := by
  induction n with
  | zero => simp only [nsum_zero]; grind only
  | succ n ih => rw [nsum_succ,nsum_succ,nsum_succ,ih]; grind only

set_option maxHeartbeats 1500000 in
theorem twice_degree_sum (n : Nat) : (2:E)*nsum (fun j=>(j:E)) n=(n:E)*((n:E)-1) := by
  induction n with
  | zero => simp only [nsum_zero]; grind only
  | succ n ih => rw [nsum_succ]; simp only [Lean.Grind.Semiring.natCast_succ]; grind only

set_option maxHeartbeats 1500000 in
theorem factorial_prefix_normalized (log exp : E→ E) (h : LogLaws log)
    (he : ExpTermLaw log exp) (n : Nat) (hn : 0< n) :
    log (((n+1:Nat):E))-3*(2:E)⁻¹-(log (((n+1:Nat):E))+(2:E)⁻¹)*(((n+1:Nat):E)⁻¹) ≤
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((((n+1:Nat):E)*(n:E))⁻¹) := by
  let x : E := ((n+1:Nat):E)
  let y : E := (n:E)
  change log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹ ≤
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*y)⁻¹)
  have xy : x=y+1 := by simp only [x,y,Lean.Grind.Semiring.natCast_succ]
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)< 2 := by grind only
  have four : (0:E)< 4 := by grind only
  have y0 : 0< y := Preorder.lt_of_lt_of_le one (cast_one_le n hn)
  have x0 : 0< x := by grind only
  have hprod := Lean.Grind.OrderedRing.mul_pos x0 y0
  have inv2 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have inv4 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt four)
  have invx := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt x0)
  have a := potential_sharp_prefix log h n hn
  change potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x≤
    nsum (fun j=>(j:E)*log (j:E)) (n+1) at a
  have b := twice_degree_sum (E:=E) (n+1)
  change (2:E)*nsum (fun j=>(j:E)) (n+1)=x*(x-1) at b
  have c := nsum_mono (fun j => (j:E)*log (j:E)-(j:E)) (fun j=>log (fac j:E)) (n+1)
    (fun j _ => log_fac_term log exp h he j)
  rw [nsum_sub] at c
  have z : potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x-
    nsum (fun j=>(j:E)) (n+1) ≤ nsum (fun j=>log (fac j:E)) (n+1) := by grind only
  have w := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left z (Preorder.le_of_lt two)
  have ident : (2:E)*(potential log x+(4:E)⁻¹-(y+(2:E)⁻¹)*log x-
    nsum (fun j=>(j:E)) (n+1)) = (log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹)*(x*y) := by
    unfold potential
    clear a c z w h he hprod y0 x0 one two four
    grind only
  rw [ident] at w
  exact (Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hprod).mpr w

set_option maxHeartbeats 1500000 in
theorem inv_le_inv (x y : E) (y0 : 0< y) (yx : y≤ x) : x⁻¹≤ y⁻¹ := by
  have xpos := Preorder.lt_of_lt_of_le y0 yx
  have mul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left yx
    (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr xpos))
  rw [Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt xpos)] at mul
  simpa only [Lean.Grind.Semiring.one_mul] using (Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le (x⁻¹) 1 y0).mpr mul

set_option maxHeartbeats 1500000 in
theorem log_plus_inv_tail (log : E→ E) (h : LogLaws log) (x y c : E)
    (y0 : 0< y) (yx : y≤ x) (logy : 1≤ log y) (c0 : 0≤ c) :
    (log x+c)*x⁻¹≤ (log y+c)*y⁻¹ := by
  rw [Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.right_distrib]
  exact OrderedAdd.add_le_add (log_ratio_monotone_tail log h x y y0 yx logy)
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (inv_le_inv x y y0 yx) c0)

set_option maxHeartbeats 1500000 in
theorem log_ge_one_of_four (log : E→ E) (h : LogLaws log) (x : E) (hx : (4:E)≤ x) :
    1≤ log x := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)< 2 := by grind only
  have four : (0:E)< 4 := by grind only
  have inv2 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have a := log_positive_perturbation_lower log h (1:E) (Preorder.le_of_lt one)
  have b := h.multiply (2:E) 2 two two
  have b' : (2:E)*2=4 := by grind only
  rw [b'] at b
  have c := h.monotone (4:E) x four hx
  have a' : (1:E)+(1:E)=2 := by grind only
  rw [a',Lean.Grind.Semiring.one_mul] at a
  grind only

set_option maxHeartbeats 1500000 in
theorem factorial_correction_750 (log exp : E→ E) (h : LogLaws log)
    (he : ExpTermLaw log exp) (n : Nat) (hn : 11100≤ n+1)
    (endlog : log (11100:E)< 47*(5:E)⁻¹) :
    log (((n+1:Nat):E))-1501*(1000:E)⁻¹ <
      (2*nsum (fun j=>log (fac j:E)) (n+1))*((((n+1:Nat):E)*(n:E))⁻¹) := by
  let x : E := ((n+1:Nat):E)
  change log x-1501*(1000:E)⁻¹ <
        (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*(n:E))⁻¹)
  have stem := factorial_prefix_normalized log exp h he n (by omega)
  change log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹≤
        (2*nsum (fun j=>log (fac j:E)) (n+1))*((x*(n:E))⁻¹) at stem
  have yx : (11100:E)≤ x := by
    simpa only [Lean.Grind.Semiring.natCast_eq_ofNat,x] using Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R:=E) 11100 (n+1) hn
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have two : (0:E)< 2 := by grind only
  have five : (0:E)< 5 := by grind only
  have thousand : (0:E)< 1000 := by grind only
  have y0 : (0:E)< 11100 := by grind only
  have four : (4:E)≤ 11100 := by grind only
  have ly := log_ge_one_of_four log h 11100 four
  have half : (0:E)≤ (2:E)⁻¹ := Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr two)
  have t := log_plus_inv_tail log h x 11100 ((2:E)⁻¹) y0 yx ly half
  have i2 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have i5 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt five)
  have i1000 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt thousand)
  have eps : (log (11100:E)+(2:E)⁻¹)*(11100:E)⁻¹< (1000:E)⁻¹ := by
    apply (Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ y0).mpr
    have ar : (47:E)*(5:E)⁻¹+(2:E)⁻¹< (1000:E)⁻¹*11100 := by grind only
    grind only
  have combine := Preorder.lt_of_le_of_lt t eps
  have s : log x-1501*(1000:E)⁻¹ <
    log x-3*(2:E)⁻¹-(log x+(2:E)⁻¹)*x⁻¹ := by grind only
  exact Preorder.lt_of_lt_of_le s stem

end CubicLogFactorial

namespace CubicRootAndPowerBounds
open Lean.Grind Std CubicLogFactorial CubicDiscreteLogBounds
local instance cubicBoundNatCast55 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
theorem cube_increasing (x y : E) (hx : 0≤ x) (hy : 0< y) (lt : x< y) : x^3< y^3 := by
  have u := Lean.Grind.OrderedRing.mul_nonneg hx hx
  have v := Lean.Grind.OrderedRing.mul_nonneg hx (Preorder.le_of_lt hy)
  have w := Lean.Grind.OrderedRing.mul_pos hy hy
  have pos : 0< y*y+y*x+x*x := by grind only
  have d : 0< y-x := by grind only
  have h := Lean.Grind.OrderedRing.mul_pos d pos
  simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  grind only

set_option maxHeartbeats 1500000 in
theorem lt_of_cube_lt (x y : E) (_hx : 0≤ x) (hy : 0≤ y) (lt : x^3< y^3) : x< y := by
  rcases LinearOrder.trichotomy x y with l|e|g
  · exact l
  · rw [e] at lt
    exact False.elim (Preorder.lt_irrefl _ lt)
  · have p := cube_increasing y x hy (Preorder.lt_of_le_of_lt hy g) g
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans p lt))

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
set_option maxHeartbeats 1500000 in
theorem cube_pow (t : E) (n : Nat) : (t^3)^n=(t^n)^3 := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_pow]
  | succ n ih =>
    calc
      _ = (t^3)^n*t^3 := Lean.Grind.Semiring.pow_succ _ _
      _ = (t^n)^3*t^3 := by rw [ih]
      _ = (t^n*t)^3 := (Lean.Grind.CommSemiring.mul_pow (t^n) t 3).symm
      _ = _ := by rw [Lean.Grind.Semiring.pow_succ t n]

set_option maxHeartbeats 1500000 in
theorem cubic_p_window (p q t : E) (m : Nat) (tp : 0< t) (qp : 1< q) (pq : q< p)
    (qt : q=t^3) (eqn : p^3-p=q^m-q) : t^m< p ∧ p< t^m+1 := by
  have tPow := pow_pos_explicit t tp m
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have p1 := Preorder.lt_trans qp pq
  have p0 := Preorder.lt_trans one p1
  have pe : p^3=(t^m)^3+(p-q) := by rw [qt,cube_pow] at eqn; grind only
  have lower : (t^m)^3< p^3 := by grind only
  have hLower := lt_of_cube_lt (t^m) p (Preorder.le_of_lt tPow) (Preorder.le_of_lt p0) lower
  have d1 : 0< p-1 := by grind only
  have d2 : 0< 3*p-1 := by grind only
  have pcalc := Lean.Grind.OrderedRing.mul_pos d1 d2
  have q0 := Preorder.lt_trans one qp
  have upper : (p-1)^3< (t^m)^3 := by
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at pe ⊢
    grind only
  have hUpper := lt_of_cube_lt (p-1) (t^m) (Preorder.le_of_lt d1) (Preorder.le_of_lt tPow) upper
  exact ⟨hLower,by grind only⟩

set_option maxHeartbeats 1500000 in
theorem cubic_u_window (t u : E) (tp : 0< t) (up : 0< u) (e : u^3-u=t^3) :
    t< u ∧ u< t+(3*t)⁻¹ := by
  have lower : t^3< u^3 := by grind only
  have lt := lt_of_cube_lt t u (Preorder.le_of_lt tp) (Preorder.le_of_lt up) lower
  have d : 0< u-t := by grind only
  have h := Lean.Grind.OrderedRing.mul_pos d (Lean.Grind.OrderedRing.mul_pos d d)
  have three : (0:E)< 3 := by have o := Lean.Grind.OrderedRing.zero_lt_one (R:=E); grind only
  have pos := Lean.Grind.OrderedRing.mul_pos three tp
  have ht : (u-t)*(3*t)< 1 := by
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at e
    have c : (u-t)*(3*t)*u< u := by grind only
    exact (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right up).mp
      (by simpa only [Lean.Grind.Semiring.one_mul] using c)
  have hh := (Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt (u-t) 1 pos).mpr ht
  rw [Lean.Grind.Semiring.one_mul] at hh
  exact ⟨lt,by grind only⟩

set_option maxHeartbeats 1500000 in
theorem root_modulus_window (t u v : E) (t1 : 1< t) (tu : t< u) (v0 : 0≤ v)
    (hv : v=u∨ v*v=u*u-1) : t-t⁻¹< v ∧ v≤ u := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have tp := Preorder.lt_trans one t1
  have up := Preorder.lt_trans tp tu
  have inv := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  have it := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr tp
  have tt := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right t1 tp
  have small : t⁻¹< 1 := by
    have c := (Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul 1 1 tp).mpr
      (by simpa only [Lean.Grind.Semiring.one_mul] using t1)
    simpa only [Lean.Grind.Semiring.one_mul] using c
  have tsub : 0< t-t⁻¹ := by grind only
  have u2 : t*t< u*u := by
    have a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left tu tp
    have b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right tu up
    exact Preorder.lt_trans a b
  rcases hv with rfl|eq
  · exact ⟨by grind only,IsPreorder.le_refl _⟩
  · have cut : (t-t⁻¹)*(t-t⁻¹)< v*v := by
      have v := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right small it
      grind only
    have lo : t-t⁻¹< v := by
      by_cases hv : t-t⁻¹< v
      · exact hv
      · have h : v≤ t-t⁻¹ := by grind only
        have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h v0
        have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt tsub)
        exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le cut (IsPreorder.le_trans _ _ _ a b)))
    have hi : v≤ u := by
      by_cases hv : v≤ u
      · exact hv
      · have h : u< v := by grind only
        have a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h up
        have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt h) v0
        have c := Preorder.lt_of_lt_of_le a b
        grind only
    exact ⟨lo,hi⟩

set_option maxHeartbeats 1500000 in
theorem real_correction_bound (log : E→ E) (h : LogLaws log) (p q t : E) (m : Nat)
    (_t1 : 1< t) (_pt : t^m< p) (pt' : p< t^m+1) (tpow : 1< t^m)
    (tlarge : (2:E)< t*t^m) (qp : 0< q) (pq : q< p) (eqn : p^3-p=(t^m)^3-q) :
    0≤ log (p^3*((t^m)^3)⁻¹) ∧ log (p^3*((t^m)^3)⁻¹)< t*(t^m)⁻¹ := by
  let P := t^m
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have P0 : 0< P := Preorder.lt_trans one tpow
  have P3 := pow_pos_explicit P P0 3
  have i := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt P3)
  have ip := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt P0)
  have zpos := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr P3
  have an : 0< (p-q)*((P^3)⁻¹) := Lean.Grind.OrderedRing.mul_pos (by grind only) zpos
  have rel : p^3*((P^3)⁻¹)=1+(p-q)*((P^3)⁻¹) := by
    have e : p^3=P^3+(p-q) := by change p^3-p=P^3-q at eqn; grind only
    rw [e,Lean.Grind.Semiring.right_distrib,i]
  have low : (1:E)< p^3*((P^3)⁻¹) := by rw [rel]; grind only
  have a := h.monotone _ _ one (Preorder.le_of_lt low)
  rw [h.one] at a
  have b := h.sub_one_upper _ (Preorder.lt_trans one low)
  rw [rel] at b
  have pB : p-q< 2*P := by
    change p< P+1 at pt'
    change 1< P at tpow
    grind only
  have cc := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right pB zpos
  have d : 2*P*((P^3)⁻¹)< t*P⁻¹ := by
    apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right P3).mp
    have ll : 2*P*((P^3)⁻¹)*(P^3)=2*P := by
      rw [Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt P3),Lean.Grind.Semiring.mul_one]
    have jl : t*P⁻¹*(P^3)=(t*P)*P := by
      simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      grind only
    rw [ll,jl]
    exact Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right tlarge P0
  have b' : log (1+(p-q)*((P^3)⁻¹))≤ (p-q)*((P^3)⁻¹) := by grind only
  rw [←rel] at b'
  exact ⟨a,Preorder.lt_trans (Preorder.lt_of_le_of_lt b' cc) d⟩

end CubicRootAndPowerBounds

namespace CubicScalarEmbedding
open Lean.Grind CubicOrderCore
local instance cubicBoundNatCast56 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast57 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
variable {E F : Type} [Lean.Grind.Field E] [Lean.Grind.Field F]
set_option maxHeartbeats 1500000 in
structure Embedding (φ : E→ F) : Prop where
  inj : Function.Injective φ
  zero : φ 0=0
  one : φ 1=1
  add : ∀ a b,φ (a+b)=φ a+φ b
  mul : ∀ a b,φ (a*b)=φ a*φ b
  sub : ∀ a b,φ (a-b)=φ a-φ b
  nat : ∀ n : Nat,φ (n:E)=(n:F)
  int : ∀ n : Int,φ (n:E)=(n:F)

set_option maxHeartbeats 1500000 in
theorem map_evalInt (φ : E→ F) (hf : Embedding φ) (C : C) (x : E) :
    φ (evalInt C x)=evalInt C (φ x) := by
  simp only [evalInt,evalAt,hf.add,hf.mul,hf.int]

end CubicScalarEmbedding

namespace CubicScalarEmbedding
open Lean.Grind
local instance cubicBoundNatCast58 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {E F : Type} [Lean.Grind.Field E] [Lean.Grind.Field F]
set_option maxHeartbeats 1500000 in
theorem map_inverse (φ : E→ F) (hf : Embedding φ) (x : E) : φ x⁻¹=(φ x)⁻¹ := by
  by_cases x0 : x=0
  · rw [x0,Lean.Grind.Field.inv_zero,hf.zero,Lean.Grind.Field.inv_zero]
  · have b : φ x≠ 0 := fun e=>x0 (hf.inj (e.trans hf.zero.symm))
    have e := congrArg φ (Lean.Grind.Field.mul_inv_cancel x0)
    rw [hf.mul,hf.one] at e
    have p := Lean.Grind.Field.mul_inv_cancel b
    grind only

set_option maxHeartbeats 1500000 in
theorem map_neg (φ : E→ F) (hf : Embedding φ) (x : E) : φ (-x)= -(φ x) := by
  have e : -x=0-x := by grind only
  rw [e,hf.sub,hf.zero]
  grind only

end CubicScalarEmbedding

namespace CubicSpecificRoots
open Lean.Grind Std CubicOrderCore
local instance cubicBoundNatCast59 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {F : Type} [Lean.Grind.Field F]
set_option maxHeartbeats 1500000 in
def upperRoot (u v I : F) : F := (u+I*v)*(2:F)⁻¹
set_option maxHeartbeats 1500000 in
def lowerRoot (u v I : F) : F := (u-I*v)*(2:F)⁻¹

set_option maxHeartbeats 1500000 in
theorem split_pair (u v I : F) (two : (2:F)≠ 0) (hI : I*I= -1) (hv : v*v=3*u*u-4) :
    upperRoot u v I+lowerRoot u v I=u ∧ upperRoot u v I*lowerRoot u v I=u*u-1 := by
  have I2 := Lean.Grind.Field.mul_inv_cancel two
  constructor
  · unfold upperRoot lowerRoot
    grind only
  · unfold upperRoot lowerRoot
    have inv4 : (4:F)*((2:F)⁻¹*(2:F)⁻¹)=1 := by grind only
    grind only

set_option maxHeartbeats 1500000 in
theorem vieta_implies_root (q x y z : F) (h1 : x+y+z=0)
    (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -q) :
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  have e (t : F) : (t-x)*(t-y)*(t-z)=t*t*t-t+q := by grind only
  constructor
  · have h := e x
    have d : x-x=0 := by grind only
    rw [d,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul] at h
    exact h.symm
  · constructor
    · have h := e y
      have d : y-y=0 := by grind only
      rw [d,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul] at h
      exact h.symm
    · have h := e z
      have d : z-z=0 := by grind only
      rw [d,Lean.Grind.Semiring.mul_zero] at h
      exact h.symm

set_option maxHeartbeats 1500000 in
theorem actual_cubic_split (q u v I : F)
    (two : (2:F)≠ 0) (hI : I*I= -1) (hC : u*u*u-u=q) (hv : v*v=3*u*u-4) :
    let x := -u
    let y := upperRoot u v I
    let z := lowerRoot u v I
    x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -q ∧
    x*x*x-x+q=0 ∧ y*y*y-y+q=0 ∧ z*z*z-z+q=0 := by
  obtain ⟨s,p⟩ := split_pair u v I two hI hv
  obtain ⟨a,b,c⟩ := explicit_cubic_symmetric q u _ _ hC s p
  exact ⟨a,b,c,vieta_implies_root q _ _ _ a b c⟩

end CubicSpecificRoots

namespace CubicCardano750
open Lean.Grind Std CubicLogFactorial CubicRootAndPowerBounds
local instance cubicBoundNatCast60 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
structure RealRadicals : Prop where
  sqrt : ∀ x : E,0≤ x→∃ a : E,0≤ a∧ a*a=x
  cbrt : ∀ x : E,0≤ x→∃ a : E,0≤ a∧ a*a*a=x

set_option maxHeartbeats 1500000 in
theorem cardano_positive (rad : RealRadicals (E:=E)) (q : E) (q1 : 1≤ q) :
    ∃ u : E,0< u∧ u*u*u-u=q := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have Q0 := Preorder.lt_of_lt_of_le one q1
  have two : (0:E)< 2 := by grind only
  have three : (0:E)< 3 := by grind only
  have d27 : (0:E)< 27 := by grind only
  have p2 := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr two
  have i2 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt two)
  have i27 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt d27)
  have q2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right q1 (Preorder.le_of_lt Q0)
  rw [Lean.Grind.Semiring.one_mul] at q2
  let D : E := q*q-4*(27:E)⁻¹
  have D0 : 0< D := by unfold D; grind only
  obtain ⟨d,d0,de⟩ := rad.sqrt D (Preorder.le_of_lt D0)
  let A := (q+d)*(2:E)⁻¹
  let B := (q-d)*(2:E)⁻¹
  have ap : 0< A := by unfold A; exact Lean.Grind.OrderedRing.mul_pos (by grind only) p2
  obtain ⟨a,a0,ae⟩ := rad.cbrt A (Preorder.le_of_lt ap)
  have aPos : 0< a := by
    by_cases z : a=0
    · rw [z,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul] at ae
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ae] at ap))
    · grind only
  let denominator := 3*a
  let b := denominator⁻¹
  have den0 : 0< denominator := Lean.Grind.OrderedRing.mul_pos three aPos
  have b0 : 0< b := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr den0
  have i := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt den0)
  have i' := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt den0)
  have eqAB : A*B=(27:E)⁻¹ := by unfold A B D at *; grind only
  have denB : (denominator*denominator*denominator)*B=1 := by
    have pp : (denominator*denominator*denominator)*B=(27:E)*(A*B) := by
      unfold denominator
      rw [←ae]
      grind only
    rwa [pp,eqAB] 
  have denb : (denominator*denominator*denominator)*(b*b*b)=1 := by
    calc
      _ = (denominator*b)*(denominator*b)*(denominator*b) := by grind only
      _ = 1 := by
        change (denominator*denominator⁻¹)*(denominator*denominator⁻¹)*(denominator*denominator⁻¹)=1
        simp only [i,Lean.Grind.Semiring.mul_one]
  have bCube : b*b*b=B := by
    have n := Preorder.ne_of_gt (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos den0 den0) den0)
    have p := Lean.Grind.Field.inv_mul_cancel n
    have e := denb.trans denB.symm
    grind only
  have e : (3:E)*a*b=1 := i
  have c : A+B=q := by unfold A B; grind only
  let u := a+b
  have u0 : 0< u := by unfold u; grind only
  refine ⟨u,u0,?_⟩
  have uu : u*u*u-u=a*a*a+b*b*b+(3*a*b-1)*(a+b) := by unfold u; grind only
  rw [uu,ae,bCube,e,c]
  grind only

set_option maxHeartbeats 1500000 in
theorem obtain_positive_scales (rad : RealRadicals (E:=E)) (q : E) (q750 : (750:E)^3≤ q) :
    ∃ t u v : E, (750:E)≤ t ∧ t< u ∧ 0< v ∧ t^3=q ∧ u*u*u-u=q ∧ v*v=3*u*u-4 := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have q1 : (1:E)≤ q := by
    have e : (1:E)≤ (750:E)^3 := by
      simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      grind only
    exact IsPreorder.le_trans _ _ _ e q750
  have q0 := Preorder.lt_of_lt_of_le one q1
  obtain ⟨t,t0,te⟩ := rad.cbrt q (Preorder.le_of_lt q0)
  obtain ⟨u,u0,ue⟩ := cardano_positive rad q q1
  have t3 : t^3=q := by simpa only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] using te
  have th : (750:E)≤ t := by
    by_cases tf : (750:E)≤ t
    · exact tf
    · have e : t< 750 := by grind only
      have s := cube_increasing t 750 t0 (by grind only) e
      rw [t3] at s
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt q750 s))
  have tPos : 0< t := Preorder.lt_of_lt_of_le (by grind only) th
  have eu : u^3-u=t^3 := by simpa only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul,t3] using ue
  have ut := (cubic_u_window t u tPos u0 eu).1
  have u2 : (2:E)< u := Preorder.lt_of_lt_of_le (by grind only) (Preorder.le_of_lt
    (Preorder.lt_of_le_of_lt th ut))
  have big := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right u2 u0
  have V0 : 0< 3*u*u-4 := by grind only
  obtain ⟨v,v0,ve⟩ := rad.sqrt (3*u*u-4) (Preorder.le_of_lt V0)
  have vv : 0< v := by
    by_cases r : v=0
    · rw [r,Lean.Grind.Semiring.zero_mul] at ve
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ve] at V0))
    · grind only
  exact ⟨t,u,v,th,ut,vv,t3,ue,ve⟩

end CubicCardano750

namespace CubicActualConjugates750
open Lean.Grind Std CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude CubicMagnitudeLimit CubicSpecificRoots
  CubicCardano750
local instance cubicBoundNatCast61 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast62 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {E F : Type} [Lean.Grind.Field E] [Lean.Grind.Field F] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

set_option maxHeartbeats 1500000 in
structure ComplexOps (φ : E→ F) (conj : F→ F) (mag : F→ E) (J : F) : Prop where
  iSquare : J*J= -1
  iConj : conj J= -J
  realConj : ∀ x,conj (φ x)=φ x
  conj_add : ∀ a b,conj (a+b)=conj a+conj b
  conj_mul : ∀ a b,conj (a*b)=conj a*conj b
  conj_inv : ∀ a,conj a⁻¹=(conj a)⁻¹
  norm_conj : ∀ a,mag (conj a)=mag a
  multiply_conj : ∀ a,a*conj a=φ (mag a*mag a)
  real_positive_mag : ∀ x,0≤ x→ mag (φ x)=x

set_option maxHeartbeats 1500000 in
theorem cast_two_embedding (φ : E→ F) (hf : Embedding φ) : φ (2:E)=(2:F) := by
  simpa only [Lean.Grind.Semiring.natCast_eq_ofNat] using hf.nat 2

set_option maxHeartbeats 1500000 in
theorem cast_three_embedding (φ : E→ F) (hf : Embedding φ) : φ (3:E)=(3:F) := by
  simpa only [Lean.Grind.Semiring.natCast_eq_ofNat] using hf.nat 3

set_option maxHeartbeats 1500000 in
theorem cast_four_embedding (φ : E→ F) (hf : Embedding φ) : φ (4:E)=(4:F) := by
  simpa only [Lean.Grind.Semiring.natCast_eq_ofNat] using hf.nat 4

set_option maxHeartbeats 1500000 in
theorem complex_two_nonzero (φ : E→ F) (hf : Embedding φ) : (2:F)≠ 0 := by
  intro e
  rw [←cast_two_embedding φ hf,←hf.zero] at e
  have f := hf.inj e
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  grind only

set_option maxHeartbeats 1500000 in
theorem conj_eval_int (φ : E→ F) (hf : Embedding φ) (conj : F→ F) (mag : F→ E) (J : F)
    (cx : ComplexOps φ conj mag J) (A : C) (z : F) :
    conj (evalInt A z)=evalInt A (conj z) := by
  have cast (n : Int) : conj (n:F)=(n:F) := by
    rw [←hf.int n,cx.realConj]
  simp only [evalInt,evalAt,cx.conj_add,cx.conj_mul,cast]

set_option maxHeartbeats 1500000 in
theorem conj_actual_upper (φ : E→ F) (hf : Embedding φ) (conj : F→ F) (mag : F→ E) (J : F)
    (cx : ComplexOps φ conj mag J) (u v : E) :
    conj (upperRoot (φ u) (φ v) J)=lowerRoot (φ u) (φ v) J := by
  have c2 : conj (2:F)=2 := by rw [←cast_two_embedding φ hf,cx.realConj]
  simp only [upperRoot,lowerRoot,cx.conj_mul,cx.conj_add,cx.conj_inv,cx.realConj,cx.iConj,c2]
  grind only

set_option maxHeartbeats 1500000 in
structure CubicRoots (q : Nat) (φ : E→ F) (mag : F→ E) where
  t : E
  u : E
  x : F
  y : F
  z : F
  tmin : (750:E)≤ t
  tl : t< u
  tCube : t^3=(q:E)
  uCubic : u*u*u-u=(q:E)
  anchored : x=φ (-u)
  v1 : x+y+z=0
  v2 : x*y+x*z+y*z= -1
  v3 : x*y*z= -(q:F)
  rx : x*x*x-x+(q:F)=0
  ry : y*y*y-y+(q:F)=0
  rz : z*z*z-z+(q:F)=0
  mag_real_root : mag x=u
  mag_upper2 : mag y*mag y=u*u-1
  mag_lower2 : mag z*mag z=u*u-1
  pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y))

set_option maxHeartbeats 1500000 in
theorem construct_cubic_packet (rad : RealRadicals (E:=E)) (q : Nat) (q750 : (750:E)^3≤ (q:E))
    (φ : E→ F) (hf : Embedding φ) (conj : F→ F) (mag : F→ E) (hm : Magnitude mag) (J : F)
    (cx : ComplexOps φ conj mag J) : Nonempty (CubicRoots q φ mag) := by
  obtain ⟨t,u,v,t750,tu,v0,tEq,uEq,vEq⟩ := obtain_positive_scales rad (q:E) q750
  let x := φ (-u)
  let y := upperRoot (φ u) (φ v) J
  let z := lowerRoot (φ u) (φ v) J
  have hU := congrArg φ uEq
  rw [hf.sub,hf.mul,hf.mul,hf.nat] at hU
  have hV := congrArg φ vEq
  rw [hf.mul,hf.sub,hf.mul,hf.mul,cast_three_embedding φ hf,cast_four_embedding φ hf] at hV
  have r := actual_cubic_split (q:F) (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hU hV
  rw [←map_neg φ hf] at r
  change x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -(q:F) ∧
    x*x*x-x+(q:F)=0 ∧ y*y*y-y+(q:F)=0 ∧ z*z*z-z+(q:F)=0 at r
  obtain ⟨v1,v2,v3,rx,ry,rz⟩ := r
  have u0 : 0< u := by
    have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
    grind only
  have mReal : mag x=u := by
    unfold x
    rw [map_neg φ hf,mag_neg mag hm,cx.real_positive_mag _ (Preorder.le_of_lt u0)]
  have cy : conj y=z := conj_actual_upper φ hf conj mag J cx u v
  have yz : y*z=φ (u*u-1) := by
    rw [hf.sub,hf.mul,hf.one]
    exact (split_pair (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hV).2
  have mY : mag y*mag y=u*u-1 := by
    have p := cx.multiply_conj y
    rw [cy,yz] at p
    exact (hf.inj p).symm
  have mZ : mag z*mag z=u*u-1 := by
    rw [←cy,cx.norm_conj,mY]
  refine ⟨⟨t,u,x,y,z,t750,tu,tEq,uEq,rfl,v1,v2,v3,rx,ry,rz,mReal,mY,mZ,?_⟩⟩
  intro A
  have h : conj (evalInt A y)=evalInt A z := by rw [conj_eval_int φ hf conj mag J cx,cy]
  have p := cx.multiply_conj (evalInt A y)
  rwa [h] at p

end CubicActualConjugates750

end

/- Source module: CubicThresholdConjugates. -/
section
local instance (priority := 2000) cubicBoundOfNat1 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicThresholdConjugates

open Lean.Grind Std CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude CubicMagnitudeLimit
  CubicSpecificRoots CubicCardano750 CubicActualConjugates750 CubicRootAndPowerBounds

local instance cubicBoundNatCast63 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast64 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {E F : Type} [Lean.Grind.Field E] [Lean.Grind.Field F] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem positive_scales_at (rad : RealRadicals (E:=E)) (T q : E)
    (Tmin : (2:E)≤ T) (qlarge : T^3≤ q) :
    ∃ t u v : E, T≤ t ∧ t< u ∧ 0< v ∧ t^3=q ∧ u*u*u-u=q ∧ v*v=3*u*u-4 := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have T0 : 0< T := by grind only
  have T1 : 1< T := by grind only
  have tc : (1:E)< T^3 := by
    simpa only [Lean.Grind.Semiring.one_pow] using cube_increasing (1:E) T (Preorder.le_of_lt one) T0 T1
  have q1 : (1:E)≤ q := Preorder.le_of_lt (Preorder.lt_of_lt_of_le tc qlarge)
  have q0 := Preorder.lt_of_lt_of_le one q1
  obtain ⟨t,t0,te⟩ := rad.cbrt q (Preorder.le_of_lt q0)
  obtain ⟨u,u0,ue⟩ := cardano_positive rad q q1
  have t3 : t^3=q := by simpa only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] using te
  have th : T≤ t := by
    by_cases tf : T≤ t
    · exact tf
    · have e : t< T := by grind only
      have s := cube_increasing t T t0 T0 e
      rw [t3] at s
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_le_of_lt qlarge s))
  have tPos : 0< t := Preorder.lt_of_lt_of_le T0 th
  have eu : u^3-u=t^3 := by simpa only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul,t3] using ue
  have ut := (cubic_u_window t u tPos u0 eu).1
  have u2 : (2:E)< u := Preorder.lt_of_le_of_lt Tmin (Preorder.lt_of_le_of_lt th ut)
  have big := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right u2 u0
  have V0 : 0< 3*u*u-4 := by grind only
  obtain ⟨v,v0,ve⟩ := rad.sqrt (3*u*u-4) (Preorder.le_of_lt V0)
  have vv : 0< v := by
    by_cases r : v=0
    · rw [r,Lean.Grind.Semiring.zero_mul] at ve
      exact False.elim (Preorder.lt_irrefl _ (by rwa [←ve] at V0))
    · grind only
  exact ⟨t,u,v,th,ut,vv,t3,ue,ve⟩

structure ThresholdRoots (T : E) (q : Nat) (φ : E→ F) (mag : F→ E) where
  t : E
  u : E
  x : F
  y : F
  z : F
  tmin : T≤ t
  tl : t< u
  tCube : t^3=(q:E)
  uCubic : u*u*u-u=(q:E)
  anchored : x=φ (-u)
  v1 : x+y+z=0
  v2 : x*y+x*z+y*z= -1
  v3 : x*y*z= -(q:F)
  rx : x*x*x-x+(q:F)=0
  ry : y*y*y-y+(q:F)=0
  rz : z*z*z-z+(q:F)=0
  mag_real_root : mag x=u
  mag_upper2 : mag y*mag y=u*u-1
  mag_lower2 : mag z*mag z=u*u-1
  pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y))

theorem construct_threshold_packet (rad : RealRadicals (E:=E)) (T : E) (Tmin : (2:E)≤ T)
    (q : Nat) (qlarge : T^3≤ (q:E))
    (φ : E→ F) (hf : Embedding φ) (conj : F→ F) (mag : F→ E) (hm : Magnitude mag) (J : F)
    (cx : ComplexOps φ conj mag J) : Nonempty (ThresholdRoots T q φ mag) := by
  obtain ⟨t,u,v,tThresh,tu,v0,tEq,uEq,vEq⟩ := positive_scales_at rad T (q:E) Tmin qlarge
  let x := φ (-u)
  let y := upperRoot (φ u) (φ v) J
  let z := lowerRoot (φ u) (φ v) J
  have hU := congrArg φ uEq
  rw [hf.sub,hf.mul,hf.mul,hf.nat] at hU
  have hV := congrArg φ vEq
  rw [hf.mul,hf.sub,hf.mul,hf.mul,cast_three_embedding φ hf,cast_four_embedding φ hf] at hV
  have r := actual_cubic_split (q:F) (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hU hV
  rw [←map_neg φ hf] at r
  change x+y+z=0 ∧ x*y+x*z+y*z= -1 ∧ x*y*z= -(q:F) ∧
    x*x*x-x+(q:F)=0 ∧ y*y*y-y+(q:F)=0 ∧ z*z*z-z+(q:F)=0 at r
  obtain ⟨v1,v2,v3,rx,ry,rz⟩ := r
  have u0 : 0< u := by
    have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
    grind only
  have mReal : mag x=u := by
    unfold x
    rw [map_neg φ hf,mag_neg mag hm,cx.real_positive_mag _ (Preorder.le_of_lt u0)]
  have cy : conj y=z := conj_actual_upper φ hf conj mag J cx u v
  have yz : y*z=φ (u*u-1) := by
    rw [hf.sub,hf.mul,hf.one]
    exact (split_pair (φ u) (φ v) J (complex_two_nonzero φ hf) cx.iSquare hV).2
  have mY : mag y*mag y=u*u-1 := by
    have p := cx.multiply_conj y
    rw [cy,yz] at p
    exact (hf.inj p).symm
  have mZ : mag z*mag z=u*u-1 := by
    rw [←cy,cx.norm_conj,mY]
  refine ⟨⟨t,u,x,y,z,tThresh,tu,tEq,uEq,rfl,v1,v2,v3,rx,ry,rz,mReal,mY,mZ,?_⟩⟩
  intro A
  have h : conj (evalInt A y)=evalInt A z := by rw [conj_eval_int φ hf conj mag J cx,cy]
  have p := cx.multiply_conj (evalInt A y)
  rwa [h] at p

theorem packet_645 (rad : RealRadicals (E:=E)) (q : Nat) (qlarge : (645:E)^3≤ (q:E))
    (φ : E→ F) (hf : Embedding φ) (conj : F→ F) (mag : F→ E) (hm : Magnitude mag)
    (J : F) (cx : ComplexOps φ conj mag J) : Nonempty (ThresholdRoots (645:E) q φ mag) :=
  construct_threshold_packet rad 645 (by grind only) q qlarge φ hf conj mag hm J cx

end CubicThresholdConjugates
end

/- Source module: Cubic645EndpointNumerics. -/
section

namespace Cubic645DiscreteRow

def finiteSum (n : Nat) (f : Nat→ Int) : Int :=
  ((List.range n).map f).sum

theorem finiteSum_succ (n : Nat) (f : Nat→ Int) :
    finiteSum (n+1) f=finiteSum n f+f n := by
  simp only [finiteSum,List.range_succ,List.map_append,List.sum_append_int,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]

theorem finiteSum_add (a b : Nat) (f : Nat→ Int) :
    finiteSum (a+b) f=finiteSum a f+finiteSum b (fun j=>f (a+j)) := by
  simp only [finiteSum,List.range_add,List.map_append,List.sum_append_int,List.map_map,Function.comp_def]

theorem finiteSum_const (n : Nat) (c : Int) :
    finiteSum n (fun _=>c)=(n:Int)*c := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ,ih,Int.natCast_succ]
    grind only

theorem finiteSum_scale (n : Nat) (f : Nat→ Int) (c : Int) :
    finiteSum n (fun i=>c*f i)=c*finiteSum n f := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun i=>c*f i),finiteSum_succ n f,ih,Int.mul_add]

theorem finiteSum_mono (n : Nat) (f g : Nat→ Int) (h : ∀ j< n, f j≤ g j) :
    finiteSum n f≤ finiteSum n g := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n f,finiteSum_succ n g]
    exact Int.add_le_add (ih (fun j hj=> h j (by omega))) (h n (by omega))

theorem finiteSum_blocks (k w : Nat) (f : Nat→ Int) :
    finiteSum (k*w) f=finiteSum k (fun i=>finiteSum w (fun j=>f (i*w+j))) := by
  induction k with
  | zero => simp [finiteSum]
  | succ k ih =>
    change finiteSum ((k+1)*w) f=finiteSum (k+1) (fun i=>finiteSum w (fun j=>f (i*w+j)))
    rw [Nat.add_mul,Nat.one_mul,finiteSum_add,finiteSum_succ,ih]

theorem finiteSum_shift (k : Nat) (f : Nat→ Int) :
    finiteSum k f+f k=f 0+finiteSum k (fun i=>f (i+1)) := by
  induction k with
  | zero => simp [finiteSum]
  | succ k ih =>
    rw [finiteSum_succ k f,finiteSum_succ k (fun i=>f (i+1))]
    omega

theorem midpoint_domination (k w : Nat) (f : Nat→ Int)
    (anti : ∀ i j, i≤ j → f j≤ f i) :
    (w:Int)*finiteSum k (fun i=>f (i*(2*w))) ≤
      finiteSum (k*w) (fun j=>f (2*j+1)) +
        (w:Int)*(f 0-f (k*(2*w))) := by
  let left := fun i : Nat=>f (i*(2*w))
  let right := fun i : Nat=>f ((i+1)*(2*w))
  let mid := fun j : Nat=>f (2*j+1)
  have per (i : Nat) : (w:Int)*right i≤ finiteSum w (fun j=>mid (i*w+j)) := by
    rw [←finiteSum_const w (right i)]
    apply finiteSum_mono
    intro j hj
    change f ((i+1)*(2*w))≤ f (2*(i*w+j)+1)
    apply anti
    have e : (i+1)*(2*w)=2*(i*w)+2*w := by grind only
    rw [e]
    omega
  have whole := finiteSum_mono k _ _ (fun i _=>per i)
  have lower : (w:Int)*finiteSum k right≤ finiteSum (k*w) mid := by
    rw [←finiteSum_scale,finiteSum_blocks]
    exact whole
  have tt : finiteSum k left+f (k*(2*w))=f 0+finiteSum k right := by
    simpa only [left,right,Nat.zero_mul] using finiteSum_shift k left
  have debt := congrArg (fun x : Int => (w:Int)*x) tt
  simp only [Int.mul_add] at debt
  change (w:Int)*finiteSum k left≤ finiteSum (k*w) mid+(w:Int)*(f 0-f (k*(2*w)))
  rw [Int.mul_sub]
  omega

def lerp (w : Nat) (B : Nat→ Int) (x : Nat) : Int :=
  ((w:Int)-(↑(x%w : Nat):Int))*B (x/w)+(↑(x%w : Nat):Int)*B (x/w+1)

theorem lerp_block (w : Nat) (hw : 0< w) (B : Nat→ Int) (j t : Nat) (ht : t< w) :
    lerp w B (w*j+t)=((w:Int)-(t:Int))*B j+(t:Int)*B (j+1) := by
  unfold lerp
  rw [Nat.mul_add_div hw,Nat.mul_add_mod,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,Nat.add_zero]

private theorem lerp_bounds (w : Nat) (hw : 0< w) (B : Nat→ Int)
    (anti : ∀ a b, a≤ b→ B b≤ B a) (x : Nat) :
    (w:Int)*B (x/w+1)≤ lerp w B x ∧ lerp w B x≤ (w:Int)*B (x/w) := by
  let R : Int := ↑(x%w)
  let H := B (x/w)
  let L := B (x/w+1)
  have u : x%w< w := Nat.mod_lt x hw
  have hL : L≤ H := anti _ _ (by omega)
  have R0 : 0≤ R := by dsimp only [R]; omega
  have Rw : 0≤ (w:Int)-R := by dsimp only [R]; omega
  have u1 := Int.mul_nonneg R0 (show 0≤ H-L by omega)
  have u2 := Int.mul_nonneg Rw (show 0≤ H-L by omega)
  change (w:Int)*L≤ ((w:Int)-R)*H+R*L ∧ ((w:Int)-R)*H+R*L≤ (w:Int)*H
  have e1 : ((w:Int)-R)*H+R*L=(w:Int)*L+((w:Int)-R)*(H-L) := by grind only
  have e2 : ((w:Int)-R)*H+R*L=(w:Int)*H-R*(H-L) := by grind only
  constructor <;> omega

theorem lerp_antitone (w : Nat) (hw : 0< w) (B : Nat→ Int)
    (anti : ∀ a b, a≤ b→ B b≤ B a) : ∀ x y, x≤ y→ lerp w B y≤ lerp w B x := by
  intro x y xy
  have d := Nat.div_le_div_right (c:=w) xy
  by_cases h : x/w=y/w
  · have hx := Nat.div_add_mod x w
    have hy := Nat.div_add_mod y w
    rw [h] at hx
    have v : (↑(x%w : Nat):Int)≤ (↑(y%w : Nat):Int) := by omega
    let H := B (y/w)
    let L := B (y/w+1)
    have hh : L≤ H := anti _ _ (by omega)
    have diff : 0≤ H-L := by omega
    have u := Int.mul_nonneg (show 0≤ (↑(y%w : Nat):Int)-(↑(x%w : Nat):Int) by omega) diff
    unfold lerp
    rw [h]
    change ((w:Int)-(↑(y%w : Nat):Int))*H+(↑(y%w : Nat):Int)*L≤
      ((w:Int)-(↑(x%w : Nat):Int))*H+(↑(x%w : Nat):Int)*L
    have e :
        ((w:Int)-(↑(x%w : Nat):Int))*H+(↑(x%w : Nat):Int)*L =
        ((w:Int)-(↑(y%w : Nat):Int))*H+(↑(y%w : Nat):Int)*L+
        ((↑(y%w : Nat):Int)-(↑(x%w : Nat):Int))*(H-L) := by grind only
    omega
  · have hs : x/w+1≤ y/w := by omega
    have bits := Int.mul_le_mul_of_nonneg_left (anti _ _ hs) (show (0:Int)≤ w by omega)
    exact Int.le_trans (lerp_bounds w hw B anti y).2 (Int.le_trans bits (lerp_bounds w hw B anti x).1)

theorem finiteSum_congr (n : Nat) (f g : Nat→ Int) (h : ∀ j< n, f j=g j) :
    finiteSum n f=finiteSum n g := by
  apply Int.le_antisymm
  · exact finiteSum_mono n f g (fun i hi=>(by have eq := h i hi; omega))
  · exact finiteSum_mono n g f (fun i hi=>(by have eq := h i hi; omega))

theorem finiteSum_affine (n : Nat) (f : Nat→ Int) (a b : Int) :
    finiteSum n (fun j=>a+b*f j)=(n:Int)*a+b*finiteSum n f := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun j=>a+b*f j),ih,finiteSum_succ n f,Int.natCast_succ]
    grind only

theorem finiteSum_odd (n : Nat) :
    finiteSum n (fun j=>2*(j:Int)+1)=(n:Int)*(n:Int) := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun j=>2*(j:Int)+1),ih,Int.natCast_succ]
    grind only

theorem lerp_midpoint_block (k : Nat) (hk : 0< k) (B : Nat→ Int) (i : Nat) :
    finiteSum k (fun j=>lerp (2*k) B (2*(i*k+j)+1)) =
      (k:Int)*(k:Int)*(B i+B (i+1)) := by
  let A := (2*(k:Int))*B i
  let D := B (i+1)-B i
  have Hk : 0< 2*k := by omega
  have c2 : ((2:Nat):Int)=2 := by decide
  have atj (j : Nat) (hj : j< k) :
      lerp (2*k) B (2*(i*k+j)+1)=A+D*(2*(j:Int)+1) := by
    have e : 2*(i*k+j)+1=(2*k)*i+(2*j+1) := by grind only
    rw [e,lerp_block (2*k) Hk B i (2*j+1) (by omega)]
    simp only [Int.natCast_mul,Int.natCast_add_one,c2]
    unfold A D
    grind only
  rw [finiteSum_congr _ _ _ atj,finiteSum_affine,finiteSum_odd]
  unfold A D
  grind only

theorem lerp_midpoint_mass (k count : Nat) (hk : 0< k) (B : Nat→ Int) :
    finiteSum (count*k) (fun j=>lerp (2*k) B (2*j+1)) =
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1)) := by
  rw [finiteSum_blocks,←finiteSum_scale]
  apply finiteSum_congr
  intro i hi
  exact lerp_midpoint_block k hk B i

theorem lerp_row_budget (k count : Nat) (hk : 0< k) (B : Nat→ Int)
    (anti : ∀ a b, a≤ b→ B b≤ B a) :
    (count:Int)*finiteSum k (fun i=>lerp (2*k) B (i*(2*count))) ≤
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1))+
        (count:Int)*((2*(k:Int))*B 0-(2*(k:Int))*B count) := by
  let f := lerp (2*k) B
  have ww : 0< 2*k := by omega
  have bridge := midpoint_domination k count f (lerp_antitone (2*k) ww B anti)
  have e1 : k*(2*count)=(2*k)*count+0 := by grind only
  have e0 : (0:Nat)=(2*k)*0+0 := by simp
  have head : f 0=(2*(k:Int))*B 0 := by
    change lerp (2*k) B 0=_
    conv => lhs; rw [e0,lerp_block (2*k) ww B 0 0 ww]
    have c2 : ((2:Nat):Int)=2 := by decide
    simp [Int.natCast_mul,c2]
  have tail : f (k*(2*count))=(2*(k:Int))*B count := by
    change lerp (2*k) B (k*(2*count))=_
    rw [e1,lerp_block (2*k) ww B count 0 ww]
    have c2 : ((2:Nat):Int)=2 := by decide
    simp [Int.natCast_mul,c2]
  have bb : finiteSum (k*count) (fun j=>f (2*j+1))=
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1)) := by
    rw [Nat.mul_comm k count]
    exact lerp_midpoint_mass k count hk B
  rwa [bb,head,tail] at bridge

end Cubic645DiscreteRow

namespace Cubic645TangentTable

open Cubic645DiscreteRow

def rowData (r : Fin 3) : List Int :=
  if r.val=0 then [111705,-225433,-504057,-749287,-970637,-1173182,-1360285,-1534197,-1696576,-1848751,-1991685]
  else if r.val=1 then [1005340,843204,696584,562667,439606,326078,220956,123422,32894,-51320,-129523]
  else [2792609,2727030,2667924,2614688,2566921,2524165,2486188,2452606,2423227,2397839,2376174]

def node (r : Fin 3) (i : Fin 11) : Int := (rowData r).getD i.val 0

def table (r : Fin 3) (i : Nat) : Int :=
  node r ⟨min i 10, by have z := Nat.min_le_right i 10; omega⟩

theorem node_antitone : ∀ (r : Fin 3) (i j : Fin 11), i.val≤ j.val→ node r j≤ node r i := by
  decide +kernel

theorem table_antitone (r : Fin 3) : ∀ i j, i≤ j→ table r j≤ table r i := by
  intro i j h
  unfold table
  apply node_antitone
  exact Nat.le_min_of_le_of_le
    (Nat.le_trans (Nat.min_le_left i 10) h) (Nat.min_le_right i 10)

def trapezoidNum (r : Fin 3) : Int :=
  finiteSum 10 (fun i=>table r i+table r (i+1))

def endpointDelta (r : Fin 3) : Int := table r 0-table r 10

def rowTotal (r : Fin 3) (k : Nat) : Int :=
  finiteSum k (fun i=>lerp (2*k) (table r) (20*i))

theorem table_totals :
    trapezoidNum 0+trapezoidNum 1+trapezoidNum 2=36149168 ∧
    endpointDelta 0+endpointDelta 1+endpointDelta 2=3654688 := by
  decide +kernel

theorem per_row_budget (r : Fin 3) (k : Nat) (hk : 0< k) :
    10*rowTotal r k ≤ (k:Int)*(k:Int)*trapezoidNum r+20*(k:Int)*endpointDelta r := by
  have h := lerp_row_budget k 10 hk (table r) (table_antitone r)
  have e : (10:Nat)=(10:Nat) := rfl
  have ten : ((10:Nat):Int)=10 := by decide
  simp only [ten] at h
  have sEq : finiteSum k (fun i=>lerp (2*k) (table r) (i*(2*10)))=rowTotal r k := by
    apply finiteSum_congr
    intro i hi
    congr 1
    omega
  rw [sEq] at h
  have num : finiteSum 10 (fun i=>table r i+table r (i+1))=trapezoidNum r := rfl
  rw [num] at h
  have debt : (10:Int)*((2*(k:Int))*table r 0-(2*(k:Int))*table r 10)=
    20*(k:Int)*endpointDelta r := by
    unfold endpointDelta
    grind only
  rwa [debt] at h

theorem certified_645_row_budget (k : Nat) (hk : 9851< k) :
    rowTotal 0 k+rowTotal 1 k+rowTotal 2 k < 3615660*(k:Int)*(k:Int) := by
  let K : Int := k
  let a := rowTotal 0 k
  let b := rowTotal 1 k
  let c := rowTotal 2 k
  have positive : 0< K := by dsimp only [K]; omega
  have a0 := per_row_budget 0 k (by omega)
  have a1 := per_row_budget 1 k (by omega)
  have a2 := per_row_budget 2 k (by omega)
  have total := Int.add_le_add (Int.add_le_add a0 a1) a2
  have lhs : 10*a+10*b+10*c=10*(a+b+c) := by grind only
  have rhs :
      (K*K*trapezoidNum 0+20*K*endpointDelta 0)+
        (K*K*trapezoidNum 1+20*K*endpointDelta 1)+
        (K*K*trapezoidNum 2+20*K*endpointDelta 2)=
      K*K*(trapezoidNum 0+trapezoidNum 1+trapezoidNum 2)+
        20*K*(endpointDelta 0+endpointDelta 1+endpointDelta 2) := by grind only
  change 10*a+10*b+10*c ≤
      (K*K*trapezoidNum 0+20*K*endpointDelta 0)+
        (K*K*trapezoidNum 1+20*K*endpointDelta 1)+
        (K*K*trapezoidNum 2+20*K*endpointDelta 2) at total
  rw [lhs,rhs,table_totals.1,table_totals.2] at total
  have steep : 0< 7432*K-20*3654688 := by dsimp only [K]; omega
  have extra := Int.mul_pos positive steep
  have comp :
      K*K*36149168+20*K*3654688+K*(7432*K-20*3654688)=10*(3615660*K*K) := by grind only
  change a+b+c< 3615660*K*K
  omega

end Cubic645TangentTable

namespace Cubic645TangentNumerics

open Cubic645TangentTable

def vData (r : Fin 3) : List Nat :=
  if r.val=0 then [135,218,269,309,344,374,402,428,452,475,496]
  else if r.val=1 then [406,446,480,511,539,564,588,611,632,653,672]
  else [676,702,725,748,769,790,809,828,846,863,880]

def aData (r : Fin 3) : List Nat :=
  if r.val=0 then [2002480500,1523260216,1313043899,1174414002,1067113621,983499481,911303190,848632083,794073099,744440474,701179352]
  else if r.val=1 then [901402119,807436326,733969175,671385688,618039708,572701027,531028331,492658319,458865884,426178149,397496938]
  else [391562202,353821874,321583624,290352301,262664309,235722333,211956361,188742124,167235919,147340587,127833371]

def vNum (r : Fin 3) (j : Fin 11) : Nat := (vData r).getD j.val 0

def aNum (r : Fin 3) (j : Fin 11) : Nat := (aData r).getD j.val 0

def fact : Nat→ Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def tDen : Nat := 8000000000

def expDen : Nat := tDen^14*(fact 14*14)

def expNum (a : Nat) : Nat :=
  ((List.range 14).map (fun i=>a^i*tDen^(14-i)*(fact 14*14/fact i))).sum + 15*a^14

theorem factorial_clears_term : ∀ i : Fin 14,
    fact i.val*(fact 14*14/fact i.val)=fact 14*14 := by
  decide +kernel

theorem node_positive : ∀ (r : Fin 3) (j : Fin 11),
    0< aNum r j ∧ aNum r j< tDen ∧ 0< vNum r j ∧ vNum r j≤ 1000 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
theorem node_exp_caps : ∀ (r : Fin 3) (j : Fin 11),
    vNum r j * expNum (aNum r j)^8 < 1000*expDen^8 := by
  decide +kernel

def tangentShift (r : Fin 3) (j : Fin 11) : Nat :=
  1579*(2*r.val+1)*vNum r j + 200000*j.val

def tangentNumeratorLeft (r : Fin 3) (j : Fin 11) : Int :=
  -(j.val:Int)*((aNum r j:Int)+1000000000)*558*1000000*(vNum r j:Int)^2+
    25*(tangentShift r j:Int)^2*5000000000

def tangentNumeratorRight (r : Fin 3) (j : Fin 11) : Int :=
  node r j * 5000000000*558*(vNum r j:Int)^2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
theorem node_tangent_caps : ∀ (r : Fin 3) (j : Fin 11),
  tangentNumeratorLeft r j< tangentNumeratorRight r j := by
  decide +kernel

end Cubic645TangentNumerics

namespace Cubic645EndpointNumerics

open Cubic645TangentNumerics

def rNum : Nat := 53*6469+8*1000
def rDen : Nat := 8*6469
def sNum : Nat := 573*12045+6*5000
def sDen : Nat := 5000*12045
def wNum : Nat := 53*sDen*6469+8*sNum*1000
def wDen : Nat := 8*sDen*6469
def shapeNum : Nat := rNum*sNum*7909
def shapeDen : Nat := rDen*sDen*1000*6

theorem exact_645_root_and_shape_constants :
    3*645^2*200 < 601*(645^2-645-1) ∧
    12045*601*5 < 645*(9*6469-2101) ∧
    9851*7909 ≤ 12045*6469 ∧
    42*8000 < 53*6469 ∧
    6*8*5000*1000 < 53*573*7909 ∧
    rNum < 7*rDen ∧ sNum< sDen ∧
    6*7909*1000 < (7909-6000)*12045*6469 ∧
    shapeDen< shapeNum ∧ 2304*shapeNum< 2375*shapeDen := by
  decide +kernel

theorem exact_645_joint_and_error_constants :
    129*601*7909*wNum*500 < 1579*10*200*1000*wDen*645 ∧
    35*247< 20*500 ∧
    103*6*255728*500 < 3951*200*100000 ∧
    67*7909 < 7*10*12045 ∧
    5451*50 < 79*6469 := by
  decide +kernel

theorem exact_645_log_lower_certs :
    expNum 6469000000^8 < 645*expDen^8 ∧
    10*expNum 2557000000^8 < 129*expDen^8 :=
  by decide +kernel

def expLowerDen (d n : Nat) : Nat := d^n*fact n

def expLowerNum (a d n : Nat) : Nat :=
  ((List.range (n+1)).map (fun i=>a^i*d^(n-i)*(fact n/fact i))).sum

theorem lower_factorial_clears : ∀ i : Fin 26,
    fact i.val*(fact 25/fact i.val)=fact 25 :=
  by decide +kernel

theorem exact_645_log_upper_certs :
    2*expLowerDen 10 25 < expLowerNum 7 10 25 ∧
    10370*expLowerDen 100 25 < expLowerNum 925 100 25 ∧
    62220*expLowerDen 100 25 < expLowerNum 1105 100 25 ∧
    12045*expLowerDen 50000 25 < expLowerNum 498113 50000 25 ∧
    6469*expLowerDen 1 25 < 1000*expLowerNum 2 1 25 ∧
    20*expLowerDen 1 25 < expLowerNum 3 1 25 ∧
    129*expLowerDen 100000 25 < 10*expLowerNum 255728 100000 25 ∧
    7909*wNum*expLowerDen 1000 25 < 2000*wDen*expLowerNum 3269 1000 25 :=
  by decide +kernel

theorem exact_645_endpoint_budget :
    279*shapeNum*22*1000000 < 2004278*50*shapeDen*63 ∧
    8*247*7909*sNum*1000000 < 3597550*500*1000*sDen ∧
    975*1000000 < 990*100*9851 ∧
    (221*3*9851+10)*1000000 < 2244*30*9851^2 ∧
    602610+2004278+3597550+4769990+2244 < 10976700 ∧
    10976700*40 < 439223561 ∧
    439223561-10976700*40 = 155561 :=
  by decide +kernel

end Cubic645EndpointNumerics
end

/- Source module: Cubic645SymbolicTaylor. -/
section
local instance (priority := 2000) cubicBoundOfNat2 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic645SymbolicTaylor

open Lean.Grind Std Cubic645TangentNumerics Cubic645EndpointNumerics

local instance cubicBoundNatCast65 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

def term (x : E) (i : Nat) : E := x^i*((fact i:E)⁻¹)
def partialTaylor (x : E) (n : Nat) : E := ((List.range n).map (term x)).sum

def upper14 (x : E) : E :=
  partialTaylor x 14+x^14*((15:Nat):E)*(((fact 14*14:Nat):E)⁻¹)

private theorem nat_pos {n : Nat} (np : 0< n) : (0:E)< (n:E) := by
  simpa only [Lean.Grind.Semiring.natCast_zero] using Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n np

private theorem d_ne (n : Nat) (np : 0< n) : (n:E)≠ 0 := Preorder.ne_of_gt (nat_pos np)

private theorem cast_sum (l : List Nat) :
    (l.sum:E)=(l.map (fun i : Nat=>(i:E))).sum := by
  induction l with
  | nil => simp only [List.sum_nil,Lean.Grind.Semiring.natCast_zero,List.map_nil]
  | cons a l ih => simp only [List.sum_cons,List.map_cons,Lean.Grind.Semiring.natCast_add,ih]

private theorem sum_scale {I : Type} (l : List I) (f : I→ E) (z : E) :
    ((l.map f).sum)*z=(l.map (fun i=>f i*z)).sum := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,Lean.Grind.Semiring.zero_mul]
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Lean.Grind.Semiring.right_distrib,ih]

private theorem inv_pow_cancel (d : E) (h : d≠ 0) (i : Nat) :
    (d⁻¹)^i*d^i=1 := by
  induction i with
  | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ i ih =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]
    have eq : ((d⁻¹)^i*d⁻¹)*(d^i*d)=((d⁻¹)^i*d^i)*(d⁻¹*d) := by grind only
    rw [eq,ih,Lean.Grind.Field.inv_mul_cancel h,Lean.Grind.Semiring.one_mul]

private theorem clear_piece (a d F L : E) (h : d≠ 0) (n i : Nat) (le : i≤ n) :
    ((a*d⁻¹)^i*L⁻¹)*(d^n*F)=a^i*d^(n-i)*(F*L⁻¹) := by
  have H : d^n=d^(n-i)*d^i := by rw [←Lean.Grind.Semiring.pow_add,Nat.sub_add_cancel le]
  rw [Lean.Grind.CommSemiring.mul_pow,H]
  calc
    _ = (a^i*d^(n-i)*(F*L⁻¹))*((d⁻¹)^i*d^i) := by grind only
    _ = _ := by rw [inv_pow_cancel d h i,Lean.Grind.Semiring.mul_one]

private theorem fact_pos_nat (i : Nat) : 0< fact i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.mul_pos (by omega) ih

private theorem exact_cast_quot (L hF : Nat) (Lp : 0< L)
    (h : L*(hF/L)=hF) : (hF:E)*((L:E)⁻¹)=((hF/L:Nat):E) := by
  have em := congrArg (fun n : Nat=>(n:E)) h
  rw [Lean.Grind.Semiring.natCast_mul] at em
  have hl := Lean.Grind.Field.mul_inv_cancel (d_ne (E:=E) L Lp)
  calc
    _ = ((L:E)*((hF/L:Nat):E))*((L:E)⁻¹) := by rw [em]
    _ = ((hF/L:Nat):E)*((L:E)*(L:E)⁻¹) := by grind only
    _ = _ := by rw [hl,Lean.Grind.Semiring.mul_one]

theorem upper14_exact_denominator (a : Nat) :
    upper14 ((a:E)*(tDen:E)⁻¹)*(expDen:E)=(expNum a:E) := by
  let d : E := tDen
  let F : E := ((fact 14*14:Nat):E)
  have d0 : d≠ 0 := d_ne tDen (by decide)
  have F0 : F≠ 0 := d_ne (fact 14*14) (by decide)
  have den : (expDen:E)=d^14*F := by simp only [expDen,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_pow,d,F]
  have t (i : Nat) (hi : i∈ List.range 14) :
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
    simp only [Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_pow,d]
  have T :
      (((a:E)*d⁻¹)^14*((15:Nat):E)*F⁻¹)*(expDen:E)=((15*a^14:Nat):E) := by
    rw [den]
    have C := clear_piece (a:E) d F F d0 14 14 (by omega)
    have x := Lean.Grind.Field.mul_inv_cancel F0
    rw [Nat.sub_self,Lean.Grind.Semiring.pow_zero,x,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_one] at C
    calc
      _ = ((15:Nat):E)*((((a:E)*d⁻¹)^14*F⁻¹)*(d^14*F)) := by grind only
      _ = ((15:Nat):E)*(a:E)^14 := by rw [C]
      _ = _ := by simp only [Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_pow]
  unfold upper14 partialTaylor
  change (((List.range 14).map (term ((a:E)*d⁻¹))).sum+
    ((a:E)*d⁻¹)^14*((15:Nat):E)*F⁻¹)*(expDen:E)=_
  rw [Lean.Grind.Semiring.right_distrib,sum_scale,T]
  unfold expNum
  rw [Lean.Grind.Semiring.natCast_add,cast_sum,List.map_map]
  apply congrArg (fun y : E=>y+((15*a^14:Nat):E))
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact t i hi

theorem lower25_exact_denominator (a d : Nat) (hd : 0< d) :
    partialTaylor ((a:E)*(d:E)⁻¹) 26*(expLowerDen d 25:E)=(expLowerNum a d 25:E) := by
  let D : E := d
  let F : E := fact 25
  have d0 : D≠ 0 := d_ne d hd
  have den : (expLowerDen d 25:E)=D^25*F := by
    simp only [expLowerDen,Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_pow,D,F]
  have t (i : Nat) (hi : i∈ List.range 26) :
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
    simp only [Lean.Grind.Semiring.natCast_mul,Lean.Grind.Semiring.natCast_pow,D]
  unfold expLowerNum partialTaylor
  rw [sum_scale,cast_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact t i hi

end Cubic645SymbolicTaylor
end

/- Source module: Cubic590Numeric. -/
section

namespace Cubic590Numeric

open Cubic645TangentNumerics Cubic645EndpointNumerics

def seedData (r : Fin 3) : List Nat :=
 if r.val=0 then [1,2810,5463,7983,10387,12691,14906,17041,19105,21104,23044,24930,26767,28557,30305,32012,33683,35319,36922,38494,40037]
 else if r.val=1 then [1,9467,15509,20330,24463,28137,31479,34566,37447,40160,42730,45178,47521,49770,51936,54028,56052,58015,59922,61778,63586]
 else [53580,58044,61945,65454,68671,71657,74457,77101,79613,82011,84309,86518,88649,90709,92704,94641,96524,98357,100000,100000,100000]
def negLogData (r : Fin 3) : List Nat :=
 if r.val=0 then [0,3571985694,2907172088,2527855897,2264615153,2064277097,1903406361,1769547972,1655220097,1555707582,1467764746,1389098280,1318000392,1253268088,1193857462,1139059345,1088176918,1040749115,996362598,954667792,915366151]
 else if r.val=1 then [0,2357358110,1863749677,1593072550,1408008406,1268084741,1155849521,1062299638,982243578,912298702,850268928,794559935,743998459,697757785,655157986,615667747,578890346,544468580,512126461,481622863,452776857]
 else [623994313,543968834,478923283,423822572,375843193,333279331,294948400,260053927,227992781,198316793,170681557,144817693,120485425,97513597,75758556,55079392,35378495,16566461,0,0,0]
def upperData (r : Fin 3) : List Int :=
 if r.val=0 then [1,-455666,-775666,-1046068,-1285019,-1501061,-1699182,-1882643,-2053742,-2214181,-2365269,-2508042,-2643340,-2771855,-2894171,-3010782,-3122112,-3228532,-3330364,-3427895,-3521379]
 else if r.val=1 then [1,-318439,-526322,-698149,-847715,-981236,-1102246,-1213023,-1315154,-1409808,-1497879,-1580072,-1656961,-1729016,-1796634,-1860151,-1919859,-1976009,-2028822,-2078495,-2125202]
 else [554075,495833,444787,399719,359787,324370,292990,265266,240885,219588,201153,185392,172139,161250,152596,146062,141547,138957,138201,138201,138201]

def seed (r : Fin 3) (j : Fin 21) : Nat := (seedData r).getD j.val 0
def negLog (r : Fin 3) (j : Fin 21) : Nat := (negLogData r).getD j.val 0
def upper (r : Fin 3) (j : Fin 21) : Int := (upperData r).getD j.val 0

def A : Rat := 27591/10000
def ca : Rat := 69/20
def cb : Rat := 193/100
def seedQ (r : Fin 3) (j : Fin 21) : Rat := (seed r j:Rat)/100000
def dNode (j : Fin 21) : Rat := (j.val:Rat)/20
def logU (r : Fin 3) (j : Fin 21) : Rat := -(negLog r j:Rat)/1000000000
def nodeU (r : Fin 3) (j : Fin 21) : Rat := (upper r j:Rat)/1000000
def beta (r : Fin 3) (j : Fin 21) : Rat :=
  A*(r.val:Rat)-ca+2*dNode j/seedQ r j
def parabolicCap (B : Rat) : Rat :=
  if B≤ 0 then 0 else if B≤ 2*cb then B^2/(4*cb) else B-cb
def tangentCap (r : Fin 3) (j : Fin 21) : Rat :=
  2*dNode j*(logU r j-1)+parabolicCap (beta r j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem exact_exp_node_upper :
    ∀ (r : Fin 3) (j : Fin 21),
      0< seed r j ∧ seed r j≤ 100000 ∧ negLog r j≤ tDen ∧
      seed r j * expNum (negLog r j)^8 ≤ 100000 * expDen^8 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem exact_all_tangent_caps :
    ∀ (r : Fin 3) (j : Fin 21), tangentCap r j≤ nodeU r j := by
  decide +kernel

theorem exact_nodes_antitone :
    ∀ (r : Fin 3) (j : Fin 20), nodeU r j.succ ≤ nodeU r j.castSucc := by
  decide +kernel

def T : Rat := 590
def x0 : Rat := 159503/25000
def m0 : Rat := 10856
def K0 : Rat := 9546
def MR : Rat := 35
def c0 : Rat := 1451/200
def r0 : Rat := 53301/10000
def s0 : Rat := 1297/10000
def rho : Rat := 279/20
def mu : Rat := 11/20
def aStar : Rat := 906/125
def ell : Rat := 1503/500
def gp : Rat := 407/1000
def sigma : Rat := 719/800
def rPlus : Rat := r0+1/x0
def sPlus : Rat := s0+5/m0
def Q0 : Rat := rPlus*sPlus*c0/5
def wHalf : Rat := c0*(r0+sPlus/x0)/2
def D0 : Rat := (MR+1)/(3*(MR-1))
def E0 : Rat := MR/(2*(MR-1))+sPlus/(2*(MR-1))

theorem exact_root_shape_and_log_link :
    3/(1-1/T-1/T^2)< ell ∧
    1+1/(3*T^2)< 1001/1000 ∧
    (1001/1000:Rat)/T^13< 1/100 ∧
    T*(9*x0-2101/1000)/ell> m0 ∧
    r0*x0> MR-1 ∧ m0*x0/c0> K0 ∧ 5< r0*s0*c0 ∧
    5/c0+5/(m0*x0)< 1 ∧ rPlus< 6 ∧ sPlus< 1 ∧
    1< Q0 ∧ Q0< 200/193 ∧ 3/5-1/(5*Q0)< gp ∧
    sigma=1-(1-mu)^2/2 ∧ 1/3≤ mu ∧ mu≤ 1 ∧
    rho*ell*c0*(r0+sPlus/x0)/T< A ∧
    5*gp*6< 13 ∧ sPlus/(MR-1)< 1/2 ∧
    mu*5*(263549/100000)< aStar ∧
    (1-aStar/c0)*m0> 67/10 ∧ 4647/500< 3*x0/2 ∧
    aStar+3+(2+3/2-67/10)*x0< 0 := by
  decide +kernel

theorem exact_log_lower_certs :
    expNum 6380120000 ^8 < 590*expDen^8 ∧
    20*expNum 2635470000 ^8 < 279*expDen^8 := by
  decide +kernel

theorem exact_log_upper_certs :
    279*expLowerDen 100000 25 < 20*expLowerNum 263549 100000 25 ∧
    9546*expLowerDen 1000 25 < expLowerNum 9165 1000 25 ∧
    47730*expLowerDen 1000 25 < expLowerNum 10775 1000 25 ∧
    10856*expLowerDen 500 25 < expLowerNum 4647 500 25 ∧
    4*expLowerDen 1 25 < expLowerNum 2 1 25 ∧
    13*expLowerDen 1 25 < expLowerNum 3 1 25 := by
  decide +kernel

def wNum : Nat := 16803918336917821
def wDen : Nat := 865782284000000
theorem exact_log_w_upper_cert :
    wHalf=(wNum:Rat)/(wDen:Rat) ∧
    wNum*expLowerDen 5000 25 < wDen*expLowerNum 14829 5000 25 := by
  decide +kernel

def trapNum (r : Fin 3) : Int :=
  (upper r 0)+(upper r 20)+2*((((upperData r).drop 1).take 19).sum)
def rowUpper (r : Fin 3) : Rat :=
  (trapNum r:Rat)/40000000+((upper r 0:Rat)-(upper r 20:Rat))/(1000000*K0)
def mixedJ : Rat :=
  (rowUpper 0+2*rowUpper 1+2*rowUpper 2)/5+Q0*(ca*E0+cb*D0)
def budgetRhs : Rat :=
  2*(431/40)/K0+2/(5*K0^2)+14829/5000+3/2+(1833/200+1/2)/K0+
    mixedJ+8*gp*c0*sPlus
def budgetLhs : Rat := (sigma*5-1)*(263547/100000)

theorem exact_terminal_budget :
    budgetRhs< 1841/200 ∧ 1841/200< (23019/2500:Rat) ∧ 23019/2500< budgetLhs := by
  decide +kernel

end Cubic590Numeric
end

/- Source module: ConcreteLogEndpoint. -/
section

noncomputable section
namespace CubicConcreteLogEndpoint
open Finset
def partial14 (x : ℝ) : ℝ := ∑ j ∈ Finset.range 14, x^j/(j.factorial:ℝ)
def upper14 (x : ℝ) : ℝ :=
  partial14 x + x^14 * (((14:ℕ):ℝ) + 1) / (((14:ℕ).factorial:ℝ)*((14:ℕ):ℝ))

theorem positive_exp_nat_power (z : ℝ) (n : ℕ) :
    (Real.exp z)^n = Real.exp ((n:ℝ)*z) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,Real.exp_add]

theorem exp_split_upper14 (x : ℝ) (b : ℕ) (hb : 0< b) (hx : 0≤ x) (hs : x≤ (b:ℝ)) :
    Real.exp x ≤ (upper14 (x/(b:ℝ)))^b := by
  let z := x/(b:ℝ)
  have hbR : (0:ℝ)< (b:ℝ) := by exact_mod_cast hb
  have hz0 : 0≤ z := div_nonneg hx hbR.le
  have hz1 : z≤ 1 := by
    apply (div_le_iff₀ hbR).mpr
    simpa using hs
  have hu : Real.exp z≤ upper14 z := by
    simpa only [upper14,partial14] using Real.exp_bound' hz0 hz1 (show 0< 14 by decide)
  have hz : (b:ℝ)*z=x := by dsimp [z]; field_simp [hbR.ne']
  calc
    _ = (Real.exp z)^b := by rw [positive_exp_nat_power,hz]
    _ ≤ (upper14 z)^b := by gcongr

theorem real_log_lt_of_exp_neg_lt (y L : ℝ) (hy : 0< y) (h : Real.exp (-L)< y⁻¹) :
    Real.log y< L := by
  have h' := (Real.log_lt_log_iff (Real.exp_pos _) (inv_pos.mpr hy)).mpr h
  rw [Real.log_exp,Real.log_inv] at h'
  linarith

theorem tangent_first_decimal_endpoint :
    Real.log (135/1000:ℝ)< (-2002480/1000000:ℝ) := by
  apply real_log_lt_of_exp_neg_lt _ _
  · norm_num
  · refine lt_of_le_of_lt (exp_split_upper14 _ 4 (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [upper14,partial14,Finset.sum_range_succ,Nat.factorial_succ]

theorem sample_q_log_lower750 : (6.62:ℝ)< Real.log 750 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  refine lt_of_le_of_lt (exp_split_upper14 _ 8 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [upper14,partial14,Finset.sum_range_succ,Nat.factorial_succ]

end CubicConcreteLogEndpoint
end
end

/- Source module: ConcreteTaylor. -/
section

noncomputable section
namespace CubicConcreteTaylor
open Finset

theorem complex_taylor_at (z : ℂ) (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N≤ n →
      ‖(∑ j ∈ Finset.range (n+1), z^j/(j.factorial:ℂ))-Complex.exp z‖<ε := by
  rw [Complex.exp]
  have h := CauSeq.equiv_lim (Complex.exp' z)
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun n hn=>?_⟩
  exact hN (n+1) (Nat.le_succ_of_le hn)

theorem complex_taylor_majorant {z : ℂ} {n : ℕ} (hz : ‖z‖ / n.succ ≤ 1/2) :
    ‖Complex.exp z - ∑ j ∈ Finset.range n,z^j/(j.factorial:ℂ)‖
      ≤ ‖z‖^n/(n.factorial:ℝ)*2 :=
  Complex.exp_bound' hz

theorem log_disc_bound_for_kernel {z : ℂ} (hz : ‖z‖<1) :
    ‖Complex.log (1+z)‖ ≤ ‖z‖/(1-‖z‖) := by
  have h := Complex.norm_log_one_add_le hz
  let r : ℝ := ‖z‖
  have hr : 0< 1-r := sub_pos.mpr hz
  have h0 : 0≤ r := norm_nonneg z
  have mid : r^2*(1-r)⁻¹/2+r≤ r/(1-r) := by
    have e : r^2*(1-r)⁻¹/2+r=(r^2/2+r*(1-r))/(1-r) := by
      field_simp [hr.ne']
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) hr.le
  exact h.trans mid

theorem exp_on_real (x : ℝ) : Complex.exp (x:ℂ) = ↑(Real.exp x) :=
  (Complex.ofReal_exp x).symm

theorem log_on_positive_real {x : ℝ} (hx : 0< x) :
    Complex.log (x:ℂ) = ↑(Real.log x) :=
  (Complex.ofReal_log hx.le).symm

theorem complex_log_exponentiate {z : ℂ} (hz:z≠ 0) :
    Complex.exp (Complex.log z)=z := Complex.exp_log hz

theorem real_minor_exp_weight (x : ℝ) (hx : 0≤ x) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ)) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

end CubicConcreteTaylor
end
end

/- Source module: Cubic645RealScalars. -/
section

noncomputable section
namespace Cubic645RealScalars

open Finset Cubic645TangentNumerics Cubic645EndpointNumerics

private theorem fact_eq (i : Nat) : fact i=i.factorial := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fact,Nat.factorial_succ,ih]

private theorem range_sum_eq {A : Type} [AddCommMonoid A] (f : Nat→A) (n : Nat) :
    ((List.range n).map f).sum=∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,←ih]; simp

private theorem partial_eq (x : ℝ) (n : Nat) :
    Cubic645SymbolicTaylor.partialTaylor x n=∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ) := by
  unfold Cubic645SymbolicTaylor.partialTaylor
  rw [range_sum_eq]
  simp only [Cubic645SymbolicTaylor.term,fact_eq,div_eq_mul_inv]

private theorem upper_eq (x : ℝ) :
    Cubic645SymbolicTaylor.upper14 x=CubicConcreteLogEndpoint.upper14 x := by
  unfold Cubic645SymbolicTaylor.upper14 CubicConcreteLogEndpoint.upper14
  rw [partial_eq]
  unfold CubicConcreteLogEndpoint.partial14
  have h : ((14:Nat):ℝ)+1=((15:Nat):ℝ) := by norm_num
  rw [h]
  simp only [fact_eq,Nat.cast_mul,div_eq_mul_inv,mul_assoc]

theorem upper14_clear (a : Nat) :
    CubicConcreteLogEndpoint.upper14 ((a:ℝ)/(tDen:ℝ))*(expDen:ℝ)=(expNum a:ℝ) := by
  simpa only [upper_eq,div_eq_mul_inv] using
    (Cubic645SymbolicTaylor.upper14_exact_denominator (E:=ℝ) a)

theorem exp_upper_num (a : Nat) (h : a≤ tDen) :
    Real.exp ((a:ℝ)/1000000000)≤ ((expNum a:ℝ)/(expDen:ℝ))^8 := by
  have D0 : (0:ℝ)< (expDen:ℝ) := by norm_num [expDen,tDen,fact]
  have v := CubicConcreteLogEndpoint.exp_split_upper14 ((a:ℝ)/1000000000) 8
    (by decide) (by positivity) (by
      have ha : (a:ℝ)≤ 8000000000 := by exact_mod_cast h
      norm_num
      linarith only [ha])
  have e : (a:ℝ)/1000000000/(8:ℝ)=(a:ℝ)/(tDen:ℝ) := by
    norm_num [tDen]; ring
  have hclear : CubicConcreteLogEndpoint.upper14 ((a:ℝ)/(tDen:ℝ))=
      (expNum a:ℝ)/(expDen:ℝ) := (eq_div_iff D0.ne').mpr (upper14_clear a)
  norm_num only [Nat.cast_ofNat] at v
  rw [e,hclear] at v
  exact v

theorem log_node_upper (r : Fin 3) (j : Fin 11) :
    Real.log ((vNum r j:ℝ)/1000)< -(aNum r j:ℝ)/1000000000 := by
  have p := node_positive r j
  have vp : (0:ℝ)< (vNum r j:ℝ) := by exact_mod_cast p.2.2.1
  have D0 : (0:ℝ)< (expDen:ℝ) := by norm_num [expDen,tDen,fact]
  have raw : (vNum r j:ℝ)*(expNum (aNum r j):ℝ)^8< 1000*(expDen:ℝ)^8 := by
    exact_mod_cast node_exp_caps r j
  have lt : ((expNum (aNum r j):ℝ)/(expDen:ℝ))^8< 1000/(vNum r j:ℝ) := by
    rw [div_pow]
    exact (div_lt_div_iff₀ (pow_pos D0 _) vp).mpr (by simpa only [mul_comm] using raw)
  apply CubicConcreteLogEndpoint.real_log_lt_of_exp_neg_lt _ _ (by positivity)
  rw [inv_div,←neg_div,neg_neg]
  exact (exp_upper_num _ p.2.1.le).trans_lt lt

private theorem partial25_clear (a d : Nat) (dh : 0< d) :
    (∑ j ∈ Finset.range 26, ((a:ℝ)/(d:ℝ))^j/(j.factorial:ℝ))*(expLowerDen d 25:ℝ)=
      (expLowerNum a d 25:ℝ) := by
  simpa only [partial_eq,div_eq_mul_inv] using
    (Cubic645SymbolicTaylor.lower25_exact_denominator (E:=ℝ) a d dh)

theorem exp_lower_num (a d : Nat) (dh : 0< d) :
    (expLowerNum a d 25:ℝ)/(expLowerDen d 25:ℝ)≤ Real.exp ((a:ℝ)/(d:ℝ)) := by
  have dp : (0:ℝ)< (d:ℝ) := by exact_mod_cast dh
  have Dp : (0:ℝ)< (expLowerDen d 25:ℝ) := by
    simp only [expLowerDen,Nat.cast_mul,Nat.cast_pow,fact_eq]
    positivity
  simpa only [←partial25_clear a d dh,mul_div_cancel_right₀ _ Dp.ne'] using
    CubicConcreteTaylor.real_minor_exp_weight ((a:ℝ)/(d:ℝ)) (by positivity) 26

theorem log_645_lower : (6469/1000:ℝ)< Real.log 645 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have U := exp_upper_num 6469000000 (by decide)
  rw [show (((6469000000:Nat):ℝ)/1000000000)=(6469/1000:ℝ) by norm_num] at U
  refine lt_of_le_of_lt U ?_
  have D0 : (0:ℝ)< (expDen:ℝ) := by norm_num [expDen,tDen,fact]
  rw [div_pow]
  exact (div_lt_iff₀ (pow_pos D0 _)).mpr (by exact_mod_cast exact_645_log_lower_certs.1)

theorem log_rho_lower : (2557/1000:ℝ)< Real.log (129/10) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  have U := exp_upper_num 2557000000 (by decide)
  rw [show (((2557000000:Nat):ℝ)/1000000000)=(2557/1000:ℝ) by norm_num] at U
  refine lt_of_le_of_lt U ?_
  have D0 : (0:ℝ)< (expDen:ℝ) := by norm_num [expDen,tDen,fact]
  rw [div_pow]
  have a : (10:ℝ)*(expNum 2557000000:ℝ)^8< 129*(expDen:ℝ)^8 := by
    exact_mod_cast exact_645_log_lower_certs.2
  apply (div_lt_iff₀ (pow_pos D0 _)).mpr
  linarith only [a]

theorem log_lt_from_lower (a d u v : Nat) (dh : 0< d) (uh : 0< u) (vh : 0< v)
    (h : u*expLowerDen d 25< v*expLowerNum a d 25) :
    Real.log ((u:ℝ)/(v:ℝ))< (a:ℝ)/(d:ℝ) := by
  have Dp : (0:ℝ)< (expLowerDen d 25:ℝ) := by
    simp only [expLowerDen,Nat.cast_mul,Nat.cast_pow,fact_eq]
    positivity
  have vp : (0:ℝ)< (v:ℝ) := by exact_mod_cast vh
  have raw : (u:ℝ)*(expLowerDen d 25:ℝ)< (v:ℝ)*(expLowerNum a d 25:ℝ) := by
    exact_mod_cast h
  have z : (u:ℝ)/(v:ℝ)< (expLowerNum a d 25:ℝ)/(expLowerDen d 25:ℝ) :=
    (div_lt_div_iff₀ vp Dp).mpr (by simpa only [mul_comm] using raw)
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  exact z.trans_le (exp_lower_num a d dh)

theorem log_two_upper : Real.log (2:ℝ)< 7/10 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 7 10 2 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.1)

theorem log_10370_upper : Real.log (10370:ℝ)< 925/100 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 925 100 10370 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.1)

theorem log_62220_upper : Real.log (62220:ℝ)< 1105/100 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 1105 100 62220 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.1)

theorem log_12045_upper : Real.log (12045:ℝ)< 498113/50000 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 498113 50000 12045 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.2.1)

theorem log_x0_upper : Real.log (6469/1000:ℝ)< 2 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using
    log_lt_from_lower 2 1 6469 1000 (by decide) (by decide) (by decide)
      exact_645_log_upper_certs.2.2.2.2.1

theorem log_twenty_upper : Real.log (20:ℝ)< 3 := by
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one,one_mul] using
    log_lt_from_lower 3 1 20 1 (by decide) (by decide) (by decide)
      (by simpa only [Nat.one_mul] using exact_645_log_upper_certs.2.2.2.2.2.1)

theorem log_rho_upper : Real.log (129/10:ℝ)< 255728/100000 := by
  simpa only [Nat.cast_ofNat] using
    log_lt_from_lower 255728 100000 129 10 (by decide) (by decide) (by decide)
      exact_645_log_upper_certs.2.2.2.2.2.2.1

end Cubic645RealScalars
end
end

/- Source module: Cubic590RealScalars. -/
section

noncomputable section

namespace Cubic590RealScalars

open Cubic590Numeric Cubic645RealScalars Cubic645TangentNumerics Cubic645EndpointNumerics

private theorem exp_den_pos : (0:ℝ)< (expDen:ℝ) := by
  norm_num [expDen,tDen,fact]

theorem real_log_node_upper (r : Fin 3) (j : Fin 21) :
    Real.log ((seed r j:ℝ)/100000) ≤ -(negLog r j:ℝ)/1000000000 := by
  obtain ⟨sp,_,ar,cap⟩ := exact_exp_node_upper r j
  have vp : (0:ℝ)< (seed r j:ℝ) := by exact_mod_cast sp
  have raw : (seed r j:ℝ)*(expNum (negLog r j):ℝ)^8≤ 100000*(expDen:ℝ)^8 := by
    exact_mod_cast cap
  have letp : ((expNum (negLog r j):ℝ)/(expDen:ℝ))^8≤ 100000/(seed r j:ℝ) := by
    rw [div_pow]
    exact (div_le_div_iff₀ (pow_pos exp_den_pos _) vp).mpr
      (by simpa only [mul_comm] using raw)
  have comp := (exp_upper_num (negLog r j) ar).trans letp
  have ca : Real.exp ((negLog r j:ℝ)/1000000000)*(seed r j:ℝ)≤ 100000 :=
    (le_div_iff₀ vp).mp comp
  apply (Real.log_le_iff_le_exp (by positivity : 0< (seed r j:ℝ)/100000)).mpr
  rw [neg_div,Real.exp_neg,←one_div]
  exact (div_le_div_iff₀ (by norm_num : (0:ℝ)< 100000) (Real.exp_pos _)).mpr
    (by simpa only [one_mul,mul_comm] using ca)

theorem log_ratio_lower_from_exp_num (a u v : Nat)
    (ap : a≤ tDen) (up : 0< u) (vp : 0< v)
    (cap : v*expNum a^8< u*expDen^8) :
    (a:ℝ)/1000000000< Real.log ((u:ℝ)/(v:ℝ)) := by
  have uR : (0:ℝ)< (u:ℝ) := by exact_mod_cast up
  have vR : (0:ℝ)< (v:ℝ) := by exact_mod_cast vp
  have raw : (v:ℝ)*(expNum a:ℝ)^8< (u:ℝ)*(expDen:ℝ)^8 := by exact_mod_cast cap
  have e : ((expNum a:ℝ)/(expDen:ℝ))^8< (u:ℝ)/(v:ℝ) := by
    rw [div_pow]
    exact (div_lt_div_iff₀ (pow_pos exp_den_pos _) vR).mpr
      (by simpa only [mul_comm] using raw)
  exact (Real.lt_log_iff_exp_lt (div_pos uR vR)).mpr ((exp_upper_num a ap).trans_lt e)

theorem real_log_threshold_lower : (159503/25000:ℝ)< Real.log 590 := by
  have h := log_ratio_lower_from_exp_num 6380120000 590 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_lower_certs.1)
  norm_num at h ⊢
  exact h

theorem real_log_rho_lower : (263547/100000:ℝ)< Real.log (279/20) := by
  have h := log_ratio_lower_from_exp_num 2635470000 279 20 (by decide) (by decide) (by decide)
    exact_log_lower_certs.2
  norm_num at h ⊢
  exact h

theorem real_log_rho_upper : Real.log (279/20:ℝ)< 263549/100000 := by
  exact log_lt_from_lower 263549 100000 279 20 (by decide) (by decide) (by decide)
    exact_log_upper_certs.1

theorem real_log_k0_upper : Real.log (9546:ℝ)< 1833/200 := by
  have h := log_lt_from_lower 9165 1000 9546 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_upper_certs.2.1)
  norm_num at h ⊢
  exact h

theorem real_log_rows_upper : Real.log (47730:ℝ)< 431/40 := by
  have h := log_lt_from_lower 10775 1000 47730 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_upper_certs.2.2.1)
  norm_num at h ⊢
  exact h

theorem real_log_m0_upper : Real.log (10856:ℝ)< 4647/500 := by
  have h := log_lt_from_lower 4647 500 10856 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_upper_certs.2.2.2.1)
  norm_num at h ⊢
  exact h

theorem real_log_four_upper : Real.log (4:ℝ)< 2 := by
  have h := log_lt_from_lower 2 1 4 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_upper_certs.2.2.2.2.1)
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using h

theorem real_log_thirteen_upper : Real.log (13:ℝ)< 3 := by
  have h := log_lt_from_lower 3 1 13 1 (by decide) (by decide) (by decide)
    (by simpa only [Nat.one_mul] using exact_log_upper_certs.2.2.2.2.2)
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using h

set_option maxRecDepth 3072 in
theorem real_log_w_half_upper :
    Real.log ((Cubic590Numeric.wNum:ℝ)/(Cubic590Numeric.wDen:ℝ))< 14829/5000 := by
  have wp : 0< Cubic590Numeric.wNum := by decide +kernel
  have dp : 0< Cubic590Numeric.wDen := by decide +kernel
  exact Cubic645RealScalars.log_lt_from_lower 14829 5000
    Cubic590Numeric.wNum Cubic590Numeric.wDen (by decide) wp dp
    Cubic590Numeric.exact_log_w_upper_cert.2

end Cubic590RealScalars
end
end

/- Source module: ConcreteRoots. -/
section

noncomputable section
namespace CubicConcreteRoots
open scoped ComplexConjugate

def realEmbedding : CubicScalarEmbedding.Embedding Complex.ofReal where
  inj := Complex.ofReal_injective
  zero := Complex.ofReal_zero
  one := Complex.ofReal_one
  add := Complex.ofReal_add
  mul := Complex.ofReal_mul
  sub := Complex.ofReal_sub
  nat := Complex.ofReal_natCast
  int := Complex.ofReal_intCast

def complexMagnitude : CubicFiniteMagnitude.Magnitude (fun z : ℂ => ‖z‖) where
  zero := norm_zero
  one := norm_one
  nonnegative := norm_nonneg
  sum_le := norm_add_le
  multiply := Complex.norm_mul
  inverse := fun z => norm_inv z
  naturals := Complex.norm_natCast

def actualComplexOps :
    CubicActualConjugates750.ComplexOps Complex.ofReal conj (fun z : ℂ => ‖z‖) Complex.I where
  iSquare := Complex.I_mul_I
  iConj := Complex.conj_I
  realConj := Complex.conj_ofReal
  conj_add := map_add _
  conj_mul := map_mul _
  conj_inv := map_inv₀ _
  norm_conj := Complex.norm_conj
  multiply_conj := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  real_positive_mag := fun _ hx => Complex.norm_of_nonneg hx

theorem ordinary_positive_cuberoot (u : ℝ) (hu : 0≤ u) :
    ∃ v : ℝ, 0≤ v ∧ v*v*v=u := by
  let v : ℝ := u ^ (1/3:ℝ)
  refine ⟨v, Real.rpow_nonneg hu _, ?_⟩
  calc
    v*v*v=v^3 := by ring
    _ = u ^ ((1/3:ℝ)*(3:ℕ)) := (Real.rpow_mul_natCast hu (1/3:ℝ) 3).symm
    _ = u := by norm_num

def realRadicals : CubicCardano750.RealRadicals (E:=ℝ) where
  sqrt := fun x hx => ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.mul_self_sqrt hx⟩
  cbrt := ordinary_positive_cuberoot

theorem concrete_roots (q : ℕ) (hq : (750:ℝ)^3≤ (q:ℝ)) :
    Nonempty (CubicActualConjugates750.CubicRoots q Complex.ofReal (fun z : ℂ => ‖z‖)) :=
  CubicActualConjugates750.construct_cubic_packet realRadicals q hq
    Complex.ofReal realEmbedding conj (fun z : ℂ => ‖z‖) complexMagnitude
    Complex.I actualComplexOps

end CubicConcreteRoots
end
end

/- Source module: ConcreteMinorSandwich. -/
section

noncomputable section
namespace CubicConcreteMinorSandwich
open Finset
open CubicOrderCore (C norm mul pow)
open CubicActualRootValues (alphaOne alphaTwo alphaError)
open CubicActualConjugates750 (CubicRoots)
open CubicExponentialCentering (ExpLaws)
open CubicSameActualMinor (minorAt)
open CubicClosedNormLink (centeredAt)
open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree)
open CubicArchArgumentBridge (geometricG)
open CubicActualMajorant (partialExp gapThreshold)
open CubicCompletePermutations (completePerms)

theorem complexExpLaws : ExpLaws Complex.exp where
  zero := Complex.exp_zero
  add := fun x y => Complex.exp_add x y

private theorem fac_nat (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fac,Nat.factorial_succ,ih,Nat.mul_comm]

private theorem range_sum_eq {A : Type} [AddCommMonoid A] (f : ℕ→A) (n : ℕ) :
    ((List.range n).map f).sum=∑ j ∈ Finset.range n,f j := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]

theorem partial_real (x : ℝ) (n : ℕ) :
    partialExp x n=∑ j ∈ Finset.range (n+1),x^j/(j.factorial:ℝ) := by
  unfold partialExp
  rw [range_sum_eq]
  simp only [CubicFactorialCauchy.ecoef,fac_nat,div_eq_mul_inv]

theorem partial_complex (x : ℂ) (n : ℕ) :
    partialExp x n=∑ j ∈ Finset.range (n+1),x^j/(j.factorial:ℂ) := by
  unfold partialExp
  rw [range_sum_eq]
  simp only [CubicFactorialCauchy.ecoef,fac_nat,div_eq_mul_inv]

theorem actualTaylor :
    CubicDeterminantLimit.TaylorHypothesis (fun z : ℂ => ‖z‖) Complex.exp := by
  intro z ε he
  obtain ⟨N,hN⟩ := CubicConcreteTaylor.complex_taylor_at z ε he
  exact ⟨N,fun n hn => by simpa only [partial_complex] using hN n hn⟩

theorem actualRealMajorant : CubicCanonicalArchMajorant.ScalarMajorant Real.exp where
  nonnegative := fun x => (Real.exp_pos x).le
  monotone := fun _ _ h => Real.exp_le_exp_of_le h
  taylor_upper := fun x hx n => by
    rw [partial_real]
    exact CubicConcreteTaylor.real_minor_exp_weight x hx (n+1)

def ellAt (s : Int) (w : ℂ) : ℂ :=
  CubicConcreteLogAlgebra.smallEll Complex.log (s:ℂ) w
def corrAt (p q : Int) (m : Nat) : ℂ :=
  (Real.log ((p:ℝ)^3 * ((q:ℝ)^m)⁻¹) : ℂ)
def lambdaAt (p q : Int) (m : Nat) (w : ℂ) : ℂ :=
  CubicConcreteLogAlgebra.smallLambda Complex.log (p:ℂ) w (corrAt p q m)

private theorem corr_exp (p q : Int) (m : Nat) (hp : 0< p) (hq : 0< q) :
    Complex.exp (corrAt p q m)=(p:ℂ)^3*((q:ℂ)^m)⁻¹ := by
  have pR : (0:ℝ)< (p:ℝ) := by exact_mod_cast hp
  have qR : (0:ℝ)< (q:ℝ) := by exact_mod_cast hq
  have h : 0 < (p:ℝ)^3 * ((q:ℝ)^m)⁻¹ :=
    mul_pos (pow_pos pR 3) (inv_pos.mpr (pow_pos qR m))
  unfold corrAt
  rw [CubicConcreteTaylor.exp_on_real,Real.exp_log h] <;> simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_intCast]

theorem correction_norm_matches_root_scale (p q : Int) (m : Nat) (t : ℝ)
    (hq : 0< q) (hpq : q< p) (cube : (q:ℝ)=t^3)
    (eq : p*p*p-p+q=q^m) :
    ‖corrAt p q m‖=Real.log ((p:ℝ)^3*((t^m)^3)⁻¹) := by
  have qr : (0:ℝ)< (q:ℝ) := by exact_mod_cast hq
  have pr : (q:ℝ)< (p:ℝ) := by exact_mod_cast hpq
  have eqr : (p:ℝ)*(p:ℝ)*(p:ℝ)-(p:ℝ)+(q:ℝ)=(q:ℝ)^m := by exact_mod_cast eq
  have growth : (q:ℝ)^m< (p:ℝ)^3 := by nlinarith
  have ratio : 1< (p:ℝ)^3*((q:ℝ)^m)⁻¹ := by
    rw [←div_eq_mul_inv]
    exact (lt_div_iff₀ (pow_pos qr _)).mpr (by simpa only [one_mul] using growth)
  have c0 := (Real.log_pos ratio).le
  unfold corrAt
  rw [Complex.norm_of_nonneg c0]
  have matchPow : (q:ℝ)^m=(t^m)^3 := by rw [cube,←pow_mul,←pow_mul,Nat.mul_comm 3 m]
  rw [matchPow]

theorem embedding_value_at_the_same_unit (p q s : Int) (m : Nat) (U : C) (w : ℂ)
    (hp : 0< p) (hq : 0< q) (hs : s=1∨s= -1)
    (he : p*p*p-p+q=q^m) (even : m%2=0)
    (hw : w*w*w-w+(q:ℂ)=0)
    (hu : CubicOrderCore.mul q ⟨p,-1,0⟩ U=CubicOrderCore.pow q ⟨-s,1,0⟩ m) :
    Complex.exp (ellAt s w)=alphaTwo q s w ∧
    Complex.exp (lambdaAt p q m w)=alphaError p q m w ∧
    Complex.exp ((m:ℂ)*ellAt s w-lambdaAt p q m w)=alphaOne q U w := by
  have pC : (p:ℂ)≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have qC : (q:ℂ)≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have H : (p:ℂ)*(p:ℂ)*(p:ℂ)-(p:ℂ)+(q:ℂ)=(q:ℂ)^m := by exact_mod_cast he
  obtain ⟨w0,wm,wp⟩ := CubicConcreteLogAlgebra.root_shifts_nonzero q s w qC hs hw
  have psub : (p:ℂ)-w≠ 0 := by
    intro e
    have sw : (p:ℂ)=w := sub_eq_zero.mp e
    rw [sw,hw] at H
    exact pow_ne_zero m qC H.symm
  have mw : (1-(s:ℂ)*w⁻¹)*w=w-(s:ℂ) := by
    rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ w0,mul_one]
  have aw : (1+(s:ℂ)*w⁻¹)*w=w+(s:ℂ) := by
    rw [add_mul,one_mul,mul_assoc,inv_mul_cancel₀ w0,mul_one]
  have pw : (1-w*(p:ℂ)⁻¹)*(p:ℂ)=(p:ℂ)-w := by
    rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ pC,mul_one]
  have hm : 1-(s:ℂ)*w⁻¹≠ 0 := by
    intro h
    rw [h,zero_mul] at mw
    exact wm mw.symm
  have ha : 1+(s:ℂ)*w⁻¹≠ 0 := by
    intro h
    rw [h,zero_mul] at aw
    exact wp aw.symm
  have hpp : 1-w*(p:ℂ)⁻¹≠ 0 := by
    intro h
    rw [h,zero_mul] at pw
    exact psub pw.symm
  have t := CubicConcreteLogAlgebra.log_unit_second_equals_alpha q s w qC hs hw
    Complex.exp Complex.log complexExpLaws (Complex.exp_log hm) (Complex.exp_log ha)
  have l := CubicConcreteLogAlgebra.log_error_equals_alpha_error p q m w (corrAt p q m) pC
    Complex.exp Complex.log complexExpLaws (Complex.exp_log hpp) (corr_exp p q m hp hq)
  exact ⟨t,l,CubicConcreteLogAlgebra.log_ratio_equals_alpha_one p q s m U w
    (ellAt s w) (lambdaAt p q m w) Complex.exp complexExpLaws hw even hu t l⟩

def measureAt {K L R S : Nat} (hL : 0< L) (p q s : Int) (m : Nat)
    (ctr : ℂ) (cols : Fin (K*L)→Fin R×Fin S) (w : ℂ) : ℝ :=
  ‖centeredAt hL Complex.exp (ellAt s w) (lambdaAt p q m w) ctr m cols‖

def upperAt (K L R S a b : Nat) (p q s : Int) (m : Nat)
    (radius V : ℝ) (w : ℂ) : ℝ :=
  (fac (K*L):ℝ)*(V*(radius^160000)^((List.finRange (K*L)).map rowDegree).sum*
    Real.exp (radius^160000*(‖ellAt s w‖*
      ((m:ℝ)*geometricG a b K L R+geometricG a b K L S)))*
    Real.exp (radius^(82400*(K*L))*(‖lambdaAt p q m w‖*geometricG a b K L R)))

private theorem scaled_three_compare (G B X Y Z U V W : ℝ)
    (g0 : 0≤ G) (b0 : 0≤ B) (x0 : 0≤ X) (y0 : 0≤ Y) (z0 : 0≤ Z)
    (lower : 1≤ B*(X*Y*Z)) (hx : G*X≤ U) (hy : G*Y≤ V) (hz : G*Z≤ W) :
    G^3≤ B*(U*V*W) := by
  have u0 := (mul_nonneg g0 x0).trans hx
  have v0 := (mul_nonneg g0 y0).trans hy
  have hXY := mul_le_mul hx hy (mul_nonneg g0 y0) u0
  have hXYZ := mul_le_mul hXY hz (mul_nonneg g0 z0) (mul_nonneg u0 v0)
  calc
    _ = G^3*1 := by rw [mul_one]
    _ ≤ G^3*(B*(X*Y*Z)) := mul_le_mul_of_nonneg_left lower (pow_nonneg g0 3)
    _ = B*((G*X)*(G*Y)*(G*Z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hXYZ b0

theorem concrete_selected_minor_sandwich {K L R S : Nat}
    (hK : 0< K) (hL : 0< L) (hR : 0< R) (hS : 0< S)
    (q : ℕ) (p s H : Int) (m : Nat)
    (q750 : (750:ℝ)^3≤ (q:ℝ)) (hp : 0< p)
    (qodd : (q:Int)%2=1) (sign : s=1∨s= -1)
    (eq : p*p*p-p+(q:Int)=(q:Int)^m) (even : m%2=0)
    (divides : p-s=(q:Int)*H)
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*(S:Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (ctr : ℂ) (radius : ℝ) (r1 : 1< radius) :
    ∃ U : C, CubicOrderCore.mul (q:Int) ⟨p,-1,0⟩ U=CubicOrderCore.pow (q:Int) ⟨-s,1,0⟩ m ∧
      CubicOrderCore.norm (q:Int) U=1 ∧
    ∃ roots : CubicRoots q Complex.ofReal (fun w : ℂ => ‖w‖),
      ∀ (cols : Fin (K*L)→Fin R×Fin S), Function.Injective cols →
      ∀ V : ℝ, 0≤ V →
      (∀ v∈completePerms (K*L),
        ((List.finRange (K*L)).map (fun i=>
          ‖CubicCanonicalArchMajorant.centerW m ctr cols (v.fn i)‖^(rowDegree i)*
            (fac (rowDegree i):ℝ)⁻¹)).prod≤ V) →
      minorAt hL q s U m cols roots.x≠ 0 →
      ∃ D : Nat, b*D< a*(K*L)*L*S ∧
        1≤ (q:ℝ)^(2*D)*
          (measureAt hL p (q:Int) s m ctr cols roots.x*
           measureAt hL p (q:Int) s m ctr cols roots.y*
           measureAt hL p (q:Int) s m ctr cols roots.z) ∧
        (∀ w : ℂ, radius^(gapThreshold (K*L))*measureAt hL p (q:Int) s m ctr cols w
          ≤ upperAt K L R S a b p (q:Int) s m radius V w) ∧
        (radius^(gapThreshold (K*L)))^3≤ (q:ℝ)^(2*D)*
          (upperAt K L R S a b p (q:Int) s m radius V roots.x*
           upperAt K L R S a b p (q:Int) s m radius V roots.y*
           upperAt K L R S a b p (q:Int) s m radius V roots.z) := by
  have qR : (0:ℝ)< (q:ℝ) := lt_of_lt_of_le (by norm_num) q750
  have qN : 0< q := by exact_mod_cast qR
  have qI : 0< (q:Int) := by exact_mod_cast qN
  have qC : (q:ℂ)≠ 0 := by exact_mod_cast (ne_of_gt qN)
  have intInj : Function.Injective (fun n : Int => (n:ℂ)) := by
    intro x y h
    exact Int.cast_injective (show (x:ℂ)=(y:ℂ) from h)
  have natInj : Function.Injective (fun n : Nat => (n:ℂ)) := by
    intro x y h
    exact Nat.cast_injective (show (x:ℂ)=(y:ℂ) from h)
  have two : (2:ℂ)≠ 0 := by norm_num
  obtain ⟨U,_,unitEq,_,normU,_,_⟩ := CubicOrderCore.integral_unit_packet
    p (q:Int) s H m (ne_of_gt qI) eq sign divides even
  obtain ⟨roots⟩ := CubicConcreteRoots.concrete_roots q q750
  refine ⟨U,unitEq,normU,roots,?_⟩
  intro cols inj V hv poly nz
  have value (w : ℂ) (hw : w*w*w-w+(q:ℂ)=0) :
      Complex.exp (ellAt s w)=alphaTwo (q:Int) s w ∧
      Complex.exp ((m:ℂ)*ellAt s w-lambdaAt p (q:Int) m w)=alphaOne (q:Int) U w := by
    have hw' : w*w*w-w+((q:Int):ℂ)=0 := by simpa only [Int.cast_natCast] using hw
    have x := embedding_value_at_the_same_unit p (q:Int) s m U w hp qI sign eq even hw' unitEq
    exact ⟨x.1,x.2.2⟩
  have X := value roots.x roots.rx
  have Y := value roots.y roots.ry
  have Z := value roots.z roots.rz
  obtain ⟨D,cap,lower⟩ := CubicClosedNormLink.same_centered_minor_norm_lower
    hK hL hR hS q s U m cols inj a b ha hb shape roots.x roots.y roots.z
    intInj qC qodd sign roots.rx roots.ry roots.rz roots.v1 roots.v2 roots.v3 normU nz
    (ellAt s roots.x) (ellAt s roots.y) (ellAt s roots.z)
    (lambdaAt p (q:Int) m roots.x) (lambdaAt p (q:Int) m roots.y) (lambdaAt p (q:Int) m roots.z)
    ctr Complex.exp complexExpLaws _ CubicConcreteRoots.complexMagnitude two natInj
    X.2 Y.2 Z.2 X.1 Y.1 Z.1
  have upper (w : ℂ) :
      radius^(gapThreshold (K*L))*measureAt hL p (q:Int) s m ctr cols w
        ≤ upperAt K L R S a b p (q:Int) s m radius V w := by
    have up := CubicCanonicalArchMajorant.canonical_centered_arch_bound hK hL hR hS
      cols inj a b ha hb shape (fun z : ℂ => ‖z‖) CubicConcreteRoots.complexMagnitude
      Complex.exp complexExpLaws actualTaylor Real.exp actualRealMajorant m (ellAt s w)
      (lambdaAt p (q:Int) m w) ctr two natInj radius V r1 hv poly
    exact up
  refine ⟨D,cap,lower,upper,?_⟩
  exact scaled_three_compare _ _ _ _ _ _ _ _
    (pow_nonneg (le_of_lt (lt_trans zero_lt_one r1)) _)
    (pow_nonneg qR.le _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    lower (upper roots.x) (upper roots.y) (upper roots.z)

private theorem signed_array_real_map {n : Nat} (coef : Fin n→Fin n→Int)
    (phase r w : Fin n→Nat) (u a : ℝ) (ps : List (CubicPermutationWindow.SignedPermutation n)) :
    Complex.ofRealHom (CubicCanonicalNorm.signedArrayValue coef phase r w u a ps)=
      CubicCanonicalNorm.signedArrayValue coef phase r w
        (Complex.ofRealHom u) (Complex.ofRealHom a) ps := by
  simp only [CubicCanonicalNorm.signedArrayValue,map_list_sum,map_list_prod,
    List.map_map,Function.comp_def,Function.comp_apply,map_mul,map_pow,map_intCast]

theorem real_minor_map {K L R S : Nat} (hL : 0< L) (q s : Int) (U : C)
    (m : Nat) (cols : Fin (K*L)→Fin R×Fin S) (w : ℝ) :
    Complex.ofReal (minorAt hL q s U m cols w)=minorAt hL q s U m cols (Complex.ofReal w) := by
  change Complex.ofRealHom (minorAt hL q s U m cols w)=
    minorAt hL q s U m cols (Complex.ofRealHom w)
  have A1 : Complex.ofRealHom (alphaOne q U w)=alphaOne q U (Complex.ofRealHom w) := by
    exact CubicScalarEmbedding.map_evalInt Complex.ofReal CubicConcreteRoots.realEmbedding
      (CubicOrderCore.pow q U 3) w
  have A2 : Complex.ofRealHom (alphaTwo q s w)=alphaTwo q s (Complex.ofRealHom w) := by
    simp only [alphaTwo,map_mul,map_pow,map_sub,map_inv₀,map_neg,map_intCast]
  rw [CubicSameActualMinor.equivalent_signed_minor_at hL q s U m cols w,
    CubicSameActualMinor.equivalent_signed_minor_at hL q s U m cols (Complex.ofRealHom w),
    signed_array_real_map,A1,A2]

theorem concrete_choose_same_minor {K L R S2 : Nat}
    (hK : 0< K) (hL : 0< L) (hR : 0< R)
    (q : Nat) (p s H : Int) (m : Nat)
    (q750 : (750:ℝ)^3≤ (q:ℝ)) (hp : 0< p)
    (qodd : (q:Int)%2=1) (sign : s=1∨s= -1)
    (eq : p*p*p-p+(q:Int)=(q:Int)^m) (even : m%2=0)
    (divides : p-s=(q:Int)*H)
    (hms : S2≤ m) (hcard : (K-1)*L< R*S2)
    (a b : Nat) (ha : 0< a) (hb : 0< b)
    (shape : (b:Int)^2*((R:Int)*((S2+L-1:Nat):Int))< 36*(a:Int)^2*((K:Int)*(L:Int)))
    (ctr : ℂ) (radius V : ℝ) (r1 : 1< radius) (hv : 0≤ V)
    (poly : ∀ (cols : Fin (K*L)→Fin R×Fin (S2+L-1)), Function.Injective cols →
      ∀ v∈completePerms (K*L),
        ((List.finRange (K*L)).map (fun i=>
          ‖CubicCanonicalArchMajorant.centerW m ctr cols (v.fn i)‖^(rowDegree i)*
            (fac (rowDegree i):ℝ)⁻¹)).prod≤ V) :
    ∃ U : C, CubicOrderCore.mul (q:Int) ⟨p,-1,0⟩ U=CubicOrderCore.pow (q:Int) ⟨-s,1,0⟩ m ∧
      CubicOrderCore.norm (q:Int) U=1 ∧
      ∃ roots : CubicRoots q Complex.ofReal (fun w : ℂ => ‖w‖),
      ∃ cols : Fin (K*L)→Fin R×Fin (S2+L-1), Function.Injective cols ∧
      minorAt hL q s U m cols roots.x≠ 0 ∧
      ∃ D : Nat, b*D< a*(K*L)*L*(S2+L-1) ∧
        1≤ (q:ℝ)^(2*D)*
          (measureAt hL p (q:Int) s m ctr cols roots.x*
           measureAt hL p (q:Int) s m ctr cols roots.y*
           measureAt hL p (q:Int) s m ctr cols roots.z) ∧
        (radius^(gapThreshold (K*L)))^3≤ (q:ℝ)^(2*D)*
          (upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.x*
           upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.y*
           upperAt K L R (S2+L-1) a b p (q:Int) s m radius V roots.z) := by
  have S2pos : 0< S2 := by
    cases S2 with
    | zero => simp at hcard
    | succ d => exact Nat.zero_lt_succ _
  have Spos : 0< S2+L-1 := by omega
  obtain ⟨U,unitEq,normU,roots,allCols⟩ := concrete_selected_minor_sandwich
    hK hL hR Spos q p s H m q750 hp qodd sign eq even divides a b ha hb shape ctr radius r1
  have qR : (0:ℝ)< (q:ℝ) := lt_of_lt_of_le (by norm_num) q750
  have qNZ : ((q:Int):ℝ)≠ 0 := by simpa only [Int.cast_natCast] using qR.ne'
  have rroot : (-roots.u)*(-roots.u)*(-roots.u)-(-roots.u)+((q:Int):ℝ)=0 := by
    push_cast <;> nlinarith [roots.uCubic]
  have u1 : 1< roots.u := lt_of_le_of_lt (by linarith [roots.tmin]) roots.tl
  have sr : (s:ℝ)=1∨(s:ℝ)= -1 := by
    rcases sign with hs|hs
    · left; exact_mod_cast hs
    · right; exact_mod_cast hs
  have two : (2:ℝ)≠ 0 := by norm_num
  have natInj : Function.Injective (fun n : Nat => (n:ℝ)) := by
    intro i j h
    exact Nat.cast_injective (show (i:ℝ)=(j:ℝ) from h)
  have er := CubicActualRootValues.unit_at_root (q:Int) p s m U (-roots.u) rroot unitEq
  have U0 : CubicOrderCore.evalInt U (-roots.u)≠ 0 := by
    intro z
    rw [z,mul_zero] at er
    exact pow_ne_zero m (CubicConcreteLogAlgebra.root_shifts_nonzero
      (q:Int) s (-roots.u) qNZ sign rroot).2.1 er.symm
  have A0 : alphaOne (q:Int) U (-roots.u)≠ 0 := by
    unfold alphaOne
    rw [CubicOrderCore.evalInt_pow _ _ _ rroot]
    exact pow_ne_zero 3 U0
  have rat := CubicActualRootValues.real_alpha_ratio_cross (q:Int) s roots.u rroot sign qNZ
  obtain ⟨cols,inj,nonzeroReal⟩ := CubicActualRankAndCoefficients.actual_laurent_minor_complete hL
    (alphaOne (q:Int) U (-roots.u)) (alphaTwo (q:Int) s (-roots.u))
    roots.u (s:ℝ) m R S2 two natInj A0 u1 sr rat hms hcard
  have nonzero : minorAt hL q s U m cols roots.x≠ 0 := by
    intro z
    have em := real_minor_map hL (q:Int) s U m cols (-roots.u)
    rw [←roots.anchored,z] at em
    exact nonzeroReal (Complex.ofReal_injective (em.trans Complex.ofReal_zero.symm))
  obtain ⟨D,cap,lower,_,comp⟩ := allCols cols inj V hv (poly cols inj) nonzero
  exact ⟨U,unitEq,normU,roots,cols,inj,nonzero,D,cap,lower,comp⟩

end CubicConcreteMinorSandwich
end
end

/- Source module: CubicPlain840LogBounds. -/
section

noncomputable section
namespace CubicPlain840LogBounds
open CubicConcreteMinorSandwich

theorem complex_log1p_inv {z : ℂ} (hz : ‖z‖<1) :
    ‖Complex.log (1+z)‖≤‖z‖*(1-‖z‖)⁻¹ := by
  let u : ℝ := ‖z‖
  have h : 0< 1-u := sub_pos.mpr hz
  have id : u*(1-u)⁻¹=(u^2*(1-u)⁻¹/2+u)+u^2*(1-u)⁻¹/2 := by
    field_simp [h.ne'] <;> ring
  have h0 : 0≤ u^2*(1-u)⁻¹/2 := by positivity
  have hl := Complex.norm_log_one_add_le hz
  change ‖Complex.log (1+z)‖≤ u^2*(1-u)⁻¹/2+u at hl
  change ‖Complex.log (1+z)‖≤ u*(1-u)⁻¹
  rw [id]
  linarith only [hl,h0]

theorem complex_log1p_at_scale {z : ℂ} {A : ℝ} (hz : ‖z‖≤ A) (hA : A< 1) :
    ‖Complex.log (1+z)‖≤ A*(1-A)⁻¹ := by
  have zz := complex_log1p_inv (hz.trans_lt hA)
  refine zz.trans ?_
  have a : 0< 1-A := by linarith
  have b : 0< 1-‖z‖ := by linarith
  have h := (inv_le_inv₀ b a).mpr (by linarith : 1-A≤ 1-‖z‖)
  exact mul_le_mul hz h (inv_nonneg.mpr b.le) ((norm_nonneg z).trans hz)

theorem root_inverse_scale (t : ℝ) (w : ℂ) (ht : 750≤ t) (hw : t-t⁻¹<‖w‖) :
    ‖w⁻¹‖<(1000002/1000000:ℝ)/t := by
  have tp : 0< t := by linarith only [ht]
  have t1 : 1< t := by linarith only [ht]
  have ten : t⁻¹< 1 := by
    rw [inv_eq_one_div,div_lt_iff₀ tp]
    simpa only [one_mul] using t1
  have tw : 0<‖w‖ := by linarith only [hw,t1,ten]
  have t2 := mul_le_mul ht ht (by norm_num : (0:ℝ)≤ 750) tp.le
  have scale : t< (1000002/1000000:ℝ)*(t-t⁻¹) := by
    apply (mul_lt_mul_iff_of_pos_right tp).mp
    have tInv : t⁻¹*t=1 := inv_mul_cancel₀ tp.ne'
    calc
      _ < ((1000002/1000000:ℝ)*(t*t-1)) := by nlinarith only [t2]
      _ = _ := by
        rw [mul_assoc,sub_mul,tInv]
  have tw' := scale.trans (mul_lt_mul_of_pos_left hw (by norm_num))
  rw [norm_inv,inv_eq_one_div]
  apply (div_lt_div_iff₀ tw tp).mpr
  simpa only [one_mul] using tw'

theorem exact_small_ell_bound (s : ℤ) (t : ℝ) (w : ℂ)
    (sgn : s=1∨s= -1) (ht : 750≤ t) (hinv : ‖w⁻¹‖<(1000002/1000000:ℝ)/t) :
    ‖ellAt s w‖<(601/200:ℝ)/t := by
  let A : ℝ := (1000002/1000000:ℝ)/t
  have tp : 0< t := by linarith only [ht]
  have A0 : 0≤ A := by dsimp only [A]; positivity
  have A7 : A< 1/749 := by
    apply (div_lt_iff₀ tp).mpr
    linarith only [ht]
  have A1 : A< 1 := by linarith only [A7]
  have hS : ‖((s:ℤ):ℂ)‖=(1:ℝ) := by rcases sgn with h | h <;> rw [h] <;> norm_num
  have hi : ‖(s:ℂ)*w⁻¹‖≤ A := by simpa only [norm_mul,hS,one_mul] using hinv.le
  have hneg : ‖Complex.log (1-(s:ℂ)*w⁻¹)‖≤ A*(1-A)⁻¹ := by
    simpa only [sub_eq_add_neg] using complex_log1p_at_scale
      (show ‖-((s:ℂ)*w⁻¹)‖≤ A by simpa using hi) A1
  have hpos : ‖Complex.log (1+(s:ℂ)*w⁻¹)‖≤ A*(1-A)⁻¹ := complex_log1p_at_scale hi A1
  have iv : (1-A)⁻¹≤ (749/748:ℝ) := by
    have h := (inv_le_inv₀ (show 0< 1-A by linarith) (by norm_num : 0< (748/749:ℝ))).mpr
      (show (748/749:ℝ)≤ 1-A by linarith only [A7])
    norm_num at h
    exact h
  have e : A*(1-A)⁻¹≤ A*(749/748:ℝ) := mul_le_mul_of_nonneg_left iv A0
  have h2 : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  unfold ellAt CubicConcreteLogAlgebra.smallEll
  calc
    _ ≤ ‖(2:ℂ)*Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := norm_sub_le _ _
    _ = 2*‖Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := by rw [norm_mul,h2]
    _ ≤ 3*(A*(749/748:ℝ)) := by linarith only [hneg,hpos,e]
    _ < (601/200:ℝ)/t := by
      have nm : (3:ℝ)*(1000002/1000000)*(749/748)< 601/200 := by norm_num
      calc
        _ = ((3:ℝ)*(1000002/1000000)*(749/748))/t := by dsimp only [A]; ring
        _ < _ := div_lt_div_of_pos_right nm tp

theorem exact_small_lambda_bound (p q : ℤ) (m : Nat) (w : ℂ) (X : ℝ)
    (Xpos : 0< X) (hz : ‖w*(p:ℂ)⁻¹‖≤ (1000001/1000000:ℝ)*X)
    (Xcap : (1000001/1000000:ℝ)*X≤ 1/100)
    (correction : ‖corrAt p q m‖≤ X) :
    ‖lambdaAt p q m w‖<5*X := by
  let A : ℝ := (1000001/1000000:ℝ)*X
  have A0 : 0≤ A := by dsimp only [A]; positivity
  have ac : A≤ 1/100 := Xcap
  have A1 : A< 1 := by linarith only [ac]
  have hl : ‖Complex.log (1-w*(p:ℂ)⁻¹)‖≤ A*(1-A)⁻¹ := by
    simpa only [sub_eq_add_neg] using complex_log1p_at_scale
      (show ‖-(w*(p:ℂ)⁻¹)‖≤ A by simpa using hz) A1
  have iv : (1-A)⁻¹≤ (100/99:ℝ) := by
    have h := (inv_le_inv₀ (show 0< 1-A by linarith) (by norm_num : 0< (99/100:ℝ))).mpr
      (show (99/100:ℝ)≤ 1-A by linarith only [ac])
    norm_num at h
    exact h
  have bound : A*(1-A)⁻¹≤ A*(100/99:ℝ) := mul_le_mul_of_nonneg_left iv A0
  have h3 : ‖(3:ℂ)‖=(3:ℝ) := by norm_num
  unfold lambdaAt CubicConcreteLogAlgebra.smallLambda
  calc
    _ ≤ ‖(3:ℂ)*Complex.log (1-w*(p:ℂ)⁻¹)‖+‖corrAt p q m‖ := norm_add_le _ _
    _ = 3*‖Complex.log (1-w*(p:ℂ)⁻¹)‖+‖corrAt p q m‖ := by rw [norm_mul,h3]
    _ ≤ 3*(A*(100/99:ℝ))+X := by linarith only [hl,bound,correction]
    _ < 5*X := by
      dsimp only [A]
      nlinarith only [Xpos]

theorem ell_at_real (s : ℤ) (a : ℝ)
    (hs₁ : 0≤ 1-(s:ℝ)*a⁻¹) (hs₂ : 0≤ 1+(s:ℝ)*a⁻¹) :
    ellAt s (a:ℂ)=Complex.ofReal (CubicConcreteLogAlgebra.smallEll Real.log (s:ℝ) a) := by
  unfold ellAt CubicConcreteLogAlgebra.smallEll
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_log hs₁,
    Complex.ofReal_log hs₂,Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_add]

theorem lambda_at_real (p q : ℤ) (m : Nat) (a : ℝ) (hp : 0≤ 1-a*(p:ℝ)⁻¹) :
    lambdaAt p q m (a:ℂ)=Complex.ofReal
      (CubicConcreteLogAlgebra.smallLambda Real.log (p:ℝ) a
        (Real.log ((p:ℝ)^3*((q:ℝ)^m)⁻¹))) := by
  unfold lambdaAt corrAt CubicConcreteLogAlgebra.smallLambda
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_log hp,Complex.ofReal_sub,
    Complex.ofReal_intCast,Complex.ofReal_inv,Complex.ofReal_one,Complex.ofReal_add]

end CubicPlain840LogBounds
end
end

/- Source module: CubicPlain840RealLog. -/
section

namespace CubicPlain840RealLog
open Finset

theorem realLogLaws : CubicDiscreteLogBounds.LogLaws Real.log where
  one := Real.log_one
  multiply := fun _ _ h₁ h₂ => Real.log_mul h₁.ne' h₂.ne'
  monotone := fun _ _ ha hb => Real.log_le_log ha hb
  sub_one_upper := fun _ h => Real.log_le_sub_one_of_pos h

private theorem fac_eq (n : Nat) : CubicLogFactorial.fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CubicLogFactorial.fac,Nat.factorial_succ,ih,Nat.mul_comm]

theorem realExpTermLaw : CubicLogFactorial.ExpTermLaw Real.log Real.exp where
  exp_pos := Real.exp_pos
  log_exp := Real.log_exp
  term_le := fun x hx n => by
    rw [fac_eq,←div_eq_mul_inv]
    exact Real.pow_div_factorial_le_exp x hx n

theorem log_K0_upper : Real.log (11100:ℝ)< 47/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (47/5) (by norm_num) 22)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem log_six_K0_upper : Real.log (66600:ℝ)< 56/5 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (56/5) (by norm_num) 22)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem log_rho_lower : (2557/1000:ℝ)< Real.log (129/10) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  refine lt_of_le_of_lt (CubicConcreteLogEndpoint.exp_split_upper14 _ 4 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [CubicConcreteLogEndpoint.upper14,CubicConcreteLogEndpoint.partial14,
    Finset.sum_range_succ,Nat.factorial_succ]

theorem rho_exp_scale_upper : (129/10:ℝ)< Real.exp (1317/515) := by
  refine lt_of_lt_of_le ?_ (CubicConcreteTaylor.real_minor_exp_weight (1317/515) (by norm_num) 20)
  norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem gamma_exp_endpoint : Real.exp (889/50)< (750:ℝ)^3*(8:ℝ)⁻¹ := by
  refine lt_of_le_of_lt (CubicConcreteLogEndpoint.exp_split_upper14 _ 32 (by decide) (by norm_num) (by norm_num)) ?_
  norm_num [CubicConcreteLogEndpoint.upper14,CubicConcreteLogEndpoint.partial14,
    Finset.sum_range_succ,Nat.factorial_succ]

theorem actual_factorial_correction (K : Nat) (hK : 11100≤ K) :
    Real.log (K:ℝ)-(1501/1000:ℝ) <
      (2*CubicLogFactorial.nsum (fun j=>Real.log (j.factorial:ℝ)) K)*
        (((K:ℝ)*((K-1:Nat):ℝ))⁻¹) := by
  have hn : K-1+1=K := by omega
  have H := CubicLogFactorial.factorial_correction_750 Real.log Real.exp
    realLogLaws realExpTermLaw (K-1) (by omega)
    (by simpa only [div_eq_mul_inv] using log_K0_upper)
  rw [hn] at H
  simpa only [fac_eq,div_eq_mul_inv] using H

noncomputable def smallRadius : ℝ := Real.exp (Real.log (129/10:ℝ)/160000)

theorem smallRadius_greater_one : 1< smallRadius := by
  unfold smallRadius
  apply Real.one_lt_exp_iff.mpr
  apply div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem log_smallRadius : Real.log smallRadius=Real.log (129/10:ℝ)/160000 :=
  Real.log_exp _

theorem smallRadius_first : smallRadius^160000=(129/10:ℝ) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  have h : (160000:ℝ)*(Real.log (129/10:ℝ)/160000)=Real.log (129/10:ℝ) := by ring
  push_cast
  rw [h,Real.exp_log (by norm_num)]

theorem smallRadius_second (N : Nat) :
    smallRadius^(82400*N)=Real.exp ((103/200:ℝ)*(N:ℝ)*Real.log (129/10:ℝ)) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

end CubicPlain840RealLog
end

/- Source module: Cubic590RootScales. -/
section

noncomputable section
namespace Cubic590RootScales

open scoped ComplexConjugate

open CubicConcreteMinorSandwich
open CubicPlain840LogBounds (complex_log1p_at_scale exact_small_lambda_bound)

abbrev Roots (q : Nat) :=
  CubicThresholdConjugates.ThresholdRoots (590:ℝ) q Complex.ofReal (fun z : ℂ=>‖z‖)

theorem actual_roots_590 (q : Nat) (hq : (590:ℝ)^3≤ (q:ℝ)) : Nonempty (Roots q) :=
  CubicThresholdConjugates.construct_threshold_packet CubicConcreteRoots.realRadicals 590 (by norm_num) q hq
    Complex.ofReal CubicConcreteRoots.realEmbedding conj
    (fun z : ℂ=>‖z‖) CubicConcreteRoots.complexMagnitude Complex.I CubicConcreteRoots.actualComplexOps

theorem actual_root_parameter {q : Nat} (roots : Roots q) :
    (159503/25000:ℝ)< Real.log (q:ℝ)/3 ∧ Real.log (q:ℝ)=3*Real.log roots.t := by
  have e : Real.log (q:ℝ)=3*Real.log roots.t := by
    rw [←roots.tCube,Real.log_pow]
    norm_num
  have x := Cubic590RealScalars.real_log_threshold_lower.trans_le
    (Real.log_le_log (by norm_num : 0< (590:ℝ)) roots.tmin)
  exact ⟨by rw [e]; linarith only [x],e⟩

theorem root_inverse_scale (t : ℝ) (w : ℂ) (ht : 590≤ t) (hw : t-t⁻¹<‖w‖) :
    ‖w⁻¹‖<(1000003/1000000:ℝ)/t := by
  have tp : 0< t := by linarith only [ht]
  have t1 : 1< t := by linarith only [ht]
  have ten : t⁻¹< 1 := by
    rw [inv_eq_one_div,div_lt_iff₀ tp]
    simpa only [one_mul] using t1
  have tw : 0<‖w‖ := by linarith only [hw,t1,ten]
  have t2 := mul_le_mul ht ht (by norm_num : (0:ℝ)≤ 590) tp.le
  have scale : t< (1000003/1000000:ℝ)*(t-t⁻¹) := by
    apply (mul_lt_mul_iff_of_pos_right tp).mp
    have tInv : t⁻¹*t=1 := inv_mul_cancel₀ tp.ne'
    calc
      _ < ((1000003/1000000:ℝ)*(t*t-1)) := by nlinarith only [t2]
      _ = _ := by
        rw [mul_assoc,sub_mul,tInv]
  have tw' := scale.trans (mul_lt_mul_of_pos_left hw (by norm_num))
  rw [norm_inv,inv_eq_one_div]
  apply (div_lt_div_iff₀ tw tp).mpr
  simpa only [one_mul] using tw'

theorem exact_small_ell_bound (s : ℤ) (t : ℝ) (w : ℂ)
    (sgn : s=1∨s= -1) (ht : 590≤ t) (hinv : ‖w⁻¹‖<(1000003/1000000:ℝ)/t) :
    ‖ellAt s w‖<(1503/500:ℝ)/t := by
  let A : ℝ := (1000003/1000000:ℝ)/t
  have tp : 0< t := by linarith only [ht]
  have A0 : 0≤ A := by dsimp only [A]; positivity
  have A7 : A< 1/589 := by
    apply (div_lt_iff₀ tp).mpr
    linarith only [ht]
  have A1 : A< 1 := by linarith only [A7]
  have hS : ‖((s:ℤ):ℂ)‖=(1:ℝ) := by rcases sgn with h | h <;> rw [h] <;> norm_num
  have hi : ‖(s:ℂ)*w⁻¹‖≤ A := by simpa only [norm_mul,hS,one_mul] using hinv.le
  have hneg : ‖Complex.log (1-(s:ℂ)*w⁻¹)‖≤ A*(1-A)⁻¹ := by
    simpa only [sub_eq_add_neg] using complex_log1p_at_scale
      (show ‖-((s:ℂ)*w⁻¹)‖≤ A by simpa using hi) A1
  have hpos : ‖Complex.log (1+(s:ℂ)*w⁻¹)‖≤ A*(1-A)⁻¹ := complex_log1p_at_scale hi A1
  have iv : (1-A)⁻¹≤ (589/588:ℝ) := by
    have h := (inv_le_inv₀ (show 0< 1-A by linarith) (by norm_num : 0< (588/589:ℝ))).mpr
      (show (588/589:ℝ)≤ 1-A by linarith only [A7])
    norm_num at h
    exact h
  have e : A*(1-A)⁻¹≤ A*(589/588:ℝ) := mul_le_mul_of_nonneg_left iv A0
  have h2 : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  unfold ellAt CubicConcreteLogAlgebra.smallEll
  calc
    _ ≤ ‖(2:ℂ)*Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := norm_sub_le _ _
    _ = 2*‖Complex.log (1-(s:ℂ)*w⁻¹)‖ + ‖Complex.log (1+(s:ℂ)*w⁻¹)‖ := by rw [norm_mul,h2]
    _ ≤ 3*(A*(589/588:ℝ)) := by linarith only [hneg,hpos,e]
    _ < (1503/500:ℝ)/t := by
      have nm : (3:ℝ)*(1000003/1000000)*(589/588)< 1503/500 := by norm_num
      calc
        _ = ((3:ℝ)*(1000003/1000000)*(589/588))/t := by dsimp only [A]; ring
        _ < _ := div_lt_div_of_pos_right nm tp

theorem exact_root_upper_logs {q : Nat} (roots : Roots q)
    (p s : Int) (m : Nat) (qp : (q:Int)< p) (hs : s=1∨s= -1)
    (hm : 14≤ m) (he : p*p*p-p+(q:Int)=(q:Int)^m)
    (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
    ‖ellAt s w‖<(1503/500:ℝ)/roots.t ∧
    ‖lambdaAt p (q:Int) m w‖<5*roots.t/(roots.t^m) ∧
    ‖lambdaAt p (q:Int) m w‖<(1/1000:ℝ) := by
  let t := roots.t
  let u := roots.u
  have ht : (590:ℝ)≤ t := roots.tmin
  have tpos : 0< t := by linarith only [ht]
  have t1 : 1< t := by linarith only [ht]
  have htu : t< u := roots.tl
  have upos : 0< u := tpos.trans htu
  have qube : t^3=(q:ℝ) := roots.tCube
  have q1 : (1:ℝ)< (q:ℝ) := by
    rw [←qube]
    exact one_lt_pow₀ t1 (by decide)
  have q0 : (0:ℝ)< (q:ℝ) := lt_trans zero_lt_one q1
  have pq : (q:ℝ)< (p:ℝ) := by exact_mod_cast qp
  have pp : (0:ℝ)< (p:ℝ) := q0.trans pq
  have eqC := congrArg (fun n : Int => (n:ℝ)) he
  push_cast at eqC
  have eqR : (p:ℝ)^3-p=(q:ℝ)^m-q := by nlinarith only [eqC]
  obtain ⟨pLo,pHi⟩ := CubicRootAndPowerBounds.cubic_p_window
    (p:ℝ) (q:ℝ) t m tpos q1 pq qube.symm eqR
  have ueq : u^3-u=t^3 := by nlinarith only [roots.uCubic,qube]
  have uLoHi := CubicRootAndPowerBounds.cubic_u_window t u tpos upos ueq
  have ub : u< (1000001/1000000:ℝ)*t := by
    have sq : (590:ℝ)*590≤ t*t := mul_le_mul ht ht (by norm_num) tpos.le
    have du : (3*t)⁻¹< (1/1000000:ℝ)*t := by
      rw [inv_eq_one_div]
      apply (div_lt_iff₀ (by positivity : 0< 3*t)).mpr
      nlinarith only [sq]
    linarith only [du,uLoHi.2]
  have hcase : ‖w‖=u∨‖w‖*‖w‖=u*u-1 := by
    rcases hw with rfl|rfl|rfl
    · exact Or.inl roots.mag_real_root
    · exact Or.inr roots.mag_upper2
    · exact Or.inr roots.mag_lower2
  have wm := CubicRootAndPowerBounds.root_modulus_window t u ‖w‖ t1 htu (norm_nonneg w) hcase
  have ell := exact_small_ell_bound s t w hs ht
    (root_inverse_scale t w ht wm.1)
  let X := t/(t^m)
  have tpow0 : 0< t^m := pow_pos tpos _
  have tpow1 : 1< t^m := one_lt_pow₀ t1 (by omega)
  have X0 : 0< X := div_pos tpos tpow0
  have tpower : t^14≤ t^m := pow_le_pow_right₀ t1.le hm
  have xs : X≤ 1/(590:ℝ)^13 := calc
    _ ≤ t/t^14 := div_le_div_of_nonneg_left tpos.le (pow_pos tpos _) tpower
    _ = 1/(t^13) := by
      rw [show t^14=t^13*t by rw [pow_succ]]
      field_simp [tpos.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ht _)
  have Xsmall : (1000001/1000000:ℝ)*X≤ 1/100 := by
    have e := mul_le_mul_of_nonneg_left xs (show (0:ℝ)≤ 1000001/1000000 by norm_num)
    exact e.trans (by norm_num)
  have wps : ‖w*(p:ℂ)⁻¹‖≤ (1000001/1000000:ℝ)*X := by
    rw [norm_mul,norm_inv,Complex.norm_intCast,abs_of_pos pp,←div_eq_mul_inv]
    calc
      _ ≤ ‖w‖/t^m := div_le_div_of_nonneg_left (norm_nonneg _) tpow0 pLo.le
      _ ≤ u/t^m := div_le_div_of_nonneg_right wm.2 tpow0.le
      _ ≤ ((1000001/1000000:ℝ)*t)/t^m := div_le_div_of_nonneg_right ub.le tpow0.le
      _ = _ := by unfold X; ring
  have qpow : (q:ℝ)^m=(t^m)^3 := by
    rw [←qube,←pow_mul,←pow_mul,Nat.mul_comm 3 m]
  have corr_id := correction_norm_matches_root_scale p (q:Int) m t
    (by exact_mod_cast q0) qp (by simpa only [Int.cast_natCast] using qube.symm) he
  have tl : (2:ℝ)< t*t^m := by
    have ee := mul_lt_mul_of_pos_left tpow1 tpos
    rw [mul_one] at ee
    linarith only [ee,ht]
  have c := CubicRootAndPowerBounds.real_correction_bound Real.log
    CubicPlain840RealLog.realLogLaws (p:ℝ) (q:ℝ) t m t1 pLo pHi tpow1 tl q0 pq
    (by rw [←qpow]; exact eqR)
  have c0 : ‖corrAt p (q:Int) m‖≤ X := by
    rw [corr_id]
    dsimp only [X]
    rw [div_eq_mul_inv]
    exact c.2.le
  have lam := exact_small_lambda_bound p (q:Int) m w X X0 wps Xsmall c0
  have lam' : ‖lambdaAt p (q:Int) m w‖<5*t/t^m := by simpa only [X,mul_div_assoc] using lam
  have sm : 5*X< (1/1000:ℝ) := by
    have bb := mul_le_mul_of_nonneg_left xs (show (0:ℝ)≤ 5 by norm_num)
    exact bb.trans_lt (by norm_num)
  exact ⟨ell,lam',lam.trans sm⟩

end Cubic590RootScales
end
end

/- Source module: CubicVerifiedGammaFromRoots. -/
section
local instance (priority := 2000) cubicBoundOfNat3 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicGamma750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicRootAndPowerBounds
local instance cubicBoundNatCast66 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast67 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem integral_norm_sandwich (q N : Int) (gamma s u v : E)
    (g1 : 1< gamma) (sgn : s=1∨ s= -1) (u0 : 0≤ u) (un : gamma*(u*u)=1)
    (vlow : 1-u≤ v) (vhigh : v≤ 1+u)
    (rootNorm : (N:E)=(gamma-s)*(v*v)) (divides : q∣ N) :
    (q:E)≤ (N:E) ∧ (N:E)< 8*gamma := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have g0 := Preorder.lt_trans one g1
  have u1 : u< 1 := by
    by_cases h : u< 1
    · exact h
    · have ul : 1≤ u := by grind only
      have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right ul u0
      rw [Lean.Grind.Semiring.one_mul] at a
      have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ ul a) (Preorder.le_of_lt g0)
      rw [un,Lean.Grind.Semiring.mul_one] at b
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le g1 b))
  have v0 : 0< v := by grind only
  have v2 : v< 2 := by grind only
  have n0 : 0< gamma-s := by rcases sgn with a|a <;> rw [a] <;> grind only
  have n2 : gamma-s< 2*gamma := by rcases sgn with a|a <;> rw [a] <;> grind only
  have vp := Lean.Grind.OrderedRing.mul_pos v0 v0
  have dv := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left v2 v0
  have d2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right v2 (show (0:E)< 2 by grind only)
  have v4 : v*v< 4 := by grind only
  have z0 : (0:E)< (N:E) := by rw [rootNorm]; exact Lean.Grind.OrderedRing.mul_pos n0 vp
  have N0 : (0:Int)< N := Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast (R:=E) 0 N
    (by simpa only [Lean.Grind.Ring.intCast_zero] using z0)
  have d := Int.le_of_dvd N0 divides
  have dlo : (q:E)≤ (N:E) := by
    have nn : 0≤ N-q := by omega
    have toN := Int.toNat_of_nonneg nn
    have pos : (0:E)≤ ((N-q).toNat:E) := Lean.Grind.OrderedRing.natCast_nonneg
    rw [←Lean.Grind.Ring.intCast_natCast,toN,Lean.Grind.Ring.intCast_sub] at pos
    grind only
  refine ⟨dlo,?_⟩
  rw [rootNorm]
  have a := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right n2 vp
  have b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left v4 (Lean.Grind.OrderedRing.mul_pos (show (0:E)< 2 by grind only) g0)
  grind only

theorem real_log_branches_nonzero (log : E→ E) (h : LogLaws log) (t u : E)
    (t0 : 0< t) (u1 : 1< u) (u2 : u+1< 2*t) :
    t⁻¹ < 2*log (1+u⁻¹)-log (1-u⁻¹) ∧
      t⁻¹ < -(2*log (1-u⁻¹)-log (1+u⁻¹)) := by
  let r := u⁻¹
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have u0 := Preorder.lt_trans one u1
  have r0 : 0< r := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr u0
  have r1 : r< 1 := by
    apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right u0).mp
    rw [Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt u0),Lean.Grind.Semiring.one_mul]
    exact u1
  have i : r*u=1 := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt u0)
  have ir := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  have a := log_positive_perturbation_lower log h r (Preorder.le_of_lt r0)
  have b := h.sub_one_upper (1-r) (by grind only)
  have bp : log (1-r)≤ -r := by grind only
  have p : 0< 1+r := by grind only
  have ap : 0< log (1+r) := Preorder.lt_of_lt_of_le
    (Lean.Grind.OrderedRing.mul_pos r0 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr p)) a
  have t2 : t⁻¹< 2*r*(1+r)⁻¹ := by
    apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (Lean.Grind.OrderedRing.mul_pos p
      (Lean.Grind.OrderedRing.mul_pos t0 u0))).mp
    have j := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt p)
    have lhs : t⁻¹*((1+r)*(t*u))=u+1 := by
      calc
        _ = (t⁻¹*t)*(u+r*u) := by grind only
        _ = _ := by rw [ir,i,Lean.Grind.Semiring.one_mul]
    have rhs : 2*r*(1+r)⁻¹*((1+r)*(t*u))=2*t := by
      calc
        _ = (2*t)*(r*u)*((1+r)⁻¹*(1+r)) := by grind only
        _ = _ := by rw [i,j,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_one]
    rwa [lhs,rhs]
  have t3 : t⁻¹< 2*r := by
    apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (Lean.Grind.OrderedRing.mul_pos t0 u0)).mp
    have lx : t⁻¹*(t*u)=u := by rw [←Lean.Grind.Semiring.mul_assoc,ir,Lean.Grind.Semiring.one_mul]
    have rx : 2*r*(t*u)=2*t := by
      calc
        _ = (2*t)*(r*u) := by grind only
        _ = _ := by rw [i,Lean.Grind.Semiring.mul_one]
    rw [lx,rx]
    grind only
  change t⁻¹ < 2*log (1+r)-log (1-r) ∧ t⁻¹ < -(2*log (1-r)-log (1+r))
  constructor <;> grind only

theorem m_from_integral_unit_size (log exp : E→ E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m : Nat) (t q gamma ell lam : E) (t750 : (750:E)≤ t) (eqt : q=t^3)
    (g1 : 1< gamma) (normCap : q< 8*gamma)
    (endGamma : exp (889*(50:E)⁻¹)< (750:E)^3*(8:E)⁻¹)
    (ellUpper : ell< 601*(200:E)⁻¹*t⁻¹) (ellLower : -ell< 601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤ (1000:E)⁻¹) (lamLower : -lam≤ (1000:E)⁻¹)
    (eq : 3*log gamma=(m:E)*ell-lam∨ 3*log gamma=-((m:E)*ell-lam)) :
    13300< m := by
  let c : E := 889*(50:E)⁻¹
  let d : E := 601*(200:E)⁻¹
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have eight : (0:E)< 8 := by grind only
  have p750 : (0:E)< 750 := by grind only
  have t0 := Preorder.lt_of_lt_of_le p750 t750
  have gamma0 := Preorder.lt_trans one g1
  have f50 : (0:E)< 50 := by grind only
  have f200 : (0:E)< 200 := by grind only
  have f1000 : (0:E)< 1000 := by grind only
  have i50 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt f50)
  have i200 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt f200)
  have i1000 := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt f1000)
  have tcube : (750:E)^3≤ t^3 := by
    rcases PartialOrder.le_iff_lt_or_eq.mp t750 with l|r
    · exact Preorder.le_of_lt (cube_increasing 750 t (Preorder.le_of_lt p750) t0 l)
    · rw [r]
      exact IsPreorder.le_refl _
  have mc := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right tcube
    (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr eight))
  have nq : q*(8:E)⁻¹< gamma := (Lean.Grind.Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ eight).mpr
    (by simpa only [Lean.Grind.CommSemiring.mul_comm gamma 8] using normCap)
  have expG : exp c≤ gamma :=
    Preorder.le_of_lt (Preorder.lt_trans (Preorder.lt_of_lt_of_le endGamma mc)
      (by simpa only [eqt] using nq))
  have lc := h.monotone _ _ (he.exp_pos c) expG
  rw [he.log_exp] at lc
  have em : 3*log gamma≤ (m:E)*(d*t⁻¹)+(1000:E)⁻¹ := by
    have mn : 0≤ (m:E) := Lean.Grind.OrderedRing.natCast_nonneg
    have hi := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellUpper) mn
    have lo := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt ellLower) mn
    rcases eq with p|p <;> rw [p] <;> grind only
  have start : 3*c-(1000:E)⁻¹≤ (m:E)*d*t⁻¹ := by grind only
  have coeff : 0< 3*c-(1000:E)⁻¹ := by unfold c; grind only
  have v := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right start (Preorder.le_of_lt t0)
  have it := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt t0)
  rw [Lean.Grind.Semiring.mul_assoc, it, Lean.Grind.Semiring.mul_one] at v
  have w := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left t750 (Preorder.le_of_lt coeff)
  have exactMargin : (13300:E)*d< (3*c-(1000:E)⁻¹)*750 := by
    unfold c d
    grind only
  have fin := Preorder.lt_of_lt_of_le exactMargin (IsPreorder.le_trans _ _ _ w v)
  have d0 : 0< d := Lean.Grind.OrderedRing.mul_pos (by grind only) (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr f200)
  have th := (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right d0).mp fin
  exact Lean.Grind.OrderedRing.lt_of_natCast_lt_natCast (R:=E) 13300 m
    (by simpa only [Lean.Grind.Semiring.natCast_eq_ofNat 13300] using th)

end CubicGamma750

namespace CubicUnitGammaBridge

open Lean.Grind Std CubicGamma750 CubicOrderCore CubicScalarEmbedding CubicFiniteMagnitude CubicMagnitudeLimit
  CubicDiscreteLogBounds CubicLogFactorial
local instance cubicBoundNatCast68 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast69 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem eval_shift {A : Type} [Lean.Grind.Field A] (U : C) (s : Int) (x : A) :
    evalInt (sub U (scalar s)) x=evalInt U x-(s:A) := by
  simp only [evalInt,evalAt,sub,scalar,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_zero]
  grind only

theorem eval_one {A : Type} [Lean.Grind.Field A] (x : A) : evalInt (scalar 1) x=1 := by
  simp only [evalInt,evalAt,scalar,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.add_zero]

theorem mag_sign (mag : F→ E) (hm : Magnitude mag) (s : Int) (hs : s=1∨ s= -1) :
    mag (s:F)=1 := by
  rcases hs with eq|eq
  · rw [eq,Lean.Grind.Ring.intCast_one,hm.one]
  · rw [eq,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,mag_neg mag hm,hm.one]

omit [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E] in
theorem cubic_norm_with_pair (q : Int) (U : C) (xr : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E)
    (p1 : φ xr+y+z=0) (p2 : φ xr*y+φ xr*z+y*z= -1) (p3 : φ xr*y*z= -(q:F))
    (pair : evalInt U y*evalInt U z=φ (mag (evalInt U y)*mag (evalInt U y))) :
    (norm q U:E)=evalInt U xr*(mag (evalInt U y)*mag (evalInt U y)) := by
  apply hf.inj
  rw [hf.int,hf.mul,map_evalInt φ hf,←pair]
  have t := evalInt_norm q U (φ xr) y z p1 p2 p3
  rw [←Lean.Grind.Semiring.mul_assoc,t]

theorem actual_unit_norm_cap (q s : Int) (U : C) (r : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (sgn : s=1∨ s= -1) (uN : norm q U=1) (dv : q∣ norm q (sub U (scalar s)))
    (g1 : 1< evalInt U r) :
    (q:E)< 8*evalInt U r := by
  let un := evalInt U r
  let im : F := evalInt U y
  let u : E := mag im
  let v : E := mag (im-(s:F))
  have unorm := cubic_norm_with_pair q U r y z φ hf mag p1 p2 p3 (pair U)
  rw [uN,Lean.Grind.Ring.intCast_one] at unorm
  have nsv := cubic_norm_with_pair q (sub U (scalar s)) r y z φ hf mag p1 p2 p3
    (pair (sub U (scalar s)))
  rw [eval_shift,eval_shift] at nsv
  have vUpper : v≤ 1+u := by
    have e := hm.sum_le im (-(s:F))
    rw [mag_neg mag hm,mag_sign mag hm s sgn] at e
    unfold v u
    have id : im-(s:F)=im+(-(s:F)) := by grind only
    rw [id,Lean.Grind.Semiring.add_comm 1]
    exact e
  have vLower : 1-u≤ v := by
    have e := hm.sum_le (-(im-(s:F))) im
    have id : -(im-(s:F))+im=(s:F) := by grind only
    rw [id,mag_sign mag hm s sgn,mag_neg mag hm] at e
    change 1≤ v+u at e
    grind only
  have sValue : (s:E)=1∨ (s:E)= -1 := by
    rcases sgn with a|a
    · exact Or.inl (by rw [a,Lean.Grind.Ring.intCast_one])
    · exact Or.inr (by rw [a,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one])
  obtain ⟨lo,hi⟩ := integral_norm_sandwich q (norm q (sub U (scalar s))) un (s:E) u v
    g1 sValue (hm.nonnegative _) unorm.symm vLower vUpper nsv dv
  exact Preorder.lt_of_le_of_lt lo hi

theorem actual_unit_or_inverse_gamma (q s : Int) (U V : C) (r : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (sgn : s=1∨ s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣ norm q (sub U (scalar s))) (dV : q∣ norm q (sub V (scalar s)))
    (Up : 0< evalInt U r) (Unt : evalInt U r≠ 1) :
    ∃ G : E,1< G ∧ (q:E)< 8*G ∧ (G=evalInt U r∨ G=(evalInt U r)⁻¹) := by
  by_cases l : 1< evalInt U r
  · exact ⟨evalInt U r,l,actual_unit_norm_cap q s U r y z φ hf mag hm p1 p2 p3 pair sgn utu dU l,Or.inl rfl⟩
  · have n := norm_mul q U V
    rw [inv,utu,Int.one_mul] at n
    have nV : norm q V=1 := by
      rw [←n]
      simp only [CubicOrderCore.norm,CubicOrderCore.scalar]
      grind only
    have u1 : evalInt U r< 1 := by grind only
    have en := evalInt_mul q U V r rEq
    rw [inv,eval_one] at en
    have b : evalInt V r=(evalInt U r)⁻¹ := by
      have e := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt Up)
      grind only
    have v1 : 1< evalInt V r := by
      rw [b]
      have uv := (Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt 1 1 Up).mpr
        (by simpa only [Lean.Grind.Semiring.one_mul] using u1)
      simpa only [Lean.Grind.Semiring.one_mul] using uv
    exact ⟨evalInt V r,v1,actual_unit_norm_cap q s V r y z φ hf mag hm p1 p2 p3 pair sgn nV dV v1,Or.inr b⟩

theorem cubic_gamma_actual_m_bound (q s : Int) (m : Nat) (U V : C) (r t ell lam : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (realLog realExp : E→ E) (hL : LogLaws realLog) (hE : ExpTermLaw realLog realExp)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (sgn : s=1∨ s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣ norm q (sub U (scalar s))) (dV : q∣ norm q (sub V (scalar s)))
    (Up : 0< evalInt U r) (Unt : evalInt U r≠ 1) (head : realExp ((m:E)*ell-lam)=(evalInt U r)^3)
    (t750 : (750:E)≤ t) (eqt : (q:E)=t^3)
    (endGamma : realExp (889*(50:E)⁻¹)< (750:E)^3*(8:E)⁻¹)
    (ellUpper : ell< 601*(200:E)⁻¹*t⁻¹) (ellLower : -ell< 601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤ (1000:E)⁻¹) (lamLower : -lam≤ (1000:E)⁻¹) :
    13300< m := by
  obtain ⟨G,g1,cap,hG⟩ := actual_unit_or_inverse_gamma q s U V r y z φ hf mag hm p1 p2 p3
    pair rEq sgn utu inv dU dV Up Unt
  have logarithm : (m:E)*ell-lam=3*realLog (evalInt U r) := by
    simpa only [hE.log_exp,log_pow realLog hL _ Up 3,Lean.Grind.Semiring.natCast_eq_ofNat] using congrArg realLog head
  have form : 3*realLog G=(m:E)*ell-lam∨ 3*realLog G= -((m:E)*ell-lam) := by
    rcases hG with e|e
    · apply Or.inl
      rw [e]
      exact logarithm.symm
    · apply Or.inr
      rw [e,log_inverse realLog hL _ Up,logarithm]
      grind only
  exact m_from_integral_unit_size realLog realExp hL hE m t (q:E) G ell lam t750 eqt g1 cap
    endGamma ellUpper ellLower lamUpper lamLower form

end CubicUnitGammaBridge

namespace CubicRealUnit750
open Lean.Grind Std CubicDiscreteLogBounds CubicLogFactorial CubicGamma750 CubicOrderCore CubicConcreteLogAlgebra
local instance cubicBoundNatCast70 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast71 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem signed_real_smallEll (log : E→ E) (h : LogLaws log) (t u : E) (s : Int)
    (hs : s=1∨ s= -1) (t0 : 0< t) (u1 : 1< u) (u2 : u+1< 2*t) :
    t⁻¹< smallEll log (s:E) (-u) ∨ t⁻¹< -(smallEll log (s:E) (-u)) := by
  obtain ⟨a,b⟩ := real_log_branches_nonzero log h t u t0 u1 u2
  have eqp : (1:E)-1*(-u)⁻¹=1+u⁻¹ := by rw [Lean.Grind.Field.inv_neg,Lean.Grind.Semiring.one_mul]; grind only
  have eqm : (1:E)+1*(-u)⁻¹=1-u⁻¹ := by rw [Lean.Grind.Field.inv_neg,Lean.Grind.Semiring.one_mul]; grind only
  rcases hs with p|n
  · apply Or.inl
    unfold smallEll
    rwa [p,Lean.Grind.Ring.intCast_one,eqp,eqm]
  · apply Or.inr
    have sp : (-1:E)*(-u)⁻¹=u⁻¹ := by rw [Lean.Grind.Field.inv_neg]; grind only
    unfold smallEll
    rwa [n,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,sp]

theorem two_power_lower (t : E) (t1 : 1< t) (m : Nat) (m2 : 2≤ m) : t*t≤ t^m := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have t0 := Preorder.lt_trans one t1
  have grow (n : Nat) : 1≤ t^n := by
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact IsPreorder.le_refl _
    | succ n ih =>
      rw [Lean.Grind.Semiring.pow_succ]
      have p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right ih (Preorder.le_of_lt t0)
      rw [Lean.Grind.Semiring.one_mul] at p
      exact Preorder.lt_of_lt_of_le t1 p |> Preorder.le_of_lt
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (grow (m-2)) (Lean.Grind.OrderedRing.mul_nonneg
    (Preorder.le_of_lt t0) (Preorder.le_of_lt t0))
  rw [Lean.Grind.Semiring.mul_one] at a
  have i : t*t=t^2 := by simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  rw [i,←Lean.Grind.Semiring.pow_add,show 2+(m-2)=m by omega] at a
  rwa [←i] at a

theorem real_unit_nontrivial (log exp : E→ E) (h : LogLaws log) (he : ExpTermLaw log exp)
    (m : Nat) (mh : 14≤ m) (t ell lam value : E) (t1 : 1< t)
    (el : t⁻¹< ell∨ t⁻¹< -ell) (l1 : lam≤ 5*t*(t^m)⁻¹) (l2 : -lam≤ 5*t*(t^m)⁻¹)
    (hU : exp ((m:E)*ell-lam)=value^3) : value≠ 1 := by
  intro e
  rw [e,Lean.Grind.Semiring.one_pow] at hU
  have z := congrArg log hU
  rw [he.log_exp,h.one] at z
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have five : (0:E)< 5 := by grind only
  have t0 := Preorder.lt_trans one t1
  have p0 := pow_pos_explicit t t0 m
  have d := two_power_lower t t1 m (by omega)
  have pBound : 5*t*(t^m)⁻¹≤ 5*t⁻¹ := by
    apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right p0).mp
    have i := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt p0)
    have j := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt t0)
    have p : ((5:E)*t⁻¹)*(t*t)≤ (5*t⁻¹)*t^m :=
      Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left d (Preorder.le_of_lt
        (Lean.Grind.OrderedRing.mul_pos five (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr t0)))
    have f : ((5:E)*t⁻¹)*(t*t)=5*t := by
      calc
        _ = 5*t*(t⁻¹*t) := by grind only
        _ = _ := by rw [j,Lean.Grind.Semiring.mul_one]
    rw [f] at p
    rw [Lean.Grind.Semiring.mul_assoc,i,Lean.Grind.Semiring.mul_one]
    exact p
  have m5 : (5:E)< (m:E) := by
    simpa only [Lean.Grind.Semiring.natCast_eq_ofNat] using Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R:=E) 5 m (by omega)
  have m0 := Preorder.lt_trans five m5
  have tiny := Preorder.lt_of_le_of_lt pBound
    (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right m5 (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr t0))
  rcases el with p|p
  · have t := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left p m0
    grind only
  · have t := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left p m0
    grind only

theorem even_power_pos (x : E) (xn : x≠ 0) (m : Nat) (even : m%2=0) : 0< x^m := by
  have pn (k : Nat) : x^k≠ 0 := by
    induction k with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; exact Ne.symm Lean.Grind.Field.zero_ne_one
    | succ k ih =>
      rw [Lean.Grind.Semiring.pow_succ]
      intro e
      exact (Lean.Grind.Field.of_mul_eq_zero e).elim ih xn
  have split : m=m/2+m/2 := by omega
  have p : x^m=x^(m/2)*x^(m/2) := by rw [←Lean.Grind.Semiring.pow_add,←split]
  rw [p]
  rcases LinearOrder.trichotomy 0 (x^(m/2)) with a|b|c
  · exact Lean.Grind.OrderedRing.mul_pos a a
  · exact False.elim (pn _ b.symm)
  · exact Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg c c

theorem actual_real_unit_positive (p q s : Int) (m : Nat) (U : C) (u : E)
    (u1 : 1< u) (p0 : 0< (p:E)) (s1 : s=1∨ s= -1) (even : m%2=0)
    (eq0 : (-u)*(-u)*(-u)-(-u)+(q:E)=0)
    (unit : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m) :
    0< evalInt U (-u) := by
  have h := congrArg (fun A=>evalInt A (-u)) unit
  rw [evalInt_mul q _ _ _ eq0,evalInt_pow q _ _ eq0] at h
  have i1 : evalInt ⟨p,-1,0⟩ (-u)=(p:E)+u := by
    simp only [evalInt,evalAt,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero]
    grind only
  have i2 : evalInt ⟨-s,1,0⟩ (-u)=-u-(s:E) := by
    simp only [evalInt,evalAt,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero]
    grind only
  rw [i1,i2] at h
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have n : -u-(s:E)< 0 := by
    rcases s1 with a|a
    · rw [a,Lean.Grind.Ring.intCast_one]; grind only
    · rw [a,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one]; grind only
  have ppos := even_power_pos (-u-(s:E)) (Preorder.ne_of_lt n) m even
  rw [←h] at ppos
  have pos : 0< (p:E)+u := by grind only
  apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_left pos).mp
  simpa only [Lean.Grind.Semiring.mul_zero] using ppos

end CubicRealUnit750

namespace CubicGammaCeilingBridge
open Lean.Grind Std CubicGamma750 CubicRealUnit750 CubicUnitGammaBridge CubicRootAndPowerBounds
  CubicDiscreteLogBounds CubicLogFactorial CubicScalarEmbedding CubicOrderCore CubicFiniteMagnitude
  CubicConcreteLogAlgebra
local instance cubicBoundNatCast72 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast73 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem m_threshold_from_real_cubic_unit (p q s : Int) (m : Nat) (U V : C) (u t lam : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (realLog realExp : E→ E) (hL : LogLaws realLog) (hE : ExpTermLaw realLog realExp)
    (p1 : φ (-u)+y+z=0) (p2 : φ (-u)*y+φ (-u)*z+y*z= -1) (p3 : φ (-u)*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : (-u)*(-u)*(-u)-(-u)+(q:E)=0) (sgn : s=1∨ s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣ norm q (sub U (scalar s))) (dV : q∣ norm q (sub V (scalar s)))
    (hU : mul q ⟨p,-1,0⟩ U=pow q ⟨-s,1,0⟩ m)
    (p0 : 0< (p:E)) (u1 : 1< u) (m14 : 14≤ m) (even : m%2=0)
    (t750 : (750:E)≤ t) (eqt : (q:E)=t^3) 
    (endGamma : realExp (889*(50:E)⁻¹)< (750:E)^3*(8:E)⁻¹)
    (head : realExp ((m:E)*smallEll realLog (s:E) (-u)-lam)=(evalInt U (-u))^3)
    (ellUpper : smallEll realLog (s:E) (-u)< 601*(200:E)⁻¹*t⁻¹)
    (ellLower : -(smallEll realLog (s:E) (-u))< 601*(200:E)⁻¹*t⁻¹)
    (lamUpper : lam≤ (1000:E)⁻¹) (lamLower : -lam≤ (1000:E)⁻¹)
    (lamUpReal : lam≤ 5*t*(t^m)⁻¹) (lamLowReal : -lam≤ 5*t*(t^m)⁻¹) :
    13300< m := by
  have one := Lean.Grind.OrderedRing.zero_lt_one (R:=E)
  have t2 : (2:E)< t := Preorder.lt_of_lt_of_le (by grind only) t750
  have t1 : 1< t := Preorder.lt_trans (by grind only) t2
  have t0 := Preorder.lt_trans one t1
  have u0 := Preorder.lt_trans one u1
  have eu : u^3-u=t^3 := by
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul] at eqt ⊢
    grind only
  have uU := (cubic_u_window t u t0 u0 eu).2
  have three : (0:E)< 3 := by grind only
  have z0 := Lean.Grind.OrderedRing.mul_pos three t0
  have w1 : 1< (3:E)*t := by grind only
  have w2 : ((3:E)*t)⁻¹< 1 := by
    apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right z0).mp
    rwa [Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt z0),Lean.Grind.Semiring.one_mul]
  have ux : u+1< 2*t := by grind only
  have ell := signed_real_smallEll realLog hL t u s sgn t0 u1 ux
  have ut0 := actual_real_unit_positive p q s m U u u1 p0 sgn even rEq hU
  have ut1 := real_unit_nontrivial realLog realExp hL hE m m14 t _ lam _ t1 ell lamUpReal lamLowReal head
  exact cubic_gamma_actual_m_bound q s m U V (-u) t _ lam y z φ hf mag hm realLog realExp hL hE
    p1 p2 p3 pair rEq sgn utu inv dU dV ut0 ut1 head t750 eqt endGamma ellUpper ellLower lamUpper lamLower

end CubicGammaCeilingBridge
end

/- Source module: Cubic645GammaNorm. -/
section
local instance (priority := 2000) cubicBoundOfNat4 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicGamma750

open Lean.Grind Std
local instance cubicBoundIntCast74 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem integral_norm_sandwich_two (q N : Int) (gamma s u v : E)
    (q128 : (128:E)≤ (q:E))
    (g1 : 1< gamma) (sgn : s=1∨ s= -1) (u0 : 0≤ u) (un : gamma*(u*u)=1)
    (vlow : 1-u≤ v) (vhigh : v≤ 1+u)
    (rootNorm : (N:E)=(gamma-s)*(v*v)) (divides : q∣ N) :
    (q:E)≤ (N:E) ∧ (N:E)< 2*gamma := by
  obtain ⟨lo,coarse⟩ := integral_norm_sandwich q N gamma s u v
    g1 sgn u0 un vlow vhigh rootNorm divides
  have g16 : (16:E)< gamma := by grind only
  have g0 : 0< gamma := Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one g1
  have u4 : (4:E)*u< 1 := by
    by_cases h : (4:E)*u< 1
    · exact h
    · have h1 : (1:E)≤ (4:E)*u := by grind only
      have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h1
        (Lean.Grind.OrderedRing.mul_nonneg (show (0:E)≤ 4 by grind only) u0)
      rw [Lean.Grind.Semiring.one_mul] at m
      have m2 : (1:E)≤ (4*u)*(4*u) := IsPreorder.le_trans _ _ _ h1 m
      have b := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left m2 (Preorder.le_of_lt g0)
      rw [Lean.Grind.Semiring.mul_one] at b
      have e : gamma*((4*u)*(4*u))=(16:E)*(gamma*(u*u)) := by grind only
      rw [e,un,Lean.Grind.Semiring.mul_one] at b
      exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le g16 b))
  have v0 : 0< v := by grind only
  have v4 : (4:E)*v< 5 := by
    have e := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left vhigh (show (0:E)≤ 4 by grind only)
    grind only
  have a : 16*(v*v)< (25:E) := by
    have p : 0< (4:E)*v := Lean.Grind.OrderedRing.mul_pos (by grind only) v0
    have v5 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right v4 p
    have f := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left v4 (show (0:E)< 5 by grind only)
    grind only
  have gm : 0< gamma-s := by rcases sgn with x|x <;> rw [x] <;> grind only
  have gp : gamma-s≤ gamma+1 := by rcases sgn with x|x <;> rw [x] <;> grind only
  have u := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left a gm
  have u' := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left gp (show (0:E)≤ 25 by grind only)
  have upper : (16:E)*(N:E)< 16*(2*gamma) := by rw [rootNorm]; grind only
  exact ⟨lo,(Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show (0:E)< 16 by grind only)).mp upper⟩

end CubicGamma750

namespace CubicUnitGammaBridge

open Lean.Grind Std CubicGamma750 CubicOrderCore CubicScalarEmbedding CubicFiniteMagnitude CubicMagnitudeLimit
  CubicDiscreteLogBounds CubicLogFactorial
local instance cubicBoundNatCast75 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast76 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem actual_unit_norm_cap_two (q s : Int) (U : C) (r : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (q128 : (128:E)≤ (q:E))
    (sgn : s=1∨ s= -1) (uN : norm q U=1) (dv : q∣ norm q (sub U (scalar s)))
    (g1 : 1< evalInt U r) :
    (q:E)< 2*evalInt U r := by
  let un := evalInt U r
  let im : F := evalInt U y
  let u : E := mag im
  let v : E := mag (im-(s:F))
  have unorm := cubic_norm_with_pair q U r y z φ hf mag p1 p2 p3 (pair U)
  rw [uN,Lean.Grind.Ring.intCast_one] at unorm
  have nsv := cubic_norm_with_pair q (sub U (scalar s)) r y z φ hf mag p1 p2 p3
    (pair (sub U (scalar s)))
  rw [eval_shift,eval_shift] at nsv
  have vUpper : v≤ 1+u := by
    have e := hm.sum_le im (-(s:F))
    rw [mag_neg mag hm,mag_sign mag hm s sgn] at e
    unfold v u
    have id : im-(s:F)=im+(-(s:F)) := by grind only
    rw [id,Lean.Grind.Semiring.add_comm 1]
    exact e
  have vLower : 1-u≤ v := by
    have e := hm.sum_le (-(im-(s:F))) im
    have id : -(im-(s:F))+im=(s:F) := by grind only
    rw [id,mag_sign mag hm s sgn,mag_neg mag hm] at e
    change 1≤ v+u at e
    grind only
  have sValue : (s:E)=1∨ (s:E)= -1 := by
    rcases sgn with a|a
    · exact Or.inl (by rw [a,Lean.Grind.Ring.intCast_one])
    · exact Or.inr (by rw [a,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one])
  obtain ⟨lo,hi⟩ := integral_norm_sandwich_two q (norm q (sub U (scalar s))) un (s:E) u v q128
    g1 sValue (hm.nonnegative _) unorm.symm vLower vUpper nsv dv
  exact Preorder.lt_of_le_of_lt lo hi

theorem actual_unit_or_inverse_gamma_two (q s : Int) (U V : C) (r : E) (y z : F)
    (φ : E→ F) (hf : Embedding φ) (mag : F→ E) (hm : Magnitude mag)
    (p1 : φ r+y+z=0) (p2 : φ r*y+φ r*z+y*z= -1) (p3 : φ r*y*z= -(q:F))
    (pair : ∀ A : C,evalInt A y*evalInt A z=φ (mag (evalInt A y)*mag (evalInt A y)))
    (rEq : r*r*r-r+(q:E)=0) (q128 : (128:E)≤ (q:E)) (sgn : s=1∨ s= -1)
    (utu : norm q U=1) (inv : mul q U V=scalar 1)
    (dU : q∣ norm q (sub U (scalar s))) (dV : q∣ norm q (sub V (scalar s)))
    (Up : 0< evalInt U r) (Unt : evalInt U r≠ 1) :
    ∃ G : E,1< G ∧ (q:E)< 2*G ∧ (G=evalInt U r∨ G=(evalInt U r)⁻¹) := by
  by_cases l : 1< evalInt U r
  · exact ⟨evalInt U r,l,actual_unit_norm_cap_two q s U r y z φ hf mag hm p1 p2 p3 pair q128 sgn utu dU l,Or.inl rfl⟩
  · have n := norm_mul q U V
    rw [inv,utu,Int.one_mul] at n
    have nV : norm q V=1 := by
      rw [←n]
      simp only [CubicOrderCore.norm,CubicOrderCore.scalar]
      grind only
    have u1 : evalInt U r< 1 := by grind only
    have en := evalInt_mul q U V r rEq
    rw [inv,eval_one] at en
    have b : evalInt V r=(evalInt U r)⁻¹ := by
      have e := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt Up)
      grind only
    have v1 : 1< evalInt V r := by
      rw [b]
      have uv := (Lean.Grind.Field.IsOrdered.lt_mul_inv_iff_mul_lt 1 1 Up).mpr
        (by simpa only [Lean.Grind.Semiring.one_mul] using u1)
      simpa only [Lean.Grind.Semiring.one_mul] using uv
    exact ⟨evalInt V r,v1,actual_unit_norm_cap_two q s V r y z φ hf mag hm p1 p2 p3 pair q128 sgn nV dV v1,Or.inr b⟩

end CubicUnitGammaBridge
end

/- Source module: Cubic590Gamma. -/
section

noncomputable section
namespace Cubic590Gamma

open Cubic590RootScales CubicPlain840LogBounds
open CubicConcreteMinorSandwich CubicConcreteLogAlgebra CubicOrderCore

theorem actual_m_threshold {q : Nat} (roots : Roots q) (p s J : ℤ) (m : Nat)
    (qp : (q:Int)< p) (hs : s=1∨s= -1) (hm : 14≤ m) (even : m%2=0)
    (divides : p-s=(q:Int)*J) (he : p*p*p-p+(q:Int)=(q:Int)^m) :
    10856< m := by
  let u := roots.u
  let t := roots.t
  let a : ℝ := -u
  have qt : ((q:Int):ℝ)=t^3 := by simpa only [Int.cast_natCast] using roots.tCube.symm
  have ht : 590≤ t := roots.tmin
  have u1 : 1< u := by linarith only [ht,roots.tl]
  have u0 : 0< u := by linarith only [u1]
  have t1 : 1< t := by linarith only [ht]
  have qR : (0:ℝ)< (q:ℝ) := by rw [←roots.tCube]; exact pow_pos (by linarith only [ht]) _
  have qI : (0:Int)< (q:Int) := by exact_mod_cast qR
  have pI : (0:Int)< p := qI.trans qp
  have p0 : (0:ℝ)< (p:ℝ) := by exact_mod_cast pI
  obtain ⟨U,V,unitEq, UV, normU, dU, dV⟩ :=
    integral_unit_packet p (q:Int) s J m qI.ne' he hs divides even
  have ai : a⁻¹= -(u⁻¹) := inv_neg
  have iv : u⁻¹< 1 := by rw [inv_eq_one_div,div_lt_iff₀ u0]; simpa only [one_mul] using u1
  have iv0 : 0< u⁻¹ := inv_pos.mpr u0
  have hminus : 0≤ 1-(s:ℝ)*a⁻¹ := by
    rw [ai]
    rcases hs with e|e <;> rw [e] <;> norm_num <;> linarith only [iv,iv0]
  have hplus : 0≤ 1+(s:ℝ)*a⁻¹ := by
    rw [ai]
    rcases hs with e|e <;> rw [e] <;> norm_num <;> linarith only [iv,iv0]
  have hP : 0≤ 1-a*(p:ℝ)⁻¹ := by
    have h : a*(p:ℝ)⁻¹< 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr u0) (inv_pos.mpr p0)
    linarith only [h]
  let l := smallEll Real.log (s:ℝ) a
  let b := smallLambda Real.log (p:ℝ) a (Real.log ((p:ℝ)^3*((q:ℝ)^m)⁻¹))
  have anchor : roots.x=(a:ℂ) := roots.anchored
  have hl : ellAt s roots.x=(l:ℂ) := by rw [anchor]; exact ell_at_real s a hminus hplus
  have hb : lambdaAt p (q:Int) m roots.x=(b:ℂ) := by rw [anchor]; exact lambda_at_real p (q:Int) m a hP
  have hx : roots.x*roots.x*roots.x-roots.x+((q:Int):ℂ)=0 := by
    simpa only [Int.cast_natCast] using roots.rx
  have xr : a*a*a-a+((q:Int):ℝ)=0 := by
    change (-u)*(-u)*(-u)-(-u)+((q:Int):ℝ)=0
    push_cast
    nlinarith only [roots.uCubic]
  have values := embedding_value_at_the_same_unit p (q:Int) s m U roots.x pI qI hs he even hx unitEq
  have real_eval : Complex.ofReal (evalInt U a)=evalInt U roots.x := by
    rw [anchor]
    exact CubicScalarEmbedding.map_evalInt Complex.ofReal CubicConcreteRoots.realEmbedding U a
  have head : Real.exp ((m:ℝ)*l-b)=(evalInt U a)^3 := by
    apply Complex.ofReal_injective
    rw [←CubicConcreteTaylor.exp_on_real,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_natCast,←hl,←hb,Complex.ofReal_pow,real_eval]
    simpa only [CubicActualRootValues.alphaOne,evalInt_pow _ _ _ hx] using values.2.2
  have caps := exact_root_upper_logs roots p s m qp hs hm he roots.x (Or.inl rfl)
  have lnorm : |l|<(1503/500:ℝ)/t := by
    change |l|<(1503/500:ℝ)/roots.t
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hl]
    exact caps.1
  have bnorm : |b|<5*t/t^m := by
    change |b|<5*roots.t/roots.t^m
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hb]
    exact caps.2.1
  have bsmall : |b|<(1/1000:ℝ) := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,←hb]
    exact caps.2.2
  have bu : b≤ 5*t*(t^m)⁻¹ :=
    (le_abs_self b).trans ((show |b|<5*t*(t^m)⁻¹ by simpa only [div_eq_mul_inv] using bnorm).le)
  have bl : -b≤ 5*t*(t^m)⁻¹ :=
    (neg_le_abs b).trans ((show |b|<5*t*(t^m)⁻¹ by simpa only [div_eq_mul_inv] using bnorm).le)
  have v1 : Complex.ofReal (-u)+roots.y+roots.z=0 := by
    rw [←anchor]; exact roots.v1
  have v2 : Complex.ofReal (-u)*roots.y+Complex.ofReal (-u)*roots.z+roots.y*roots.z= -1 := by
    rw [←anchor]; exact roots.v2
  have v3 : Complex.ofReal (-u)*roots.y*roots.z= -((q:Int):ℂ) := by
    rw [←anchor]; simpa only [Int.cast_natCast] using roots.v3
  have tp : 0< t := by linarith only [ht]
  have ueq : u^3-u=t^3 := by
    change u^3-u=t^3
    nlinarith only [roots.uCubic,roots.tCube]
  have uHi := (CubicRootAndPowerBounds.cubic_u_window t u tp u0 ueq).2
  have iv3 : ((3:ℝ)*t)⁻¹< 1 := (inv_lt_one₀ (by positivity)).mpr (by linarith only [ht])
  have ux : u+1< 2*t := by linarith only [uHi,iv3,ht]
  have el := CubicRealUnit750.signed_real_smallEll Real.log CubicPlain840RealLog.realLogLaws
    t u s hs tp u1 ux
  have Upos := CubicRealUnit750.actual_real_unit_positive p (q:Int) s m U u u1 p0 hs even xr unitEq
  have Une := CubicRealUnit750.real_unit_nontrivial Real.log Real.exp
    CubicPlain840RealLog.realLogLaws CubicPlain840RealLog.realExpTermLaw m hm t l b (evalInt U a)
    t1 el bu bl head
  have q128 : (128:ℝ)≤ ((q:Int):ℝ) := by
    rw [qt]
    exact le_trans (by norm_num : (128:ℝ)≤ 590^3) (pow_le_pow_left₀ (by norm_num) ht 3)
  obtain ⟨G,g1,gq,choice⟩ := CubicUnitGammaBridge.actual_unit_or_inverse_gamma_two
    (q:Int) s U V a roots.y roots.z Complex.ofReal CubicConcreteRoots.realEmbedding
    (fun w : ℂ=>‖w‖) CubicConcreteRoots.complexMagnitude v1 v2 v3 roots.pair xr q128 hs
    normU UV dU dV Upos Une
  have LogU := congrArg Real.log head
  rw [Real.log_exp,Real.log_pow] at LogU
  push_cast at LogU
  have gm : (3:ℝ)*Real.log G≤ (m:ℝ)*((1503/500:ℝ)/t)+1/1000 := by
    have a1 := mul_le_mul_of_nonneg_left ((le_abs_self l).trans lnorm.le) (Nat.cast_nonneg m)
    have a2 := mul_le_mul_of_nonneg_left ((neg_le_abs l).trans lnorm.le) (Nat.cast_nonneg m)
    have b1 := (le_abs_self b).trans bsmall.le
    have b2 := (neg_le_abs b).trans bsmall.le
    rcases choice with e|e
    · rw [e]; linarith only [LogU,a1,b2]
    · rw [e,Real.log_inv]; linarith only [LogU,a2,b1]
  have ql : Real.log (q:ℝ)≤ Real.log ((2:ℝ)*G) := by
    apply Real.log_le_log qR
    simpa only [Int.cast_natCast] using gq.le
  rw [←roots.tCube,Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠ 0)
    (ne_of_gt (zero_lt_one.trans g1))] at ql
  have tx := Cubic590RealScalars.real_log_threshold_lower.trans_le
    (Real.log_le_log (by norm_num : 0< (590:ℝ)) roots.tmin)
  by_contra! bad
  have bound1 : (m:ℝ)≤ 10856 := by exact_mod_cast bad
  have ell1 : (1503/500:ℝ)/t≤ (1503/500:ℝ)/590 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  have Q : (3:ℝ)*Real.log t≤ 7*(10:ℝ)⁻¹+Real.log G := by
    have logTwo := Cubic645RealScalars.log_two_upper
    norm_num at ql logTwo ⊢
    linarith only [ql,logTwo]
  have M : (3:ℝ)*Real.log G≤ (m:ℝ)*((1503/500:ℝ)/t)+(1000:ℝ)⁻¹ := by
    simpa only [div_eq_mul_inv,one_mul] using gm
  have prod : (m:ℝ)*((1503/500:ℝ)/t)≤ 10856*((1503/500:ℝ)/590) :=
    mul_le_mul bound1 ell1 (by positivity) (by norm_num)
  have e : (10856:ℝ)*(1503/500/590)+1/1000<
      9*(159503/25000)-21/10 := by norm_num
  norm_num at Q M prod e ⊢
  linarith only [Q,M,prod,e,tx]

end Cubic590Gamma
end
end

/- Source module: Cubic590Geometry. -/
section

noncomputable section
namespace Cubic590Geometry

def x0 : ℝ := 159503/25000
def c0 : ℝ := 1451/200
def r0 : ℝ := 53301/10000
def s0 : ℝ := 1297/10000
def rp : ℝ := r0+1/x0
def sp : ℝ := s0+(5:ℝ)/10856

def K (m : ℕ) (x : ℝ) : ℕ := ⌈(m:ℝ)*x/c0⌉₊
def R (x : ℝ) : ℕ := ⌈r0*x⌉₊
def S2 (m : ℕ) : ℕ := ⌈s0*m⌉₊
def S (m : ℕ) : ℕ := S2 m+4

structure Packet (m : ℕ) (x : ℝ) : Prop where
  largeK : 9546< K m x
  largeR : 34< R x
  posS2 : 0< S2 m
  smallS : S m< m
  lowerK : (m:ℝ)*x/c0≤ (K m x:ℝ)
  ceilingK : (K m x:ℝ)< (m:ℝ)*x/c0+1
  predR : (R x:ℝ)-1< r0*x
  upperR : (R x:ℝ)< rp*x
  upperR6 : (R x:ℝ)< 6*x
  upperS : (S m:ℝ)< sp*(m:ℝ)
  upperN : (K m x:ℝ)*5< (m:ℝ)*x
  enoughRank : (K m x-1)*5< R x*S2 m
  exactShape : (193:Int)*(R x:Int)*(S m:Int)< 1000*(K m x:Int)
  density : (R x:ℝ)*(S m:ℝ)< (rp*sp*c0)*(K m x:ℝ)

theorem exact_parameter_geometry (m : ℕ) (x : ℝ) (hm : 10856< m) (hx : x0< x) :
    Packet m x := by
  have hmR : (10856:ℝ)< (m:ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ)< (m:ℝ) := by linarith only [hmR]
  have hx0 : 0< x0 := by norm_num [x0]
  have hxpos := hx0.trans hx
  have hc0 : 0< c0 := by norm_num [c0]
  have hr0 : 0< r0 := by norm_num [r0]
  have hs0 : 0< s0 := by norm_num [s0]
  have hrp : 0< rp := by norm_num [rp,r0,x0]
  have hsp : 0< sp := by norm_num [sp,s0]
  have hmX : (10856:ℝ)*x0< (m:ℝ)*x :=
    (mul_lt_mul_of_pos_right hmR hx0).trans (mul_lt_mul_of_pos_left hx hm0)
  have hKlo : (m:ℝ)*x/c0≤ (K m x:ℝ) := Nat.le_ceil _
  have hKhi : (K m x:ℝ)< (m:ℝ)*x/c0+1 :=
    Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hm0.le hxpos.le) hc0.le)
  have hRlo : r0*x≤ (R x:ℝ) := Nat.le_ceil _
  have hRhi : (R x:ℝ)< r0*x+1 := Nat.ceil_lt_add_one (mul_nonneg hr0.le hxpos.le)
  have hSlo : s0*(m:ℝ)≤ (S2 m:ℝ) := Nat.le_ceil _
  have hShi : (S2 m:ℝ)< s0*(m:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg hs0.le hm0.le)
  have hK' : 9546< K m x := by
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ hc0).mpr
    exact (show (9546:ℝ)*c0< (10856:ℝ)*x0 by norm_num [c0,x0]).trans hmX
  have hR' : 34< R x := by
    apply Nat.lt_ceil.mpr
    exact (show (34:ℝ)< r0*x0 by norm_num [r0,x0]).trans (mul_lt_mul_of_pos_left hx hr0)
  have hS' : 0< S2 m := Nat.ceil_pos.mpr (mul_pos hs0 hm0)
  have smCast : (S m:ℝ)=(S2 m:ℝ)+4 := by simp [S]
  have hRcap : (R x:ℝ)< rp*x := by
    have hd : (1:ℝ)< x/x0 := (lt_div_iff₀ hx0).mpr (by simpa using hx)
    calc
      _ < r0*x+1 := hRhi
      _ < r0*x+x/x0 := by linarith only [hd]
      _ = rp*x := by unfold rp; ring
  have R6 : (R x:ℝ)< 6*x :=
    hRcap.trans (mul_lt_mul_of_pos_right (show rp< 6 by norm_num [rp,x0,r0]) hxpos)
  have hScap : (S m:ℝ)< sp*(m:ℝ) := by
    have e := mul_lt_mul_of_pos_left hmR (show (0:ℝ)< 5/10856 by norm_num)
    have ee : (5:ℝ)< (5:ℝ)/10856*(m:ℝ) := by linarith only [e]
    rw [smCast]
    calc
      _ < s0*(m:ℝ)+5 := by linarith only [hShi]
      _ < s0*(m:ℝ)+((5:ℝ)/10856)*(m:ℝ) := by linarith only [ee]
      _ = sp*(m:ℝ) := by unfold sp; ring
  have hSm : S m< m := by
    have ee := mul_lt_mul_of_pos_right (show sp< (1:ℝ) by norm_num [sp,s0]) hm0
    have hh : (S m:ℝ)< (m:ℝ) := hScap.trans (by simpa using ee)
    exact_mod_cast hh
  have hN : (K m x:ℝ)*5< (m:ℝ)*x := by
    have e : (m:ℝ)*x/c0< (m:ℝ)*x/6 :=
      div_lt_div_of_pos_left (mul_pos hm0 hxpos) (by norm_num) (by norm_num [c0])
    have mx : (30:ℝ)< (m:ℝ)*x :=
      (show (30:ℝ)< (10856:ℝ)*x0 by norm_num [x0]).trans hmX
    linarith only [e,mx,hKhi]
  have enough : (K m x-1)*5< R x*S2 m := by
    have KN : 1≤ K m x := by omega
    have hs : ((K m x-1:Nat):ℝ)=(K m x:ℝ)-1 := by rw [Nat.cast_sub KN]; norm_num
    have e : (5:ℝ)/c0< r0*s0 := by norm_num [c0,r0,s0]
    have hf : r0*x*(s0*(m:ℝ))≤ (R x:ℝ)*(S2 m:ℝ) :=
      mul_le_mul hRlo hSlo (mul_nonneg hs0.le hm0.le) (Nat.cast_nonneg _)
    have f : ((K m x-1:Nat):ℝ)*5< (R x:ℝ)*(S2 m:ℝ) := calc
      _ < ((m:ℝ)*x/c0)*5 := by rw [hs]; linarith only [hKhi]
      _ = ((5:ℝ)/c0)*((m:ℝ)*x) := by ring
      _ < (r0*s0)*((m:ℝ)*x) := mul_lt_mul_of_pos_right e (mul_pos hm0 hxpos)
      _ = (r0*x)*(s0*(m:ℝ)) := by ring
      _ ≤ _ := hf
    exact_mod_cast f
  have mxK : (m:ℝ)*x≤ c0*(K m x:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hc0).mp hKlo
  have hRS : (R x:ℝ)*(S m:ℝ)< (rp*sp*c0)*(K m x:ℝ) := calc
    _ ≤ (rp*x)*(S m:ℝ) := mul_le_mul_of_nonneg_right hRcap.le (Nat.cast_nonneg _)
    _ < (rp*x)*(sp*(m:ℝ)) := mul_lt_mul_of_pos_left hScap (mul_pos hrp hxpos)
    _ = (rp*sp)*((m:ℝ)*x) := by ring
    _ ≤ (rp*sp)*(c0*(K m x:ℝ)) := mul_le_mul_of_nonneg_left mxK (mul_nonneg hrp.le hsp.le)
    _ = _ := by ring
  have Kpos : (0:ℝ)< (K m x:ℝ) := by exact_mod_cast (by omega : 0< K m x)
  have rgeom : (193:ℝ)*(rp*sp*c0)< 1000 := by
    norm_num [rp,sp,r0,s0,c0,x0]
  have realShape : (193:ℝ)*(R x:ℝ)*(S m:ℝ)< 1000*(K m x:ℝ) := calc
    _ = 193*((R x:ℝ)*(S m:ℝ)) := by ring
    _ < 193*((rp*sp*c0)*(K m x:ℝ)) :=
      mul_lt_mul_of_pos_left hRS (by norm_num)
    _ = ((193:ℝ)*(rp*sp*c0))*(K m x:ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right rgeom Kpos
  have shape : (193:Int)*(R x:Int)*(S m:Int)< 1000*(K m x:Int) := by
    exact_mod_cast realShape
  exact ⟨hK',hR',hS',hSm,hKlo,hKhi,by linarith only [hRhi],hRcap,R6,hScap,hN,enough,shape,hRS⟩

end Cubic590Geometry
end
end

/- Source module: Cubic590PortableTangent. -/
section
local instance (priority := 2000) cubicBoundOfNat5 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k
namespace Cubic590PortableTangent
open Lean.Grind Std
local instance cubicBoundNatCast77 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast78 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

structure LogLaws (ln : E→ E) : Prop where
  multiply : ∀ a b,0< a→ 0< b→ ln (a*b)=ln a+ln b
  sub_one_upper : ∀ a,0< a→ ln a≤ a-1

theorem log_tangent (ln : E→ E) (h : LogLaws ln) (u v : E) (up : 0< u) (vp : 0< v) :
    ln v≤ ln u+v*u⁻¹-1 := by
  have zpos := Lean.Grind.OrderedRing.mul_pos vp (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr up)
  have m := h.multiply (v*u⁻¹) u zpos up
  rw [Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt up),Lean.Grind.Semiring.mul_one] at m
  have b := h.sub_one_upper _ zpos
  grind only

theorem quadratic_vertex (B C v : E) (cp : 0< C) :
    B*v-C*v^2≤ B^2*((4*C)⁻¹) := by
  let t := B-2*C*v
  let den := 4*C
  have denp : 0< den := Lean.Grind.OrderedRing.mul_pos (by grind only : (0:E)< 4) cp
  have ic := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt denp)
  have nonneg : 0≤ t*t := by
    by_cases h : 0≤ t
    · exact Lean.Grind.OrderedRing.mul_nonneg h h
    · have e : t< 0 := by grind only
      exact Preorder.le_of_lt (Lean.Grind.OrderedRing.mul_pos_of_neg_of_neg e e)
  have h : B^2-(B*v-C*v^2)*den=t*t := by dsimp only [den,t]; grind only
  change B*v-C*v^2≤ B^2*den⁻¹
  apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right denp).mp
  rw [Lean.Grind.Semiring.mul_assoc,ic,Lean.Grind.Semiring.mul_one]
  grind only

noncomputable def clippedParabolic (B C : E) : E := by
  classical
  exact if B≤ 0 then 0 else if B≤ 2*C then B^2*((4*C)⁻¹) else B-C

theorem clipped_parabolic_max (B C v : E) (Cp : 0< C) (vn : 0≤ v) (v1 : v≤ 1) :
    B*v-C*v^2≤ clippedParabolic B C := by
  classical
  unfold clippedParabolic
  by_cases h : B≤ 0
  · rw [if_pos h]
    have t := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h vn
    have z := Lean.Grind.OrderedRing.mul_nonneg (Preorder.le_of_lt Cp) (Lean.Grind.OrderedRing.mul_nonneg vn vn)
    grind only
  · rw [if_neg h]
    by_cases h₂ : B≤ 2*C
    · rw [if_pos h₂]
      exact quadratic_vertex B C v Cp
    · rw [if_neg h₂]
      have m := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (by grind only : 1+v≤ 2) (Preorder.le_of_lt Cp)
      have a : 0≤ B-C*(1+v) := by grind only
      have t := Lean.Grind.OrderedRing.mul_nonneg (by grind only : 0≤ 1-v) a
      have h := (show B-C-(B*v-C*v^2)=(1-v)*(B-C*(1+v)) by grind only)
      grind only

theorem joint_row_clipped_potential (ln : E→ E) (laws : LogLaws ln)
    (d lin C v u U : E) (dn : 0≤ d) (cp : 0< C)
    (vp : 0< v) (v1 : v≤ 1) (up : 0< u) (logCap : ln u≤ U) :
    2*d*ln v+lin*v-C*v^2 ≤
      2*d*(U-1)+clippedParabolic (lin+2*d*u⁻¹) C := by
  have t := log_tangent ln laws u v up vp
  have e : ln v≤ U+v*u⁻¹-1 := by grind only
  have a := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left e
    (Lean.Grind.OrderedRing.mul_nonneg (by grind only : (0:E)≤ 2) dn)
  have b := clipped_parabolic_max (lin+2*d*u⁻¹) C v cp (Preorder.le_of_lt vp) v1
  grind only

end Cubic590PortableTangent
end

/- Source module: Cubic590Barycentric. -/
section
local instance (priority := 2000) cubicBoundOfNat6 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590Barycentric

open Lean.Grind Std

local instance cubicBoundNatCast79 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast80 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

private theorem pos_nat {n : Nat} (h : 0< n) : (0:F)< (n:F) := by
  simpa only [Lean.Grind.Semiring.natCast_zero] using Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 n h

def blockIndex (K k : Nat) : Nat := (40*k)/(2*K)
def blockRemain (K k : Nat) : Nat := (40*k)%(2*K)
def weight (K k : Nat) : F := (blockRemain K k:F)*((2*K:Nat):F)⁻¹
def scaledLerp (B : Nat→ Int) (K k : Nat) : Int :=
  ((2*K:Nat):Int)*B (blockIndex K k) -
    (blockRemain K k:Int)*B (blockIndex K k) +
      (blockRemain K k:Int)*B (blockIndex K k+1)

theorem canonical_interp_indices (K k : Nat) (hk : k< K) :
    blockIndex K k< 20 ∧ blockRemain K k< 2*K := by
  have w0 : 0< 2*K := by omega
  exact ⟨(Nat.div_lt_iff_lt_mul w0).mpr (by omega),Nat.mod_lt _ w0⟩

theorem canonical_interp_weight (K k : Nat) (hk : k< K) :
    (0:F)≤ weight K k ∧ (weight K k:F)≤ 1 := by
  have w : (0:F)< ((2*K:Nat):F) := pos_nat (by omega)
  have h := (canonical_interp_indices K k hk).2
  have b : (blockRemain K k:F)≤ ((2*K:Nat):F) :=
    Lean.Grind.OrderedRing.natCast_le_natCast_of_le (R:=F) _ _ (by omega)
  constructor
  · exact Lean.Grind.OrderedRing.mul_nonneg Lean.Grind.OrderedRing.natCast_nonneg
      (Preorder.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr w))
  · unfold weight
    apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right w).mp
    rw [Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt w),Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.one_mul]
    exact b

theorem grade_is_barycentric (K k : Nat) (hk : k< K) :
    (k:F)*(K:F)⁻¹=
      (1-weight K k)*((blockIndex K k:F)*(20:F)⁻¹) +
        weight K k*((((blockIndex K k+1:Nat):F))*(20:F)⁻¹) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let J : F := (blockIndex K k:F)
  let Kf : F := (K:F)
  let kf : F := (k:F)
  let T : F := 20
  have K0p : (0:F)< Kf := pos_nat (by omega)
  have Wp : 0< W := pos_nat (by omega)
  have Tp : 0< T := by dsimp only [T]; grind only
  have Dp := Lean.Grind.OrderedRing.mul_pos Wp Tp
  have invK := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt K0p)
  have invW := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt Wp)
  have invT := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt Tp)
  have hw : W=(2:F)*Kf := by
    change ((2*K:Nat):F)=(2:F)*(K:F)
    rw [Lean.Grind.Semiring.natCast_mul]
    simp only [Lean.Grind.Semiring.natCast_eq_ofNat]
  have D : Q+W*J=40*kf := by
    have h := congrArg (fun i : Nat=>(i:F)) (Nat.mod_add_div (40*k) (2*K))
    change (((blockRemain K k)+(2*K)*(blockIndex K k):Nat):F)=((40*k:Nat):F) at h
    dsimp only [Q,W,J,kf]
    rw [Lean.Grind.Semiring.natCast_mul]
    simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_mul] at h
    simpa only [Lean.Grind.Semiring.natCast_eq_ofNat] using h
  have J1 : (((blockIndex K k+1:Nat):F))=J+1 := by
    simp only [Lean.Grind.Semiring.natCast_add,Lean.Grind.Semiring.natCast_one,J]
  rw [J1]
  change kf*Kf⁻¹=(1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  let L := kf*Kf⁻¹
  let R := (1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  change L=R
  have lhs : L*(W*T)=40*kf := by
    rw [hw]
    calc
      _ = ((2:F)*T)*kf*(Kf⁻¹*Kf) := by unfold L; grind only
      _ = _ := by rw [invK,Lean.Grind.Semiring.mul_one]; dsimp only [T]; grind only
  have rhs : R*(W*T)=40*kf := by
    calc
      _ = (W*J+Q*(W⁻¹*W))*(T⁻¹*T) := by unfold R; grind only
      _ = _ := by rw [invW,invT,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.add_comm (W*J) Q,D]
  have M := lhs.trans rhs.symm
  exact IsPartialOrder.le_antisymm _ _
    ((Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))
    ((Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))

theorem scaled_lerp_barycentric (B : Nat→ Int) (K k : Nat) (hk : k< K) :
    (scaledLerp B K k:F)*((2*K:Nat):F)⁻¹=
      (1-weight K k)*(B (blockIndex K k):F) +
        weight K k*(B (blockIndex K k+1):F) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let b : F := (B (blockIndex K k):F)
  let c : F := (B (blockIndex K k+1):F)
  have Wp : 0< W := pos_nat (by omega)
  have i := Lean.Grind.Field.mul_inv_cancel (Preorder.ne_of_gt Wp)
  have h : (scaledLerp B K k:F)=W*b-Q*b+Q*c := by
    simp only [scaledLerp,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_natCast,W,Q,b,c]
  rw [h]
  change (W*b-Q*b+Q*c)*W⁻¹=(1-Q*W⁻¹)*b+(Q*W⁻¹)*c
  calc
    _ = b*(W*W⁻¹)-Q*b*W⁻¹+Q*c*W⁻¹ := by grind only
    _ = _ := by rw [i,Lean.Grind.Semiring.mul_one]; grind only

theorem affine_monotone {θ a b A B : F}
    (θ0 : 0≤ θ) (θ1 : θ≤ 1) (ha : a≤ A) (hb : b≤ B) :
    (1-θ)*a+θ*b≤ (1-θ)*A+θ*B := by
  have o : 0≤ 1-θ := by grind only
  exact OrderedAdd.add_le_add (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ha o)
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hb θ0)

end Cubic590Barycentric
end

/- Source module: Cubic590DiscreteTangentRows. -/
section

namespace Cubic590DiscreteTangentRows
open Cubic590Numeric Cubic645DiscreteRow

def table (r : Fin 3) (i : Nat) : Int :=
  upper r ⟨min i 20, by have h := Nat.min_le_right i 20; omega⟩

theorem table_at_node (r : Fin 3) (j : Nat) (hj : j≤ 20) :
    table r j=upper r ⟨j,by omega⟩ := by
  unfold table
  apply congrArg (upper r)
  apply Fin.ext
  exact Nat.min_eq_left hj

theorem upper_antitone : ∀ (r : Fin 3) (a b : Fin 21), a.val≤ b.val→ upper r b≤ upper r a := by
  decide +kernel

theorem table_antitone (r : Fin 3) : ∀ i j, i≤ j→ table r j≤ table r i := by
  intro i j h
  unfold table
  apply upper_antitone
  exact Nat.le_min_of_le_of_le (Nat.le_trans (Nat.min_le_left i 20) h) (Nat.min_le_right i 20)

theorem zero_nonnegative : ∀ r : Fin 3, 0≤ table r 0 := by
  decide +kernel

theorem actual_trapezoid_num : ∀ r : Fin 3,
    finiteSum 20 (fun i=>table r i+table r (i+1))=trapNum r := by
  decide +kernel

def rowTotal (r : Fin 3) (K : Nat) : Int :=
  finiteSum K (fun k=>lerp (2*K) (table r) (40*k))

theorem scaled_lerp_agreement (r : Fin 3) (K k : Nat) :
    lerp (2*K) (table r) (40*k)=Cubic590Barycentric.scaledLerp (table r) K k := by
  unfold lerp Cubic590Barycentric.scaledLerp Cubic590Barycentric.blockRemain
    Cubic590Barycentric.blockIndex
  grind only

theorem per_row_budget (r : Fin 3) (K : Nat) (hK : 0< K) :
    20*rowTotal r K ≤ (K:Int)^2*trapNum r+40*(K:Int)*(table r 0-table r 20) := by
  have h := lerp_row_budget K 20 hK (table r) (table_antitone r)
  have twenty : ((20:Nat):Int)=20 := by decide
  simp only [twenty,actual_trapezoid_num] at h
  have e : finiteSum K (fun i=>lerp (2*K) (table r) (i*(2*20)))=rowTotal r K := by
    apply finiteSum_congr
    intro i _
    congr 1
    omega
  rw [e] at h
  have d : (20:Int)*((2*(K:Int))*table r 0-(2*(K:Int))*table r 20)=
    40*(K:Int)*(table r 0-table r 20) := by grind only
  rw [d] at h
  simpa only [Int.pow_succ, Int.pow_zero,Int.one_mul] using h

def phaseClass (i : Fin 5) : Fin 3 :=
  ⟨((i.val:Int)-2).natAbs, by have h := i.isLt; omega⟩

theorem phase_class_explicit :
    phaseClass 0=2 ∧ phaseClass 1=1 ∧ phaseClass 2=0 ∧
    phaseClass 3=1 ∧ phaseClass 4=2 := by decide +kernel

def phaseAt (j : Nat) : Fin 3 := phaseClass ⟨j%5,Nat.mod_lt _ (by decide)⟩

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

private theorem fsum_add (n : Nat) (f g : Nat→ Int) :
    finiteSum n (fun i=>f i+g i)=finiteSum n f+finiteSum n g := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun i=>f i+g i),finiteSum_succ n f,finiteSum_succ n g,ih]
    omega

private def term (K k j : Nat) : Int := lerp (2*K) (table (phaseAt j)) (40*k)

private theorem one_phase_block (K n : Nat) :
    finiteSum 5 (fun j=>term K ((n*5+j)/5) ((n*5+j)%5)) =
      term K n 2+2*(term K n 1)+2*(term K n 0) := by
  have e := finiteSum_congr 5 (fun j=>term K ((n*5+j)/5) ((n*5+j)%5)) (term K n)
    (by intro j hj
        have d : (n*5+j)/5=n := by omega
        have m : (n*5+j)%5=j := by omega
        rw [d,m])
  rw [e,finiteSum,show List.range 5=[0,1,2,3,4] by decide]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  have p0 : phaseAt 0=2 := by decide
  have p1 : phaseAt 1=1 := by decide
  have p2 : phaseAt 2=0 := by decide
  have p3 : phaseAt 3=1 := by decide
  have p4 : phaseAt 4=2 := by decide
  simp only [term,p0,p1,p2,p3,p4]
  omega

theorem actual_row_total_identity (K : Nat) :
    ((List.finRange (K*5)).map (fun i=>
      lerp (2*K) (table (phaseAt (i.val%5))) (40*(i.val/5)))).sum =
      rowTotal 0 K+2*rowTotal 1 K+2*rowTotal 2 K := by
  have h := congrArg (fun xs : List Nat=>(xs.map (fun x=>term K (x/5) (x%5))).sum)
    (fin_range_values (K*5))
  simp only [List.map_map,Function.comp_def] at h
  change ((List.finRange (K*5)).map (fun i=>term K (i.val/5) (i.val%5))).sum=
    finiteSum (K*5) (fun x=>term K (x/5) (x%5)) at h
  rw [finiteSum_blocks] at h
  have sub := finiteSum_congr K _ _ (fun n _=>one_phase_block K n)
  rw [sub,fsum_add,fsum_add,finiteSum_scale,finiteSum_scale] at h
  have p0 : phaseAt 0=2 := by decide
  have p1 : phaseAt 1=1 := by decide
  have p2 : phaseAt 2=0 := by decide
  simp only [term,p0,p1,p2] at h
  exact h

theorem phaseAt_exact (j : Nat) :
    (phaseAt j).val=(((j%5:Nat):Int)-2).natAbs := by
  rfl

end Cubic590DiscreteTangentRows
end

/- Source module: Cubic590TangentPotential. -/
section

noncomputable section
namespace Cubic590TangentPotential

open Cubic590Numeric Cubic590DiscreteTangentRows Cubic645DiscreteRow

def phaseMagnitude (r : Fin 3) : ℝ := (r.val:ℝ)
def potential (d τ v : ℝ) : ℝ :=
  2*d*Real.log v+((A:ℝ)*τ-(ca:ℝ))*v-(cb:ℝ)*v^2
def interp (r : Fin 3) (K k : Nat) : ℝ :=
  (lerp (2*K) (table r) (40*k):ℝ)/((2*(K:ℝ))*1000000)

private theorem real_log_laws : Cubic590PortableTangent.LogLaws (E:=ℝ) Real.log :=
  ⟨fun _ _ ap bp => Real.log_mul ap.ne' bp.ne', fun _ ap => Real.log_le_sub_one_of_pos ap⟩

private theorem real_cast_parabolicCap (B : Rat) :
    ((parabolicCap B:Rat):ℝ)=Cubic590PortableTangent.clippedParabolic (B:ℝ) (cb:ℝ) := by
  classical
  have h0 : (B:ℝ)≤ 0 ↔ B≤ 0 := Rat.cast_nonpos
  have h2 : (B:ℝ)≤ 2*(cb:ℝ) ↔ B≤ 2*cb := by
    have e : (((2*cb:Rat)):ℝ)=2*(cb:ℝ) := by
      simp only [Rat.cast_mul,Rat.cast_ofNat]
    rw [←e]
    exact Rat.cast_le
  unfold parabolicCap Cubic590PortableTangent.clippedParabolic
  by_cases z : B≤ 0
  · rw [if_pos z,if_pos (h0.mpr z),Rat.cast_zero]
  · rw [if_neg z,if_neg (fun h=>z (h0.mp h))]
    by_cases q : B≤ 2*cb
    · rw [if_pos q,if_pos (h2.mpr q)]
      simp only [div_eq_mul_inv,Rat.cast_pow,Rat.cast_mul,Rat.cast_inv,Rat.cast_ofNat]
    · rw [if_neg q,if_neg (fun h=>q (h2.mp h)),Rat.cast_sub]

private theorem real_cast_beta (r : Fin 3) (j : Fin 21) :
    ((beta r j:Rat):ℝ)=
      (A:ℝ)*(r.val:ℝ)-(ca:ℝ)+2*((j.val:ℝ)/20)*(((seed r j:ℝ)/100000)⁻¹) := by
  simp only [beta,dNode,seedQ,div_eq_mul_inv,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_inv,Rat.cast_natCast,Rat.cast_ofNat]

theorem real_tangent_certificate (r : Fin 3) (j : Fin 21) :
    2*((j.val:ℝ)/20)*(-(negLog r j:ℝ)/1000000000-1)+
        Cubic590PortableTangent.clippedParabolic
          ((A:ℝ)*(r.val:ℝ)-(ca:ℝ)+2*((j.val:ℝ)/20)*(((seed r j:ℝ)/100000)⁻¹)) (cb:ℝ)
      ≤ (upper r j:ℝ)/1000000 := by
  have h : ((tangentCap r j:Rat):ℝ)≤ ((nodeU r j:Rat):ℝ) :=
    Rat.cast_le.mpr (exact_all_tangent_caps r j)
  simpa only [tangentCap,nodeU,dNode,logU,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat,
    real_cast_parabolicCap,real_cast_beta] using h

theorem potential_at_node (r : Fin 3) (j : Fin 21) {v : ℝ} (vp : 0< v) (v1 : v≤ 1) :
    potential ((j.val:ℝ)/20) (phaseMagnitude r) v≤ (upper r j:ℝ)/1000000 := by
  have sp : (0:ℝ)< (seed r j:ℝ) := by exact_mod_cast (exact_exp_node_upper r j).1
  have cp : (0:ℝ)< (cb:ℝ) := Rat.cast_pos.mpr (by
    unfold Cubic590Numeric.cb
    decide +kernel)
  have h := Cubic590PortableTangent.joint_row_clipped_potential (E:=ℝ)
    Real.log real_log_laws ((j.val:ℝ)/20) ((A:ℝ)*(r.val:ℝ)-(ca:ℝ)) (cb:ℝ) v
    ((seed r j:ℝ)/100000) (-(negLog r j:ℝ)/1000000000)
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) cp vp v1
    (div_pos sp (by norm_num)) (Cubic590RealScalars.real_log_node_upper r j)
  exact h.trans (real_tangent_certificate r j)

private theorem interp_as_mixture (r : Fin 3) {K k : Nat} (hk : k< K) :
    interp r K k=
      (1-Cubic590Barycentric.weight (F:=ℝ) K k)*
        ((table r (Cubic590Barycentric.blockIndex K k):ℝ)/1000000) +
        Cubic590Barycentric.weight (F:=ℝ) K k*
        ((table r (Cubic590Barycentric.blockIndex K k+1):ℝ)/1000000) := by
  have el := scaled_lerp_agreement r K k
  have wpos : (0:ℝ)< ((2*K:Nat):ℝ) := by exact_mod_cast (by omega : 0< 2*K)
  calc
    _ = (((Cubic590Barycentric.scaledLerp (table r) K k:Int):ℝ)*
          ((2*K:Nat):ℝ)⁻¹)/1000000 := by
      unfold interp
      rw [el,show (2:ℝ)*(K:ℝ)=((2*K:Nat):ℝ) by simp only [Nat.cast_mul,Nat.cast_ofNat]]
      field_simp [wpos.ne'] <;> ring
    _ = _ := by
      rw [Cubic590Barycentric.scaled_lerp_barycentric (F:=ℝ) (table r) K k hk]
      ring

theorem potential_at_index_pos (r : Fin 3) {K k : Nat} (hk : k< K)
    {v : ℝ} (vp : 0< v) (v1 : v≤ 1) :
    potential ((k:ℝ)/(K:ℝ)) (phaseMagnitude r) v ≤ interp r K k := by
  let j := Cubic590Barycentric.blockIndex K k
  let θ : ℝ := Cubic590Barycentric.weight (F:=ℝ) K k
  have j10 : j< 20 := (Cubic590Barycentric.canonical_interp_indices K k hk).1
  have θH : 0≤θ ∧ θ≤ 1 := Cubic590Barycentric.canonical_interp_weight (F:=ℝ) K k hk
  have dim : ((k:ℝ)/(K:ℝ))=
      (1-θ)*((j:ℝ)/20)+θ*(((j+1:Nat):ℝ)/20) := by
    simpa only [j,θ,div_eq_mul_inv] using
      (Cubic590Barycentric.grade_is_barycentric (F:=ℝ) K k hk)
  have h0 := potential_at_node r ⟨j,by omega⟩ vp v1
  have h1 := potential_at_node r ⟨j+1,by omega⟩ vp v1
  change potential ((j:ℝ)/20) (phaseMagnitude r) v≤ (upper r ⟨j,by omega⟩:ℝ)/1000000 at h0
  change potential (((j+1:Nat):ℝ)/20) (phaseMagnitude r) v≤
    (upper r ⟨j+1,by omega⟩:ℝ)/1000000 at h1
  rw [←table_at_node r j (by omega)] at h0
  rw [←table_at_node r (j+1) (by omega)] at h1
  calc
    _ = (1-θ)*potential ((j:ℝ)/20) (phaseMagnitude r) v+
        θ*potential (((j+1:Nat):ℝ)/20) (phaseMagnitude r) v := by
      rw [dim]
      unfold potential
      ring
    _ ≤ (1-θ)*((table r j:ℝ)/1000000)+θ*((table r (j+1):ℝ)/1000000) :=
      Cubic590Barycentric.affine_monotone (F:=ℝ) θH.1 θH.2 h0 h1
    _ = _ := (interp_as_mixture r hk).symm

theorem potential_at_index (r : Fin 3) {K k : Nat} (hk : k< K)
    {v : ℝ} (v0 : 0≤ v) (v1 : v≤ 1) (hzero : v=0→k=0) :
    potential ((k:ℝ)/(K:ℝ)) (phaseMagnitude r) v ≤ interp r K k := by
  rcases eq_or_lt_of_le v0 with e|hp
  · subst v
    have e := hzero rfl
    subst k
    have mix := interp_as_mixture r hk
    have w0 : Cubic590Barycentric.weight (F:=ℝ) K 0=0 := by
      simp [Cubic590Barycentric.weight,Cubic590Barycentric.blockRemain]
    have j0 : Cubic590Barycentric.blockIndex K 0=0 := by
      simp [Cubic590Barycentric.blockIndex]
    rw [w0,j0,sub_zero,one_mul,zero_mul,add_zero] at mix
    simp only [Nat.cast_zero,zero_div,potential,zero_mul,Real.log_zero,mul_zero,pow_succ,
      sub_zero,add_zero,mix]
    have ht := zero_nonnegative r
    have H : (0:ℝ)≤ (table r 0:ℝ) := by exact_mod_cast ht
    exact div_nonneg H (by norm_num)
  · exact potential_at_index_pos r hk hp v1

end Cubic590TangentPotential
end
end

/- Source module: Cubic645MomentBase. -/
section
namespace CubicMoment675Recurrence

set_option maxHeartbeats 400000 in
def progressSq : Nat→ Int→ Int
  | 0,_ => 0
  | n+1,a => a*a+progressSq n (a+2)

set_option maxHeartbeats 400000 in
theorem progress_sq_eq_range (n : Nat) (a : Int) :
    progressSq n a=((List.range n).map (fun j:Nat =>
      (a+2*(j:Int))*(a+2*(j:Int)))).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a*a+progressSq n (a+2)=_
    rw [ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have t (j : Nat) : a+2*((j.succ:Nat):Int)=(a+2)+2*(j:Int) := by
      rw [Int.natCast_succ]
      grind only
    simp only [Function.comp_def,t,Int.natCast_zero,Int.mul_zero,Int.add_zero]

set_option maxHeartbeats 400000 in
theorem progress_sq_closed (n : Nat) (a : Int) :
    3*progressSq n a =
      3*(n:Int)*a*a+6*a*(n:Int)*((n:Int)-1)+2*(n:Int)*((n:Int)-1)*(2*(n:Int)-1) := by
  induction n generalizing a with
  | zero => simp [progressSq]
  | succ n ih =>
      calc
        _ = 3*a*a+3*progressSq n (a+2) := by rw [progressSq]; grind only
        _ = _ := by rw [ih,Int.natCast_succ]; grind only

set_option maxHeartbeats 400000 in
def center (n i : Nat) : Int := 2*(i:Int)+1-(n:Int)

set_option maxHeartbeats 400000 in
theorem translated_centered_squares (n : Nat) (A : Int) :
    3*((List.range n).map (fun i=>(A+center n i)*(A+center n i))).sum =
      (n:Int)*(3*A*A+(n:Int)*(n:Int)-1) := by
  have h (i : Nat) : A+center n i=(A+1-(n:Int))+2*(i:Int) := by
    unfold center
    grind only
  simp only [h,←progress_sq_eq_range,progress_sq_closed]
  grind only

end CubicMoment675Recurrence

namespace CubicMoment675Integer

set_option maxHeartbeats 450000 in
theorem compare_full_rect_coefficients (R S m : Int)
    (hR : 44≤ R) (hS : 1≤ S) (hSm : S≤ m) :
    43*(m*m*(R*R-1)+(S*S-1))≤
      45*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤ m := by omega
  have A0 : 0≤ A := Int.mul_nonneg (by omega) m0
  have B0 : 0≤ B := by unfold B; omega
  have ab : B≤ A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤ R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤ (m*m)*((R-1)*(2*R-88)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤ (S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤ 86*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤ B*(90*A-84*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      45*(A+B)*(A+B)-43*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-88))+86*((S-1)*(S-2))+B*(90*A-84*B) := by
    unfold A B
    grind only
  change 43*(m*m*(R*R-1)+(S*S-1))≤ 45*(A+B)*(A+B)
  omega

set_option maxHeartbeats 450000 in
theorem bound_selected_with_rect_identity (R S m full selected : Int)
    (hR : 44≤ R) (hS : 1≤ S) (hSm : S≤ m) (hsel : selected≤ full)
    (hfull : 3*full=R*S*(m*m*(R*R-1)+(S*S-1))) :
    129*selected≤ 45*R*S*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  have t := compare_full_rect_coefficients R S m hR hS hSm
  have h := Int.mul_le_mul_of_nonneg_left t (Int.mul_nonneg (by omega) (by omega) : 0≤ R*S)
  have e : 129*full=(R*S)*(43*(m*m*(R*R-1)+(S*S-1))) := by grind only
  calc
    _ ≤ 129*full := by omega
    _ = _ := e
    _ ≤ (R*S)*(45*((R-1)*m+(S-1))*((R-1)*m+(S-1))) := h
    _ = _ := by grind only

set_option maxHeartbeats 450000 in
theorem exact_boundary_sharp :
   43*((17:Int)*17*(44*44-1)+(1*1-1))=45*((44-1)*17+(1-1))*((44-1)*17+(1-1)) := by
  decide +kernel

end CubicMoment675Integer

namespace CubicMoment675Full
open CubicMoment675Recurrence

set_option maxHeartbeats 450000 in
private theorem scale_sum {I : Type} (xs : List I) (f : I→ Int) (k : Int) :
    k*(xs.map f).sum=(xs.map (fun i=>k*f i)).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

set_option maxHeartbeats 450000 in
private theorem sum_affine {I : Type} (xs : List I) (f : I→ Int) (A B : Int) :
    (xs.map (fun i=>A*f i+B)).sum=A*(xs.map f).sum+(xs.length:Int)*B := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

set_option maxHeartbeats 450000 in
def rectMoment (R S m : Nat) : Int :=
    ((List.range R).map (fun r=>((List.range S).map
      (fun w=>((m:Int)*center R r+center S w)*((m:Int)*center R r+center S w))).sum)).sum

set_option maxHeartbeats 450000 in
theorem exact_rect_moment (R S m : Nat) :
    3*rectMoment R S m =
      (R:Int)*(S:Int)*((m:Int)*(m:Int)*((R:Int)*(R:Int)-1)+((S:Int)*(S:Int)-1)) := by
  unfold rectMoment
  rw [scale_sum]
  simp only [translated_centered_squares]
  have point (i : Nat) :
      (S:Int)*(3*((m:Int)*center R i)*((m:Int)*center R i)+(S:Int)*(S:Int)-1) =
      ((S:Int)*(m:Int)*(m:Int))*(3*(center R i*center R i))+
      (S:Int)*((S:Int)*(S:Int)-1) := by grind only
  simp only [point,sum_affine,List.length_range]
  rw [←scale_sum (List.range R) (fun i=>center R i*center R i) 3]
  have h := translated_centered_squares R 0
  simp only [Int.zero_add,Int.mul_zero,Int.zero_mul] at h
  rw [h]
  grind only

set_option maxHeartbeats 450000 in
private theorem sum_filter_le_of_nonneg {I : Type} (xs : List I) (keep : I→ Bool)
    (f : I→ Int) (nonneg : ∀ a,0≤ f a) :
    ((xs.filter keep).map f).sum≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have z := nonneg a
      cases h : keep a <;> simp [List.filter_cons,h] <;> omega

set_option maxHeartbeats 450000 in
private theorem sum_map_le_pointwise {I : Type} (xs : List I) (f g : I→ Int)
    (h : ∀ a,f a≤ g a) : (xs.map f).sum≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have e := h a
    simp only [List.map_cons,List.sum_cons]
    omega

set_option maxHeartbeats 450000 in
def selectedRectMoment (R S m : Nat) (choose : Nat→ Nat→ Bool) : Int :=
    ((List.range R).map (fun r=>(((List.range S).filter (choose r)).map
      (fun w=>((m:Int)*center R r+center S w)*((m:Int)*center R r+center S w))).sum)).sum

set_option maxHeartbeats 450000 in
theorem selected_rect_moment_le (R S m : Nat) (choose : Nat→ Nat→ Bool) :
    selectedRectMoment R S m choose≤ rectMoment R S m := by
  unfold selectedRectMoment rectMoment
  apply sum_map_le_pointwise
  intro r
  apply sum_filter_le_of_nonneg
  intro w
  let z := (m:Int)*center R r+center S w
  change 0≤ z*z
  by_cases h : 0≤ z
  · exact Int.mul_nonneg h h
  · have z0 : z≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos z0 z0

set_option maxHeartbeats 450000 in
theorem t675_selected_moment_bound (R S m : Nat) (choose : Nat→ Nat→ Bool)
    (hR : 44≤ R) (hS : 1≤ S) (hSm : S≤ m) :
    129*selectedRectMoment R S m choose≤
      45*(R:Int)*(S:Int)*(((R:Int)-1)*(m:Int)+((S:Int)-1))*
        (((R:Int)-1)*(m:Int)+((S:Int)-1)) := by
  have r : (44:Int)≤ (R:Int) := by omega
  have s : (1:Int)≤ (S:Int) := by omega
  have sm : (S:Int)≤ (m:Int) := by omega
  exact CubicMoment675Integer.bound_selected_with_rect_identity
    (R:Int) (S:Int) (m:Int) (rectMoment R S m) (selectedRectMoment R S m choose)
    r s sm (selected_rect_moment_le R S m choose) (exact_rect_moment R S m)

set_option maxHeartbeats 450000 in
theorem actual_simple_rect : rectMoment 5 4 7=7940 := by decide +kernel
set_option maxHeartbeats 450000 in
theorem actual_simple_filtered_rect :
    selectedRectMoment 5 4 7 (fun r w=>decide ((r+w)%3=1))≤ 7940 := by
  rw [←actual_simple_rect]
  exact selected_rect_moment_le 5 4 7 _

end CubicMoment675Full

namespace CubicMoment675ActualColumns
open CubicMoment675Recurrence (center)
open CubicMoment675Full (selectedRectMoment)

set_option maxHeartbeats 450000 in
def gridPairs (rs ws : List Nat) : List (Nat×Nat) :=
    rs.flatMap (fun r=>ws.map (fun w=>(r,w)))

set_option maxHeartbeats 450000 in
def valCol {N R S : Nat} (cols : Fin N→ Fin R×Fin S) (j : Fin N) : Nat×Nat :=
  ((cols j).1.val,(cols j).2.val)

set_option maxHeartbeats 450000 in
private theorem map_nodup_of_inj {A B : Type} (f : A→ B) (inj : Function.Injective f)
    (xs : List A) (nd : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup at nd ⊢
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro a b heq e
  exact heq (inj e)

set_option maxHeartbeats 450000 in
theorem grid_nodup (rs ws : List Nat) (hr : rs.Nodup) (hw : ws.Nodup) :
    (gridPairs rs ws).Nodup := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
      obtain ⟨hnr,hrr⟩ := List.nodup_cons.mp hr
      change ((ws.map (fun w=>(r,w))) ++ gridPairs rs ws).Nodup
      refine List.nodup_append.mpr ⟨map_nodup_of_inj (fun w=>(r,w))
        (fun _ _ h=>congrArg Prod.snd h) ws hw,ih hrr,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨w,_,E⟩ := List.mem_map.mp hx
      obtain ⟨r',hr',he⟩ := List.mem_flatMap.mp hy
      obtain ⟨w',_,E'⟩ := List.mem_map.mp he
      have q : r'=r := (congrArg Prod.fst E').trans (congrArg Prod.fst E).symm
      exact hnr (q ▸ hr')

set_option maxHeartbeats 450000 in
theorem valCol_inj {N R S : Nat} (cols : Fin N→ Fin R×Fin S)
    (inj : Function.Injective cols) : Function.Injective (valCol cols) := by
  intro a b e
  apply inj
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst e)
  · exact Fin.ext (congrArg Prod.snd e)

set_option maxHeartbeats 450000 in
def actualCols {N R S : Nat} (cols : Fin N→ Fin R×Fin S) : List (Nat×Nat) :=
  (List.finRange N).map (valCol cols)

set_option maxHeartbeats 450000 in
theorem actual_cols_perm_filter {N R S : Nat} (cols : Fin N→ Fin R×Fin S)
    (inj : Function.Injective cols) :
    (actualCols cols).Perm ((gridPairs (List.range R) (List.range S)).filter
      (fun p=>(actualCols cols).contains p)) := by
  have hnd : (actualCols cols).Nodup :=
    map_nodup_of_inj (valCol cols) (valCol_inj cols inj) _ (List.nodup_finRange N)
  have gnd : (gridPairs (List.range R) (List.range S)).Nodup :=
    grid_nodup (List.range R) (List.range S) List.nodup_range List.nodup_range
  have fnd := (List.filter_sublist (p:=fun p=>(actualCols cols).contains p)).nodup gnd
  apply (List.perm_ext_iff_of_nodup hnd fnd).mpr
  intro p
  rw [List.mem_filter,List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨j,_,jp⟩ := List.mem_map.mp h
    have vp : valCol cols j∈ gridPairs (List.range R) (List.range S) :=
      List.mem_flatMap.mpr ⟨(cols j).1.val,List.mem_range.mpr (cols j).1.isLt,
        List.mem_map.mpr ⟨(cols j).2.val,List.mem_range.mpr (cols j).2.isLt,rfl⟩⟩
    exact ⟨jp ▸ vp,h⟩
  · exact fun h=>h.2

set_option maxHeartbeats 450000 in
private theorem int_sum_of_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans p q ihp ihq => exact ihp.trans ihq

set_option maxHeartbeats 450000 in
def momentValue (R S m : Nat) (p : Nat×Nat) : Int :=
  let z := (m:Int)*center R p.1+center S p.2
  z*z

set_option maxHeartbeats 450000 in
private theorem sum_grid_filter (rs ws : List Nat) (choose : Nat→ Nat→ Bool) (f : Nat×Nat→ Int) :
    (((gridPairs rs ws).filter (fun p=>choose p.1 p.2)).map f).sum =
      (rs.map (fun r=>((ws.filter (choose r)).map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w))++gridPairs rs ws).filter
        (fun p=>choose p.1 p.2)).map f).sum=_
    simp only [List.filter_append,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.filter_map,List.map_map,Function.comp_def,ih]

set_option maxHeartbeats 450000 in
theorem actual_injective_cols_moment_675 {N R S : Nat} (m : Nat)
    (cols : Fin N→ Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 44≤ R) (hS : 1≤ S) (hSm : S≤ m) :
    129*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤
      45*(R:Int)*(S:Int)*(((R:Int)-1)*(m:Int)+((S:Int)-1))*
        (((R:Int)-1)*(m:Int)+((S:Int)-1)) := by
  let choose (r w : Nat) := (actualCols cols).contains (r,w)
  have p := actual_cols_perm_filter cols inj
  have sum := int_sum_of_perm (p.map (momentValue R S m))
  change (((actualCols cols).map (momentValue R S m)).sum) =
      (((gridPairs (List.range R) (List.range S)).filter (fun q=>choose q.1 q.2)).map
        (momentValue R S m)).sum at sum
  rw [sum_grid_filter] at sum
  have e : ((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum =
      selectedRectMoment R S m choose := by
    simpa only [actualCols,List.map_map,Function.comp_def,selectedRectMoment,momentValue] using sum
  rw [e]
  exact CubicMoment675Full.t675_selected_moment_bound R S m choose hR hS hSm

end CubicMoment675ActualColumns

namespace CubicMoment675ActualColumns

set_option maxHeartbeats 450000 in
theorem sum_perm_for_moments {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum=ys.sum := int_sum_of_perm h

end CubicMoment675ActualColumns
end

/- Source module: Cubic590AbsoluteGrid. -/
section

namespace Cubic590AbsoluteGrid

def absGrid (n j : Nat) : Nat :=
  (2*(j:Int)-((n:Int)-1)).natAbs
def absSum (n : Nat) : Nat :=
  ((List.range n).map (absGrid n)).sum

theorem translated_inner (n j : Nat) : absGrid (n+2) (j+1)=absGrid n j := by
  unfold absGrid
  congr 1
  omega

theorem left_endpoint (n : Nat) : absGrid (n+2) 0=n+1 := by
  change (2*((0:Nat):Int)-(((n+2:Nat):Int)-1)).natAbs=n+1
  rw [show 2*((0:Nat):Int)-(((n+2:Nat):Int)-1)=-((n+1:Nat):Int) by omega,Int.natAbs_neg]
  rfl

theorem right_endpoint (n : Nat) : absGrid (n+2) (n+1)=n+1 := by
  unfold absGrid
  rw [show 2*((n+1:Nat):Int)-(((n+2:Nat):Int)-1)=((n+1:Nat):Int) by omega]
  rfl

theorem absSum_step (n : Nat) : absSum (n+2)=absSum n+2*(n+1) := by
  unfold absSum
  rw [List.range_succ_eq_map (n:=n+1),List.range_succ (n:=n)]
  rw [List.map_cons,List.sum_cons,List.map_map,List.map_append,List.sum_append]
  have eq : (List.range n).map (absGrid (n+2) ∘ Nat.succ) =
            (List.range n).map (absGrid n) :=
    List.map_congr_left (fun j _ => translated_inner n j)
  rw [eq,left_endpoint]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Function.comp_def,right_endpoint]
  omega

theorem absSum_even (k : Nat) : 2*absSum (2*k)=(2*k)*(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,absSum_step]
    grind only

theorem absSum_odd (k : Nat) : 2*absSum (2*k+1)+1=(2*k+1)*(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,absSum_step]
    grind only

theorem exact_absolute_moment (n : Nat) : 2*absSum n+n%2=n*n := by
  let k := n/2
  have cases : n=2*k∨ n=2*k+1 := by dsimp [k]; omega
  rcases cases with H|H
  · rw [H,show (2*k)%2=0 by omega,Nat.add_zero]
    exact absSum_even k
  · rw [H,show (2*k+1)%2=1 by omega]
    exact absSum_odd k

theorem absolute_moment_two_sided (n : Nat) :
    n*(n-1)≤ 2*absSum n ∧ 2*absSum n≤ n*n := by
  have h := exact_absolute_moment n
  have u : 2*absSum n≤ n*n := by omega
  refine ⟨?_,u⟩
  cases n with
  | zero => decide
  | succ n =>
    have q := Nat.mul_add (n+1) n 1
    rw [Nat.mul_one] at q
    change (n+1)*n≤ 2*absSum (n+1)
    omega

private theorem sum_replicate_parts (n a : Nat) : (List.replicate n a).sum=n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem replicate_factor (xs : List Nat) (times : Nat) :
    (xs.flatMap (List.replicate times)).sum=times*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sum_append,sum_replicate_parts,ih,
      List.sum_cons,Nat.mul_add]

theorem rectangular_absolute_moment (R S : Nat) :
    let X := (((List.range R).map (absGrid R)).flatMap (List.replicate S)).sum
    S*R*(R-1)≤ 2*X ∧ 2*X≤ S*R*R := by
  dsimp
  rw [replicate_factor]
  change S*R*(R-1)≤ 2*(S*absSum R) ∧ 2*(S*absSum R)≤ S*R*R
  have I := absolute_moment_two_sided R
  have left := Nat.mul_le_mul_left S I.1
  have right := Nat.mul_le_mul_left S I.2
  grind only

theorem mean_bound_numeric (R : Nat) (h : 35≤ R) :
    68*R≤ 70*(R-1) := by omega

end Cubic590AbsoluteGrid
end

/- Source module: Cubic590ActualMoments. -/
section

namespace Cubic590ActualMoments
open CubicMoment675ActualColumns CubicMoment675Full CubicMoment675Recurrence
open Cubic590AbsoluteGrid

def signedCoord (R S m : Nat) (p : Nat×Nat) : Int :=
  (m:Int)*center R p.1+center S p.2
def absoluteValue (R S m : Nat) (p : Nat×Nat) : Int :=
  ((signedCoord R S m p).natAbs:Int)
def width (R S m : Nat) : Int := ((R:Int)-1)*(m:Int)+((S:Int)-1)

private theorem absCenter (n j : Nat) : (center n j).natAbs=absGrid n j := by
  unfold center absGrid
  congr 1
  omega

theorem local_abs_le (R S m : Nat) (p : Nat×Nat) :
    absoluteValue R S m p≤ (m:Int)*(absGrid R p.1:Int)+(absGrid S p.2:Int) := by
  have h := Int.natAbs_add_le ((m:Int)*center R p.1) (center S p.2)
  rw [Int.natAbs_mul,show ((m:Int)).natAbs=m by rfl,absCenter,absCenter] at h
  unfold absoluteValue signedCoord
  simpa only [Int.natCast_add,Int.natCast_mul] using Int.ofNat_le.mpr h

private theorem sum_le_by_point {I : Type} (f g : I→ Int) (xs : List I) (h : ∀ i, f i≤ g i) :
    (xs.map f).sum≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simpa only [List.map_cons,List.sum_cons] using Int.add_le_add (h i) ih

private theorem filter_sum_le {I : Type} (f : I→ Int) (g : I→ Bool) (xs : List I)
    (h : ∀ i,0≤ f i) : ((xs.filter g).map f).sum≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    cases H : g i
    · simp only [List.filter_cons,H,Bool.false_eq_true,if_false,List.map_cons,List.sum_cons]
      have t := h i
      omega
    · simp only [List.filter_cons,H,if_true,List.map_cons,List.sum_cons]
      omega

theorem selected_le_full {N R S : Nat} (cols : Fin N→ Fin R×Fin S)
    (inj : Function.Injective cols) (f : Nat×Nat→ Int) (h : ∀ i,0≤ f i) :
    ((List.finRange N).map (fun j=>f (valCol cols j))).sum≤
      ((gridPairs (List.range R) (List.range S)).map f).sum := by
  have p := sum_perm_for_moments ((actual_cols_perm_filter cols inj).map f)
  rw [actualCols,List.map_map] at p
  change ((List.finRange N).map (fun j=>f (valCol cols j))).sum=_ at p
  rw [p]
  exact filter_sum_le f _ _ h

private theorem map_const_plus (xs : List Nat) (a : Int) (g : Nat→ Int) :
    (xs.map (fun w=>a+g w)).sum=(xs.length:Int)*a+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

private theorem sum_rect_additive (rs ws : List Nat) (f g : Nat→ Int) :
    ((gridPairs rs ws).map (fun p=> f p.1+g p.2)).sum=
      (ws.length:Int)*(rs.map f).sum+(rs.length:Int)*(ws.map g).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w))) ++ gridPairs rs ws).map
      (fun p=>f p.1+g p.2)).sum=(ws.length:Int)*((r::rs).map f).sum+
      (((r::rs).length:Nat):Int)*(ws.map g).sum
    rw [List.map_append,List.sum_append,List.map_map]
    change (ws.map (fun w=> f r+g w)).sum+_ = _
    rw [map_const_plus,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    grind only

private theorem map_nat_cast_sum (f : Nat→ Nat) (xs : List Nat) :
    (xs.map (fun j=>(f j:Int))).sum=((xs.map f).sum:Int) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]

private theorem map_mul_sum (a : Int) (f : Nat→ Int) (xs : List Nat) :
    (xs.map (fun j=>a*f j)).sum=a*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

theorem full_abs_sum_bound (R S m : Nat) :
    ((gridPairs (List.range R) (List.range S)).map (absoluteValue R S m)).sum≤
      (S:Int)*((m:Int)*(absSum R:Int))+(R:Int)*(absSum S:Int) := by
  have h := sum_le_by_point (absoluteValue R S m)
    (fun p=>(m:Int)*(absGrid R p.1:Int)+(absGrid S p.2:Int))
    (gridPairs (List.range R) (List.range S)) (local_abs_le R S m)
  rw [sum_rect_additive (List.range R) (List.range S)
    (fun i=>(m:Int)*(absGrid R i:Int)) (fun j=>(absGrid S j:Int)),
    List.length_range,List.length_range,map_mul_sum,map_nat_cast_sum,map_nat_cast_sum] at h
  exact h

private theorem twice_abs_int (n : Nat) : 2*(absSum n:Int)≤ (n:Int)*n := by
  simpa only [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] using
    (Int.ofNat_le.mpr (absolute_moment_two_sided n).2)

theorem normalized_abs_int_bound {N R S : Nat} (m : Nat)
    (cols : Fin N→ Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 35≤ R) (hS : 1≤ S) :
    68*((List.finRange N).map (fun i=>absoluteValue R S m (valCol cols i))).sum≤
      (R:Int)*(S:Int)*(35*width R S m+33*((S:Int)-1)) := by
  have nR : 0≤ (R:Int) := Int.natCast_nonneg _
  have nS : 0≤ (S:Int) := Int.natCast_nonneg _
  have nm : 0≤ (m:Int) := Int.natCast_nonneg _
  have sr : 34*(R:Int)≤ 35*((R:Int)-1) := by omega
  have lr := Int.mul_le_mul_of_nonneg_left sr nR
  have ar0 := Int.mul_le_mul_of_nonneg_left (twice_abs_int R) (by decide : (0:Int)≤ 34)
  have ar : 68*(absSum R:Int)≤ 35*(R:Int)*((R:Int)-1) := by grind only
  have lm := Int.mul_le_mul_of_nonneg_left ar (Int.mul_nonneg nS nm)
  have br := twice_abs_int S
  have bs : (absSum S:Int)≤ (S:Int)*((S:Int)-1) := by
    by_cases s1 : S=1
    · subst S
      decide
    · have a : (S:Int)≤ 2*((S:Int)-1) := by omega
      have b := Int.mul_le_mul_of_nonneg_left a nS
      grind only
  have ls := Int.mul_le_mul_of_nonneg_left bs (Int.mul_nonneg (by decide : (0:Int)≤ 68) nR)
  have h := selected_le_full cols inj (absoluteValue R S m) (fun _=>Int.natCast_nonneg _)
  have full := full_abs_sum_bound R S m
  have F := Int.mul_le_mul_of_nonneg_left (Int.le_trans h full) (by decide : (0:Int)≤ 68)
  unfold width
  grind only

theorem compare_square_35 (R S m : Int) (hR : 35≤ R) (hS : 1≤ S) (hSm : S≤ m) :
    34*(m*m*(R*R-1)+(S*S-1))≤
      36*((R-1)*m+(S-1))*((R-1)*m+(S-1)) := by
  let A := (R-1)*m
  let B := S-1
  have m0 : 0≤ m := by omega
  have B0 : 0≤ B := by unfold B; omega
  have ab : B≤ A := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤ R-1 by omega) m0
    rw [Int.one_mul] at h
    unfold A B
    omega
  have eR : 0≤ (m*m)*((R-1)*(2*R-70)) :=
    Int.mul_nonneg (Int.mul_nonneg m0 m0) (Int.mul_nonneg (by omega) (by omega))
  have hS2 : 0≤ (S-1)*(S-2) := by
    by_cases h : S=1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  have eS : 0≤ 68*((S-1)*(S-2)) := Int.mul_nonneg (by decide) hS2
  have eAB : 0≤ B*(72*A-66*B) := Int.mul_nonneg B0 (by omega)
  have decomp :
      36*(A+B)*(A+B)-34*(m*m*(R*R-1)+(S*S-1)) =
        (m*m)*((R-1)*(2*R-70))+68*((S-1)*(S-2))+B*(72*A-66*B) := by
    unfold A B
    grind only
  change 34*(m*m*(R*R-1)+(S*S-1))≤ 36*(A+B)*(A+B)
  omega

private theorem sum_rect_general (rs ws : List Nat) (f : Nat×Nat→ Int) :
    ((gridPairs rs ws).map f).sum=
      (rs.map (fun r=>(ws.map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change (((ws.map (fun w=>(r,w)))++gridPairs rs ws).map f).sum=_
    rw [List.map_append,List.sum_append,List.map_map,ih]
    simp only [List.map_cons,List.sum_cons,Function.comp_def]

theorem normalized_square_int_bound {N R S : Nat} (m : Nat)
    (cols : Fin N→ Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 35≤ R) (hS : 1≤ S) (hSm : S≤ m) :
    102*((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤
      36*(R:Int)*(S:Int)*(width R S m)^2 := by
  have t := compare_square_35 (R:Int) (S:Int) (m:Int) (by omega) (by omega) (by omega)
  have rs : 0≤ (R:Int)*(S:Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have mult := Int.mul_le_mul_of_nonneg_left t rs
  have rect := exact_rect_moment R S m
  have sel := selected_le_full cols inj (momentValue R S m) (fun p=>by
    change 0≤ signedCoord R S m p*signedCoord R S m p
    simpa only [Int.pow_succ,Int.pow_one,Int.pow_zero,Int.one_mul] using Int.sq_nonneg (signedCoord R S m p))
  rw [sum_rect_general] at sel
  change ((List.finRange N).map (fun i=>momentValue R S m (valCol cols i))).sum≤ rectMoment R S m at sel
  calc
    _ ≤ 102*rectMoment R S m := Int.mul_le_mul_of_nonneg_left sel (by decide)
    _ = ((R:Int)*(S:Int))*(34*((m:Int)*(m:Int)*((R:Int)*(R:Int)-1)+((S:Int)*(S:Int)-1))) := by
      grind only
    _ ≤ ((R:Int)*(S:Int))*(36*((R:Int)-1)*(m:Int)*width R S m +
        36*((S:Int)-1)*width R S m) := by
      unfold width
      grind only
    _ = _ := by unfold width; grind only

theorem signed_coordinate_doubled_actual (R S m r w : Nat) :
    signedCoord R S m (r,w)=2*(((r*m+w:Nat):Int))-width R S m := by
  simp only [signedCoord,width,center,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_mul]
  grind only

theorem width_positive (R S m : Nat) (hr : 2≤ R) (hs : 1≤ S) (hm : 0< m) :
    0< width R S m := by
  have a : 0< ((R:Int)-1)*(m:Int) := Int.mul_pos (by omega) (by omega)
  unfold width
  omega

end Cubic590ActualMoments
end

/- Source module: Cubic590ColumnWidth. -/
section

namespace Cubic590ColumnWidth
open Cubic590ActualMoments CubicMoment675ActualColumns

theorem integer_coordinate_abs_le_width (R S m r w : Nat) (hr : r< R) (hw : w< S) :
    absoluteValue R S m (r,w)≤ width R S m := by
  let z:=signedCoord R S m (r,w)
  have rBound : (r:Int)*(m:Int)≤ ((R:Int)-1)*(m:Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  have p0 : 0≤ ((r:Int)*(m:Int)) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have sym : z=2*((r:Int)*(m:Int)+(w:Int))-width R S m := by
    unfold z
    rw [signed_coordinate_doubled_actual,Int.natCast_add,Int.natCast_mul]
  have b : 0≤ (r:Int)*(m:Int)+(w:Int) ∧ (r:Int)*(m:Int)+(w:Int)≤ width R S m := by
    unfold width
    omega
  change (z.natAbs:Int)≤ width R S m
  by_cases h : 0≤ z
  · rw [Int.ofNat_natAbs_of_nonneg h]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : z≤ 0)]
    omega

theorem selected_coordinate_abs_le_width {N R S : Nat} (m : Nat)
    (cols : Fin N→ Fin R×Fin S) (i : Fin N) :
    absoluteValue R S m (valCol cols i)≤ width R S m :=
  integer_coordinate_abs_le_width R S m (cols i).1.val (cols i).2.val (cols i).1.isLt (cols i).2.isLt

theorem width_floor_34 (R S m : Nat) (hR : 35≤ R) (hS : 1≤ S) :
    (34:Int)*(m:Int)≤ width R S m := by
  have g : (34:Int)*(m:Int)≤ ((R:Int)-1)*(m:Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  unfold width
  omega

end Cubic590ColumnWidth
end

/- Source module: Cubic590NormalizedBudget. -/
section

noncomputable section
namespace Cubic590NormalizedBudget

open Cubic590Numeric Cubic590DiscreteTangentRows Cubic590TangentPotential
open Cubic590ActualMoments Cubic590ColumnWidth
open CubicMoment675ActualColumns (valCol momentValue)

private theorem cast_sum {I : Type} (xs : List I) (f : I→Int) :
    ((xs.map f).sum:ℝ)=(xs.map (fun i=>(f i:ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih]

private theorem sum_div {I : Type} (xs : List I) (f : I→ℝ) (d : ℝ) :
    (xs.map (fun i=>f i/d)).sum=(xs.map f).sum/d := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih,add_div]

def rowMean : Rat := (rowUpper 0+2*rowUpper 1+2*rowUpper 2)/5

def rowI {K : Nat} (i : Fin (K*5)) : ℝ :=
  interp (phaseAt (i.val%5)) K (i.val/5)

private theorem rowUpper_endpoint_repr (r : Fin 3) :
    rowUpper r=(trapNum r:Rat)/40000000+
      ((table r 0:Rat)-(table r 20:Rat))/(1000000*K0) := by
  have L : table r 0=upper r (0:Fin 21) := by
    refine (table_at_node r 0 (by decide)).trans ?_
    exact congrArg (upper r) (Fin.ext (by decide +kernel))
  have U : table r 20=upper r (20:Fin 21) := by
    refine (table_at_node r 20 (by decide)).trans ?_
    exact congrArg (upper r) (Fin.ext (by decide +kernel))
  simp only [L,U,rowUpper]

theorem per_row_normalized (r : Fin 3) (K : Nat) (hk : 9546< K) :
    (rowTotal r K:ℝ)/(2*(K:ℝ)*1000000)≤ (K:ℝ)*(rowUpper r:ℝ) := by
  let d : ℝ := (table r 0:ℝ)-(table r 20:ℝ)
  have d0 : 0≤ d := by
    apply sub_nonneg.mpr
    exact_mod_cast (table_antitone r 0 20 (by decide))
  have KP : (0:ℝ)< (K:ℝ) := by exact_mod_cast (by omega : 0< K)
  have KL : (9546:ℝ)≤ (K:ℝ) := by exact_mod_cast (by omega : 9546≤ K)
  have D : 0< 2*(K:ℝ)*1000000 := by positivity
  have orig := per_row_budget r K (by omega)
  have h : (20:ℝ)*(rowTotal r K:ℝ)≤ (K:ℝ)^2*(trapNum r:ℝ)+40*(K:ℝ)*d := by
    dsimp only [d]
    exact_mod_cast orig
  have b0 : (rowTotal r K:ℝ)≤ ((K:ℝ)^2*(trapNum r:ℝ)+40*(K:ℝ)*d)/20 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)< 20)).mpr (by simpa only [mul_comm] using h)
  have b1 : (rowTotal r K:ℝ)/(2*(K:ℝ)*1000000)≤
      (K:ℝ)*((trapNum r:ℝ)/40000000)+d/1000000 := by
    apply (div_le_iff₀ D).mpr
    refine b0.trans_eq ?_
    ring
  have hscale : (1:ℝ)≤ (K:ℝ)/9546 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)< 9546)).mpr (by simpa only [one_mul] using KL)
  have hdebt : d/1000000≤ (d/1000000)*((K:ℝ)/9546) := by
    have hD := mul_le_mul_of_nonneg_left hscale
      (div_nonneg d0 (by norm_num : (0:ℝ)≤ 1000000))
    simpa only [mul_one] using hD
  have re : (rowUpper r:ℝ)=(trapNum r:ℝ)/40000000+d/(1000000*(9546:ℝ)) := by
    have eqn := congrArg (fun y : Rat => (y:ℝ)) (rowUpper_endpoint_repr r)
    simpa only [d,K0,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_ofNat] using eqn
  calc
    (rowTotal r K:ℝ)/(2*(K:ℝ)*1000000) ≤
        (K:ℝ)*((trapNum r:ℝ)/40000000)+d/1000000 := b1
    _ ≤ (K:ℝ)*((trapNum r:ℝ)/40000000)+(d/1000000)*((K:ℝ)/9546) :=
      add_le_add (le_refl _) hdebt
    _ = (K:ℝ)*(rowUpper r:ℝ) := by rw [re]; ring

theorem actual_interp_sum (K : Nat) (hK : 9546< K) :
    ((List.finRange (K*5)).map (rowI (K:=K))).sum≤ ((K*5:Nat):ℝ)*(rowMean:ℝ) := by
  let den : ℝ := 2*(K:ℝ)*1000000
  let xs := List.finRange (K*5)
  let f := fun i : Fin (K*5)=>Cubic645DiscreteRow.lerp (2*K) (table (phaseAt (i.val%5))) (40*(i.val/5))
  have e : (xs.map (rowI (K:=K))).sum=(rowTotal 0 K:ℝ)/den+2*((rowTotal 1 K:ℝ)/den)+2*((rowTotal 2 K:ℝ)/den) := by
    change (xs.map (fun i=>(f i:ℝ)/den)).sum=_
    rw [sum_div,←cast_sum,show (xs.map f).sum=_ from actual_row_total_identity K]
    push_cast
    ring
  rw [e]
  have B0 := per_row_normalized 0 K hK
  have B1 := mul_le_mul_of_nonneg_left (per_row_normalized 1 K hK) (by norm_num : (0:ℝ)≤ 2)
  have B2 := mul_le_mul_of_nonneg_left (per_row_normalized 2 K hK) (by norm_num : (0:ℝ)≤ 2)
  have H := add_le_add (add_le_add B0 B1) B2
  refine H.trans_eq ?_
  simp only [rowMean,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  ring

def halfWidth (R S m : Nat) : ℝ := (width R S m:ℝ)/2

def ctr (R S m : Nat) : ℂ := (halfWidth R S m:ℂ)

theorem halfWidth_positive (R S m : Nat) (hr : 35≤ R) (hs : 1≤ S) (hm : 0< m) :
    0< halfWidth R S m :=
  div_pos (by exact_mod_cast (width_positive R S m (by omega) hs hm)) (by norm_num)

def centeredCol {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S) (i : Fin N) : ℂ :=
  (((cols i).1.val*m+(cols i).2.val:Nat):ℂ)-ctr R S m

def vcol {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S) (i : Fin N) : ℝ :=
  ‖centeredCol m cols i‖/halfWidth R S m

theorem vcol_nonnegative {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S)
    (wh : 0< halfWidth R S m) (i : Fin N) : 0≤ vcol m cols i :=
  div_nonneg (norm_nonneg _) wh.le

theorem vcol_exact {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S)
    (wh : 0< halfWidth R S m) (i : Fin N) :
    ‖centeredCol m cols i‖=halfWidth R S m*vcol m cols i := by
  unfold vcol
  field_simp [wh.ne'] <;> ring

theorem literal_centered_col_eq {N R S : Nat}
    (m : Nat) (cols : Fin N→Fin R×Fin S) (i : Fin N) :
    centeredCol m cols i=((((signedCoord R S m (valCol cols i):Int):ℝ)/2:ℝ):ℂ) := by
  change (((cols i).1.val*m+(cols i).2.val:Nat):ℂ)-Complex.ofReal (halfWidth R S m)=_
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  change ((↑((cols i).1.val*m+(cols i).2.val):ℝ)-halfWidth R S m)=_
  rw [show valCol cols i=((cols i).1.val,(cols i).2.val) from rfl,signed_coordinate_doubled_actual]
  unfold halfWidth
  push_cast
  ring

private theorem absoluteValue_cast (R S m : Nat) (p : Nat×Nat) :
    (absoluteValue R S m p:ℝ)=|(signedCoord R S m p:ℝ)| := by
  unfold absoluteValue
  rw [Int.natCast_natAbs,Int.cast_abs]

theorem vcol_abs {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S)
    (wh : 0< halfWidth R S m) (i : Fin N) :
    vcol m cols i=(absoluteValue R S m (valCol cols i):ℝ)/(width R S m:ℝ) := by
  have Wp : (0:ℝ)< (width R S m:ℝ) := by
    change 0< (width R S m:ℝ)/2 at wh
    linarith only [wh]
  unfold vcol
  rw [literal_centered_col_eq,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)< 2),absoluteValue_cast]
  unfold halfWidth
  field_simp [Wp.ne'] <;> ring

theorem vcol_one {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S)
    (wh : 0< halfWidth R S m) (i : Fin N) :
    vcol m cols i≤ 1 := by
  have Wp : (0:ℝ)< (width R S m:ℝ) := by
    change 0< (width R S m:ℝ)/2 at wh
    linarith only [wh]
  rw [vcol_abs m cols wh i]
  exact (div_le_one Wp).mpr (by exact_mod_cast selected_coordinate_abs_le_width m cols i)

theorem vcol_square {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S)
    (wh : 0< halfWidth R S m) (i : Fin N) :
    (vcol m cols i)^2=(momentValue R S m (valCol cols i):ℝ)/(width R S m:ℝ)^2 := by
  rw [vcol_abs m cols wh i,absoluteValue_cast,div_pow,sq_abs]
  congr 1
  change (signedCoord R S m (valCol cols i):ℝ)^2=
    ((signedCoord R S m (valCol cols i)*signedCoord R S m (valCol cols i):Int):ℝ)
  simp only [Int.cast_mul,pow_two]

private theorem normalized_width_debt (R S m : Nat) (hR : 35≤ R) (hS : 1≤ S)
    (hm : 0< m) (sGate : (S:ℝ)≤ (sPlus:ℝ)*(m:ℝ)) :
    ((S:ℝ)-1)/(width R S m:ℝ)≤ (sPlus:ℝ)/34 := by
  have wp : (0:ℝ)< (width R S m:ℝ) := by
    exact_mod_cast width_positive R S m (by omega) hS hm
  have W : (34:ℝ)*(m:ℝ)≤ (width R S m:ℝ) := by exact_mod_cast width_floor_34 R S m hR hS
  have sp0 : (0:ℝ)≤ (sPlus:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ sPlus)
  have east := mul_le_mul_of_nonneg_left W (div_nonneg sp0 (by norm_num : (0:ℝ)≤ 34))
  have E : (sPlus:ℝ)*(m:ℝ)≤ ((sPlus:ℝ)/34)*(width R S m:ℝ) := by
    calc
      (sPlus:ℝ)*(m:ℝ) = ((sPlus:ℝ)/34)*(34*(m:ℝ)) := by
        rw [←mul_assoc, div_mul_cancel₀ _ (by norm_num : (34:ℝ)≠ 0)]
      _ ≤ ((sPlus:ℝ)/34)*(width R S m:ℝ) := east
  apply (div_le_iff₀ wp).mpr
  exact (sub_le_self _ zero_le_one).trans (sGate.trans E)

theorem ordered_column_moments {K R S : Nat} (m : Nat)
    (cols : Fin (K*5)→Fin R×Fin S) (inj : Function.Injective cols)
    (perm : Fin (K*5)→Fin (K*5)) (permInj : Function.Injective perm) (hR : 35≤ R) (hS : 1≤ S) (hSm : S≤ m)
    (sGate : (S:ℝ)≤ (sPlus:ℝ)*(m:ℝ)) :
    ((List.finRange (K*5)).map (fun i=>vcol m cols (perm i))).sum≤
      (R:ℝ)*(S:ℝ)*(E0:ℝ) ∧
    ((List.finRange (K*5)).map (fun i=>(vcol m cols (perm i))^2)).sum≤
      (R:ℝ)*(S:ℝ)*(D0:ℝ) := by
  let xs := List.finRange (K*5)
  let pick := fun i : Fin (K*5)=>cols (perm i)
  let U := fun i => absoluteValue R S m (valCol pick i)
  let V := fun i => momentValue R S m (valCol pick i)
  let W : ℝ := (width R S m:ℝ)
  let d : ℝ := (S:ℝ)-1
  let n : ℝ := (R:ℝ)*(S:ℝ)
  have hm : 0< m := by omega
  have wh := halfWidth_positive R S m hR hS hm
  have wp : 0< W := by dsimp only [W]; exact_mod_cast width_positive R S m (by omega) hS hm
  have n0 : 0≤ n := by dsimp only [n]; positivity
  have hi := normalized_abs_int_bound m pick (inj.comp permInj) hR hS
  have hj := normalized_square_int_bound m pick (inj.comp permInj) hR hS hSm
  have h : (68:ℝ)*((xs.map U).sum:ℝ)≤ n*(35*W+33*d) := by
    change 68*((xs.map U).sum:ℝ)≤ (R:ℝ)*(S:ℝ)*(35*(width R S m:ℝ)+33*((S:ℝ)-1))
    exact_mod_cast hi
  have jCast : (102:ℝ)*((xs.map V).sum:ℝ)≤
      36*(R:ℝ)*(S:ℝ)*(width R S m:ℝ)^2 := by
    exact_mod_cast hj
  have j : (102:ℝ)*((xs.map V).sum:ℝ)≤ 36*n*W^2 := by
    dsimp only [n,W]
    simpa only [mul_assoc] using jCast
  have first_eq (i : Fin (K*5)) : vcol m cols (perm i)=(U i:ℝ)/W :=
    vcol_abs m cols wh (perm i)
  have second_eq (i : Fin (K*5)) : (vcol m cols (perm i))^2=(V i:ℝ)/W^2 :=
    vcol_square m cols wh (perm i)
  have HE : (E0:ℝ)=35/68+(sPlus:ℝ)/68 := by
    simp only [E0,MR,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring
  have HD : (D0:ℝ)=36/102 := by
    norm_num [D0,MR,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div]
  have s0 : (0:ℝ)≤ (sPlus:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ sPlus)
  constructor
  · rw [show (xs.map (fun i=>vcol m cols (perm i)))=(xs.map (fun i=>(U i:ℝ)/W))
        from List.map_congr_left (fun i _=>first_eq i),sum_div,←cast_sum]
    have bound : ((xs.map U).sum:ℝ)≤ n*(35*W+33*d)/68 :=
      (le_div_iff₀' (by norm_num : (0:ℝ)< 68)).mpr h
    have sD : d/W≤ (sPlus:ℝ)/34 := normalized_width_debt R S m hR hS hm sGate
    have sE : 35/68+(33/68:ℝ)*(d/W)≤ (E0:ℝ) := by
      rw [HE]
      have HH := mul_le_mul_of_nonneg_left sD (by norm_num : (0:ℝ)≤ 33/68)
      linarith only [HH,s0]
    calc
      _ ≤ (n*(35*W+33*d)/68)/W := div_le_div_of_nonneg_right bound wp.le
      _ = n*(35/68+(33/68:ℝ)*(d/W)) := by field_simp [wp.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sE n0
  · rw [show (xs.map (fun i=>(vcol m cols (perm i))^2))=(xs.map (fun i=>(V i:ℝ)/W^2))
        from List.map_congr_left (fun i _=>second_eq i),sum_div,←cast_sum]
    have bound : ((xs.map V).sum:ℝ)≤ (36*n*W^2)/102 :=
      (le_div_iff₀' (by norm_num : (0:ℝ)< 102)).mpr j
    calc
      _ ≤ (36*n*W^2/102)/W^2 := div_le_div_of_nonneg_right bound (sq_nonneg _)
      _ = _ := by rw [HD]; field_simp [wp.ne'] <;> ring

theorem ordered_column_penalty {K R S : Nat} (m : Nat)
    (cols : Fin (K*5)→Fin R×Fin S) (inj : Function.Injective cols)
    (perm : Fin (K*5)→Fin (K*5)) (permInj : Function.Injective perm) (hR : 35≤ R) (hS : 1≤ S) (hSm : S≤ m)
    (sGate : (S:ℝ)≤ (sPlus:ℝ)*(m:ℝ)) (density : (R:ℝ)*(S:ℝ)≤ ((K*5:Nat):ℝ)*(Q0:ℝ)) :
    (ca:ℝ)*((List.finRange (K*5)).map (fun i=>vcol m cols (perm i))).sum+
    (cb:ℝ)*((List.finRange (K*5)).map (fun i=>(vcol m cols (perm i))^2)).sum≤
      ((K*5:Nat):ℝ)*((Q0:ℝ)*((ca:ℝ)*(E0:ℝ)+(cb:ℝ)*(D0:ℝ))) := by
  have A0 : (0:ℝ)≤ (ca:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ ca)
  have B0 : (0:ℝ)≤ (cb:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ cb)
  have E : (0:ℝ)≤ (E0:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ E0)
  have D : (0:ℝ)≤ (D0:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel : (0:Rat)≤ D0)
  have P := add_nonneg (mul_nonneg A0 E) (mul_nonneg B0 D)
  obtain ⟨a,b⟩ := ordered_column_moments m cols inj perm permInj hR hS hSm sGate
  calc
    _ ≤ (ca:ℝ)*((R:ℝ)*(S:ℝ)*(E0:ℝ))+(cb:ℝ)*((R:ℝ)*(S:ℝ)*(D0:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left a A0) (mul_le_mul_of_nonneg_left b B0)
    _ = (R:ℝ)*(S:ℝ)*((ca:ℝ)*(E0:ℝ)+(cb:ℝ)*(D0:ℝ)) := by ring
    _ ≤ (((K*5:Nat):ℝ)*(Q0:ℝ))*((ca:ℝ)*(E0:ℝ)+(cb:ℝ)*(D0:ℝ)) :=
      mul_le_mul_of_nonneg_right density P
    _ = _ := by ring

end Cubic590NormalizedBudget
end
end

/- Source module: Cubic645JointAlgebra. -/
section
local instance (priority := 2000) cubicBoundOfNat7 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic645JointAlgebra
open Lean.Grind Std
local instance cubicBoundNatCast81 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

structure ExpLaws (exp ln : F→ F) : Prop where
  exp_zero : exp 0 = 1
  exp_add : ∀ x y, exp (x+y)=exp x*exp y
  exp_positive : ∀ x,0< exp x
  exp_order : ∀ {x y}, x≤ y→ exp x≤ exp y
  exp_ln : ∀ x,0< x→ exp (ln x)=x

private theorem pow_nonneg (x : F) (hx : 0≤ x) (k : Nat) : 0≤ x^k := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hx

private theorem zero_pow (k : Nat) (h : k≠ 0) : (0:F)^k=0 := by
  cases k with
  | zero => exact (h rfl).elim
  | succ k => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_zero]

private theorem exp_nat_mul {exp ln : F→ F} (L : ExpLaws exp ln) (a : F) (k : Nat) :
    exp ((k:F)*a)=(exp a)^k := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,L.exp_zero,Lean.Grind.Semiring.pow_zero]
  | succ k ih =>
    rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.one_mul,L.exp_add,ih,Lean.Grind.Semiring.pow_succ]

theorem point_joint_factor {exp ln : F→ F} (L : ExpLaws exp ln)
    (K k : Nat) (a h v τ I w A C : F)
    (Kp : 0< K) (hp : 0≤ h) (vp : 0≤ v) (tp : 0≤ τ) (wp : 0≤ w)
    (scale : a*h≤ ((K:F)*(2:F)⁻¹)*A)
    (potential : (v=0→ k=0) → 2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-C*v^2≤ I) :
    ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (((K:F)*(2:F)⁻¹)*(I+C*v^2)) := by
  let D : F := (K:F)*(2:F)⁻¹
  change ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (D*(I+C*v^2))
  have basep : 0≤ h^k*w := Lean.Grind.OrderedRing.mul_nonneg (pow_nonneg h hp k) wp
  by_cases bad : v=0 ∧ k≠ 0
  · rw [bad.1,Lean.Grind.Semiring.mul_zero,zero_pow k bad.2,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul]
    exact Lean.Grind.OrderedRing.mul_nonneg basep (Preorder.le_of_lt (L.exp_positive _))
  · have no : v=0→ k=0 := by
      intro ev
      by_cases ek : k=0
      · exact ek
      · exact (bad ⟨ev,ek⟩).elim
    have pv : v^k=exp ((k:F)*ln v) := by
      by_cases ev : v=0
      · rw [no ev,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,L.exp_zero]
      · have pp : 0< v := by grind only
        rw [exp_nat_mul L,L.exp_ln v pp]
    have kp := Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 K Kp
    rw [Lean.Grind.Semiring.natCast_zero] at kp
    have Dp : 0< D := Lean.Grind.OrderedRing.mul_pos kp
      (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:F)< 2))
    have kcancel := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt kp)
    have twocancel := Lean.Grind.Field.inv_mul_cancel (by grind only : (2:F)≠ 0)
    have e : D*(2*((k:F)*(K:F)⁻¹))=(k:F) := by
      dsimp only [D]
      grind only
    have B := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (potential no) (Preorder.le_of_lt Dp)
    have cost := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right scale tp) vp
    change a*h*τ*v≤ D*A*τ*v at cost
    have distrib :
        D*(2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-C*v^2) =
          (k:F)*ln v+D*A*τ*v-D*C*v^2 := by
      calc
        _ = (D*(2*((k:F)*(K:F)⁻¹)))*ln v+D*A*τ*v-D*C*v^2 := by grind only
        _ = _ := by rw [e]
    rw [distrib] at B
    have m := OrderedAdd.add_le_add B (IsPreorder.le_refl (D*C*v^2))
    have ml : ((k:F)*ln v+D*A*τ*v-D*C*v^2)+(D*C*v^2)=(k:F)*ln v+D*A*τ*v := by grind only
    have mr : D*I+(D*C*v^2)=D*(I+C*v^2) := by grind only
    rw [ml,mr] at m
    have m' := OrderedAdd.add_le_add (IsPreorder.le_refl ((k:F)*ln v)) cost
    have bound := IsPreorder.le_trans _ _ _ m' m
    calc
      _ = (h^k*w)*exp ((k:F)*ln v+a*h*τ*v) := by
        rw [Lean.Grind.CommSemiring.mul_pow,pv,L.exp_add]
        grind only
      _ ≤ _ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order bound) basep

private theorem product_nonneg {T : Type} (xs : List T) (f : T→ F)
    (h : ∀ i,0≤ f i) : 0≤ (xs.map f).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil]; grind only
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Lean.Grind.OrderedRing.mul_nonneg (h i) ih

private theorem product_compare {T : Type} (xs : List T) (f g : T→ F)
    (hf : ∀ i,0≤ f i) (hfg : ∀ i,f i≤ g i) : (xs.map f).prod≤ (xs.map g).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil]; exact IsPreorder.le_refl _
  | cons i is ih =>
    simp only [List.map_cons,List.prod_cons]
    have h₁ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (hfg i) (product_nonneg is f hf)
    have hg : 0≤ g i := IsPreorder.le_trans _ _ _ (hf i) (hfg i)
    exact IsPreorder.le_trans _ _ _ h₁ (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ih hg)

private theorem product_split {T : Type} (xs : List T) (f g : T→ F) :
    (xs.map (fun i=>f i*g i)).prod=(xs.map f).prod*(xs.map g).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,Lean.Grind.Semiring.one_mul]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,ih]; grind only

private theorem exp_sum {T : Type} {exp ln : F→ F} (L : ExpLaws exp ln)
    (xs : List T) (f : T→ F) : exp (xs.map f).sum=(xs.map (fun i=>exp (f i))).prod := by
  induction xs with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,L.exp_zero]
  | cons i is ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,L.exp_add,ih]

theorem joint_of_products {T : Type} {exp ln : F→ F} (L : ExpLaws exp ln)
    (xs : List T) (f g E B : T→ F) (arg cap : F)
    (fp : ∀ i,0≤ f i)
    (prof : ∀ i, f i*exp (E i)≤ g i*exp (B i))
    (argbound : arg≤ (xs.map E).sum)
    (capbound : (xs.map B).sum≤ cap) :
    (xs.map f).prod*exp arg≤ (xs.map g).prod*exp cap := by
  have f0 := product_nonneg xs f fp
  have g0 (i : T) : 0≤ g i := by
    have h : 0≤ f i*exp (E i) := Lean.Grind.OrderedRing.mul_nonneg (fp i)
      (Preorder.le_of_lt (L.exp_positive _))
    have j := IsPreorder.le_trans _ _ _ h (prof i)
    apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right (L.exp_positive (B i))).mp
    rw [Lean.Grind.Semiring.zero_mul]
    exact j
  calc
    _ ≤ (xs.map f).prod*exp (xs.map E).sum :=
      Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order argbound) f0
    _ = (xs.map (fun i=>f i*exp (E i))).prod := by rw [exp_sum L,product_split]
    _ ≤ (xs.map (fun i=>g i*exp (B i))).prod := product_compare xs _ _
      (fun i=>Lean.Grind.OrderedRing.mul_nonneg (fp i) (Preorder.le_of_lt (L.exp_positive _))) prof
    _ = (xs.map g).prod*exp (xs.map B).sum := by rw [exp_sum L,product_split]
    _ ≤ _ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order capbound) (product_nonneg xs g g0)

end Cubic645JointAlgebra
end

/- Source module: Cubic590JointAlgebra. -/
section
local instance (priority := 2000) cubicBoundOfNat8 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590JointAlgebra
open Lean.Grind Std Cubic645JointAlgebra
local instance cubicBoundNatCast82 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

private theorem pow_nonneg (x : F) (hx : 0≤ x) (k : Nat) : 0≤ x^k := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg ih hx

private theorem zero_pow (k : Nat) (h : k≠ 0) : (0:F)^k=0 := by
  cases k with
  | zero => exact (h rfl).elim
  | succ k => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_zero]

private theorem exp_nat_mul {exp ln : F→ F} (L : ExpLaws exp ln) (a : F) (k : Nat) :
    exp ((k:F)*a)=(exp a)^k := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,L.exp_zero,Lean.Grind.Semiring.pow_zero]
  | succ k ih =>
    rw [Lean.Grind.Semiring.natCast_succ,Lean.Grind.Semiring.right_distrib,Lean.Grind.Semiring.one_mul,L.exp_add,ih,Lean.Grind.Semiring.pow_succ]

theorem arbitrary_penalty_point_joint_factor {exp ln : F→ F} (L : ExpLaws exp ln)
    (K k : Nat) (a h v τ I w A P : F)
    (Kp : 0< K) (hp : 0≤ h) (vp : 0≤ v) (tp : 0≤ τ) (wp : 0≤ w)
    (scale : a*h≤ ((K:F)*(2:F)⁻¹)*A)
    (potential : (v=0→ k=0) → 2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-P≤ I) :
    ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (((K:F)*(2:F)⁻¹)*(I+P)) := by
  let D : F := (K:F)*(2:F)⁻¹
  change ((h*v)^k*w)*exp (a*h*τ*v) ≤ (h^k*w)*exp (D*(I+P))
  have basep : 0≤ h^k*w := Lean.Grind.OrderedRing.mul_nonneg (pow_nonneg h hp k) wp
  by_cases bad : v=0 ∧ k≠ 0
  · rw [bad.1,Lean.Grind.Semiring.mul_zero,zero_pow k bad.2,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul]
    exact Lean.Grind.OrderedRing.mul_nonneg basep (Preorder.le_of_lt (L.exp_positive _))
  · have no : v=0→ k=0 := by
      intro ev
      by_cases ek : k=0
      · exact ek
      · exact (bad ⟨ev,ek⟩).elim
    have pv : v^k=exp ((k:F)*ln v) := by
      by_cases ev : v=0
      · rw [no ev,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.natCast_zero,Lean.Grind.Semiring.zero_mul,L.exp_zero]
      · have pp : 0< v := by grind only
        rw [exp_nat_mul L,L.exp_ln v pp]
    have kp := Lean.Grind.OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 K Kp
    rw [Lean.Grind.Semiring.natCast_zero] at kp
    have Dp : 0< D := Lean.Grind.OrderedRing.mul_pos kp
      (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:F)< 2))
    have kcancel := Lean.Grind.Field.inv_mul_cancel (Preorder.ne_of_gt kp)
    have twocancel := Lean.Grind.Field.inv_mul_cancel (by grind only : (2:F)≠ 0)
    have e : D*(2*((k:F)*(K:F)⁻¹))=(k:F) := by
      dsimp only [D]
      grind only
    have B := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (potential no) (Preorder.le_of_lt Dp)
    have cost := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right scale tp) vp
    change a*h*τ*v≤ D*A*τ*v at cost
    have distrib :
        D*(2*((k:F)*(K:F)⁻¹)*ln v+A*τ*v-P) =
          (k:F)*ln v+D*A*τ*v-D*P := by
      calc
        _ = (D*(2*((k:F)*(K:F)⁻¹)))*ln v+D*A*τ*v-D*P := by grind only
        _ = _ := by rw [e]
    rw [distrib] at B
    have m := OrderedAdd.add_le_add B (IsPreorder.le_refl (D*P))
    have ml : ((k:F)*ln v+D*A*τ*v-D*P)+(D*P)=(k:F)*ln v+D*A*τ*v := by grind only
    have mr : D*I+(D*P)=D*(I+P) := by grind only
    rw [ml,mr] at m
    have m' := OrderedAdd.add_le_add (IsPreorder.le_refl ((k:F)*ln v)) cost
    have bound := IsPreorder.le_trans _ _ _ m' m
    calc
      _ = (h^k*w)*exp ((k:F)*ln v+a*h*τ*v) := by
        rw [Lean.Grind.CommSemiring.mul_pow,pv,L.exp_add]
        grind only
      _ ≤ _ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (L.exp_order bound) basep

end Cubic590JointAlgebra
end

/- Source module: Cubic590RealJoint. -/
section

noncomputable section
namespace Cubic590RealJoint

open Cubic590Numeric Cubic590DiscreteTangentRows Cubic590TangentPotential Cubic590NormalizedBudget
open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree rowPhase)
open CubicCanonicalArchMajorant (centerW)
open CubicExponentialCentering (tau)
open CubicActualMajorant (prefNorm argNorm)
open CubicFiniteMagnitude (magnitude_sum)
open CubicPermutationMajorant (pref_norm_product)
open CubicCompletePermutations (completePerms)
open CubicArchArgumentBridge (tau_as_integer)
open CubicPermutationWindow (SignedPermutation)

private theorem sum_scale {I : Type} (xs : List I) (g : I→ℝ) (c : ℝ) :
    (xs.map (fun i=>c*g i)).sum=c*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem sum_additive {I : Type} (xs : List I) (f g : I→ℝ) :
    (xs.map (fun i=>f i+g i)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i is ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem real_exp_laws : Cubic645JointAlgebra.ExpLaws (F:=ℝ) Real.exp Real.log :=
  { exp_zero := Real.exp_zero
    exp_add := Real.exp_add
    exp_positive := Real.exp_pos
    exp_order := fun H => Real.exp_le_exp.mpr H
    exp_ln := fun _ H => Real.exp_log H }

def scalarWeight (h : ℝ) (k : Nat) : ℝ := h^k*(fac k:ℝ)⁻¹
def jointMass (K : Nat) : ℝ := ((K:ℝ)*((K*5:Nat):ℝ))/2
def J : ℝ := (mixedJ:ℝ)

def baseWeight (K : Nat) (h : ℝ) : ℝ :=
  ((List.finRange (K*5)).map (fun i=>scalarWeight h (rowDegree (K:=K) (L:=5) i))).prod

def budget (K : Nat) (h : ℝ) : ℝ := baseWeight K h*Real.exp (jointMass K*J)

private theorem fac_pos (k : Nat) : 0< fac k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

theorem baseWeight_pos (K : Nat) (h : ℝ) (hp : 0< h) :
    0< baseWeight K h := by
  unfold baseWeight
  let f := fun i : Fin (K*5)=>scalarWeight h (rowDegree (K:=K) (L:=5) i)
  change 0< ((List.finRange (K*5)).map f).prod
  have fpos i : 0< f i := by
    unfold f scalarWeight
    exact mul_pos (pow_pos hp _) (inv_pos.mpr (by exact_mod_cast fac_pos (rowDegree i)))
  have aux (xs : List (Fin (K*5))) : 0< (xs.map f).prod := by
    induction xs with
    | nil => simp
    | cons i is ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (fpos i) ih
  exact aux _

theorem tau_norm {K : Nat} (hL : 0< (5:Nat)) (i : Fin (K*5)) :
    ‖(tau hL i:ℂ)‖=phaseMagnitude (phaseAt (rowPhase (K:=K) (L:=5) i)) := by
  have e := phaseAt_exact (i.val%5)
  rw [Nat.mod_mod] at e
  have cent :
      (CubicCapacity.cent 5 (rowPhase (K:=K) (L:=5) i)).natAbs=
        2*(phaseAt (i.val%5)).val := by
    change (2*((i.val%5:Nat):Int)-5+1).natAbs=_
    rw [e,show 2*((i.val%5:Nat):Int)-5+1=2*(((i.val%5:Nat):Int)-2) by omega,
      Int.natAbs_mul] <;> rfl
  rw [tau_as_integer hL i (by norm_num : (2:ℂ)≠ 0),norm_mul,norm_inv,Complex.norm_intCast,
    ←Int.cast_abs,←Nat.cast_natAbs,cent,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  simp only [phaseMagnitude,rowPhase,Nat.cast_mul,Nat.cast_ofNat]
  ring

def colPenalty (v : ℝ) : ℝ := (ca:ℝ)*v+(cb:ℝ)*v^2

theorem point_joint_factor {K k : Nat} (hk : k< K) (a h v : ℝ)
    (h0 : 0< h) (v0 : 0≤ v) (v1 : v≤ 1) (r : Fin 3)
    (scale : a*h≤ ((K:ℝ)/2)*(A:ℝ)) :
    scalarWeight (h*v) k*Real.exp (a*h*phaseMagnitude r*v)≤
      scalarWeight h k*Real.exp (((K:ℝ)/2)*(interp r K k+colPenalty v)) := by
  have kp : 0< K := by omega
  have τ0 : 0≤ phaseMagnitude r := Nat.cast_nonneg _
  have W0 : 0≤ (fac k:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have U : a*h≤ ((K:ℝ)*(2:ℝ)⁻¹)*(A:ℝ) := by
    simpa only [div_eq_mul_inv] using scale
  have F := Cubic590JointAlgebra.arbitrary_penalty_point_joint_factor (F:=ℝ)
    real_exp_laws K k a h v (phaseMagnitude r) (interp r K k) ((fac k:ℝ)⁻¹)
    (A:ℝ) (colPenalty v) kp h0.le v0 τ0 W0 U (fun hv => by
      have H := potential_at_index r hk v0 v1 hv
      convert H using 1 <;> simp only [potential,colPenalty,div_eq_mul_inv] <;> ring)
  simpa only [scalarWeight,div_eq_mul_inv] using F

theorem exact_selected_coordinate {K R S : Nat} (m : Nat)
    (cols : Fin (K*5)→Fin R×Fin S) (i : Fin (K*5)) :
    centerW m (ctr R S m) cols i=centeredCol m cols i := rfl

theorem actual_joint_product {K R S : Nat}
    (hK : 9546< K) (hL : 0< (5:Nat)) (hR : 35≤ R) (hS : 1≤ S)
    (m : Nat) (hSm : S≤ m)
    (cols : Fin (K*5)→Fin R×Fin S) (inj : Function.Injective cols)
    (sGate : (S:ℝ)≤ (sPlus:ℝ)*(m:ℝ))
    (density : (R:ℝ)*(S:ℝ)≤ ((K*5:Nat):ℝ)*(Q0:ℝ))
    (ell : ℂ) (ρ : ℝ) (ρ0 : 0≤ρ)
    (scale : ρ*‖ell‖*halfWidth R S m≤ ((K:ℝ)/2)*(A:ℝ))
    (p : SignedPermutation (K*5)) (hp : p∈completePerms (K*5)) :
    prefNorm (fun z : ℂ=>‖z‖) 1 (rowDegree (K:=K) (L:=5)) (centerW m (ctr R S m) cols) p*
      Real.exp (ρ*argNorm (fun z : ℂ=>‖z‖) (fun i=>tau hL i*ell)
        (centerW m (ctr R S m) cols) p)≤ budget K (halfWidth R S m) := by
  let xs := List.finRange (K*5)
  let h := halfWidth R S m
  let a := ρ*‖ell‖
  let k := rowDegree (K:=K) (L:=5)
  let r := fun i : Fin (K*5)=>phaseAt (rowPhase (K:=K) (L:=5) i)
  let v := fun i : Fin (K*5)=>vcol m cols (p.fn i)
  let Z := centerW m (ctr R S m) cols
  let E := fun i=>a*h*phaseMagnitude (r i)*v i
  let B := fun i=>((K:ℝ)/2)*(rowI (K:=K) i+colPenalty (v i))
  let f := fun i=>scalarWeight (h*v i) (k i)
  let g := fun i=>scalarWeight h (k i)
  have h0 : 0< h := halfWidth_positive R S m hR hS (by omega)
  have v0 i : 0≤ v i := vcol_nonnegative m cols h0 (p.fn i)
  have v1 i : v i≤ 1 := vcol_one m cols h0 (p.fn i)
  have nh i : h*v i=‖Z (p.fn i)‖ := by
    dsimp only [Z]
    rw [exact_selected_coordinate m cols (p.fn i)]
    exact (vcol_exact m cols h0 (p.fn i)).symm
  have klt (i : Fin (K*5)) : k i< K := (Nat.div_lt_iff_lt_mul hL).mpr i.isLt
  have rowf i : f i*Real.exp (E i)≤ g i*Real.exp (B i) :=
    point_joint_factor (klt i) a h (v i) h0 (v0 i) (v1 i) (r i) scale
  have f0 i : 0≤ f i := by
    dsimp only [f,scalarWeight]
    exact mul_nonneg (pow_nonneg (mul_nonneg h0.le (v0 i)) _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have pv : prefNorm (fun z : ℂ=>‖z‖) 1 k Z p=(xs.map f).prod := by
    rw [pref_norm_product _ CubicConcreteRoots.complexMagnitude 1 k Z p hp]
    dsimp only [xs,f,scalarWeight]
    simp only [one_mul,nh]
  have cs : ρ*argNorm (fun z : ℂ=>‖z‖) (fun i=>tau hL i*ell) Z p≤ (xs.map E).sum := by
    have u := magnitude_sum (fun z : ℂ=>‖z‖) CubicConcreteRoots.complexMagnitude xs
      (fun i=>tau hL i*ell*Z (p.fn i))
    change ρ*‖(xs.map (fun i=>tau hL i*ell*Z (p.fn i))).sum‖≤ _
    calc
      _ ≤ ρ*(xs.map (fun i=>‖tau hL i*ell*Z (p.fn i)‖)).sum :=
        mul_le_mul_of_nonneg_left u ρ0
      _ = _ := by
        rw [←sum_scale]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [Complex.norm_mul,Complex.norm_mul,tau_norm hL i,←nh i]
        dsimp only [E,a,r]
        ring
  have Psmall : (xs.map B).sum≤ jointMass K*J := by
    have rB := actual_interp_sum K hK
    have cB := ordered_column_penalty m cols inj p.fn p.inj hR hS hSm sGate density
    have re : (rowMean:ℝ)+(Q0:ℝ)*((ca:ℝ)*(E0:ℝ)+(cb:ℝ)*(D0:ℝ))=J := by
      simp only [J,rowMean,mixedJ,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
    have b : (xs.map (rowI (K:=K))).sum+
        ((ca:ℝ)*(xs.map v).sum+(cb:ℝ)*(xs.map (fun i=>(v i)^2)).sum)≤
        ((K*5:Nat):ℝ)*J := by
      calc
        _ ≤ ((K*5:Nat):ℝ)*(rowMean:ℝ)+
            ((K*5:Nat):ℝ)*((Q0:ℝ)*((ca:ℝ)*(E0:ℝ)+(cb:ℝ)*(D0:ℝ))) := add_le_add rB cB
        _ = ((K*5:Nat):ℝ)*J := by rw [←re]; ring
    dsimp only [B,colPenalty]
    rw [sum_scale,sum_additive,sum_additive,sum_scale,sum_scale]
    have scale_nonneg : (0:ℝ)≤ (K:ℝ)/2 := by positivity
    calc
      ((K:ℝ)/2)*((xs.map (rowI (K:=K))).sum+
          ((ca:ℝ)*(xs.map v).sum+(cb:ℝ)*(xs.map (fun i=>(v i)^2)).sum))
        ≤ ((K:ℝ)/2)*(((K*5:Nat):ℝ)*J) := mul_le_mul_of_nonneg_left b scale_nonneg
      _ = jointMass K*J := by unfold jointMass; ring
  rw [pv]
  change _ ≤ (xs.map g).prod*Real.exp (jointMass K*J)
  exact Cubic645JointAlgebra.joint_of_products (F:=ℝ) real_exp_laws xs f g E B _ _
    f0 rowf cs Psmall

end Cubic590RealJoint
end
end

/- Source module: Cubic645GeometryAlgebra. -/
section
local instance (priority := 2000) cubicBoundOfNat9 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic645GeometryAlgebra
open Lean.Grind Std
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem second_from_product (m x N R : F)
    (mp : 0< m) (xp : 0< x) (Rp : 0< R)
    (hN : N< m*x) (hR : R< 7*x) :
    1235*N*R< 10000*m*x^2 := by
  have mx0 := Lean.Grind.OrderedRing.mul_pos mp xp
  have P := Preorder.lt_trans
    (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hN Rp) (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hR mx0)
  have Q := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left P (by grind only : (0:F)< 1235)
  have X := Lean.Grind.OrderedRing.mul_pos mp (Lean.Grind.OrderedRing.sq_pos (Preorder.ne_of_gt xp))
  have J := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (by grind only : (8645:F)< 10000) X
  have l : (1235:F)*(N*R)=1235*N*R := by grind only
  have r : (1235:F)*(m*x*(7*x))=8645*(m*x^2) := by grind only
  have j : (10000:F)*(m*x^2)=10000*m*x^2 := by grind only
  rw [l,r] at Q
  rw [j] at J
  exact Preorder.lt_trans Q J

theorem denominator_from_debt (D K N S x P Q : F)
    (xp : 0< x) (kp : 0< K) (np : 0< N)
    (a : 250*D< 247*N*S) (b : S*x≤ P*(Q*K))
    (cap : 4000000*247*P*Q< 3597550*250) :
    2000000*(2*D*x)< 3597550*(K*N) := by
  have qN : 0≤ (247:F)*N :=
    Lean.Grind.OrderedRing.mul_nonneg (by grind only) (Preorder.le_of_lt np)
  have A := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right a xp
  have B := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b qN
  have e1 : (247:F)*N*S*x=(247*N)*(S*x) := by grind only
  have e2 : (247:F)*N*(P*(Q*K))=(247*P*Q)*(K*N) := by grind only
  rw [e1] at A
  rw [e2] at B
  have H := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (Preorder.lt_of_lt_of_le A B)
    (by grind only : (0:F)< 4000000)
  have Qc := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right cap (Lean.Grind.OrderedRing.mul_pos kp np)
  have C : (4000000:F)*((247*P*Q)*(K*N))=(4000000*247*P*Q)*(K*N) := by grind only
  have Z : (4000000:F)*(250*D*x)=(2000000*(2*D*x))*250 := by grind only
  have T : (3597550*250:F)*(K*N)=(3597550*(K*N))*250 := by grind only
  rw [C,Z] at H
  rw [T] at Qc
  exact (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (by grind only : (0:F)< 250)).mp
    (Preorder.lt_trans H Qc)

theorem triple_norm_sandwich (r q C x y z : F)
    (r0 : 0≤ r) (q0 : 0≤ q) (C0 : 0≤ C) (_x0 : 0≤ x) (y0 : 0≤ y) (z0 : 0≤ z)
    (lower : 1≤ q*(x*y*z)) (hx : r*x≤ C) (hy : r*y≤ C) (hz : r*z≤ C) :
    r^3≤ q*C^3 := by
  have r2 : 0≤ r^2 := Lean.Grind.OrderedRing.sq_nonneg
  have r3 : 0≤ r^3 := by rw [show 3=2+1 by rfl,Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_nonneg r2 r0
  have L := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left lower r3
  have eL : r^3*(q*(x*y*z))=q*((r*x)*(r*y)*(r*z)) := by grind only
  rw [Lean.Grind.Semiring.mul_one,eL] at L
  have xy := IsPreorder.le_trans _ _ _
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hx (Lean.Grind.OrderedRing.mul_nonneg r0 y0))
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hy C0)
  have xyz := IsPreorder.le_trans _ _ _
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right xy (Lean.Grind.OrderedRing.mul_nonneg r0 z0))
    (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hz (Lean.Grind.OrderedRing.mul_nonneg C0 C0))
  have eC : C*C*C=C^3 := by grind only
  rw [eC] at xyz
  exact IsPreorder.le_trans _ _ _ L (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left xyz q0)

end Cubic645GeometryAlgebra
end

/- Source module: Cubic645NormInterface. -/
section

namespace Cubic645Quantile

def floorPrefix (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => floorPrefix s n + n/s

def corrected (n s r : Int) : Int :=
  n*n-s*n+r*(s-r)

private theorem ordinary_step (n s r : Int) :
    corrected (n+1) s (r+1) = corrected n s r + 2*(n-r) := by
  unfold corrected
  grind only

private theorem wrap_step (n s : Int) :
    corrected (n+1) s 0 = corrected n s (s-1) + 2*(n-(s-1)) := by
  unfold corrected
  grind only

theorem floorPrefix_eq_rangeSum (s n : Nat) :
    floorPrefix s n=((List.range n).map (fun j=>j/s)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorPrefix,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

theorem floorPrefix_identity (s n : Nat) (hs : 0< s) :
    2*(s:Int)*(floorPrefix s n:Int) =
      corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) := by
  induction n with
  | zero => simp [floorPrefix,corrected]
  | succ n ih =>
    have qn : (s:Int)*↑(n/s : Nat)+↑(n%s : Nat)=(n:Int) := by
      simpa only [Int.natCast_add,Int.natCast_mul] using
        congrArg (fun v : Nat => (v:Int)) (Nat.div_add_mod n s)
    have hmod : (n+1)%s=(n%s+1)%s := (Nat.mod_add_mod n s 1).symm
    change 2*(s:Int)*↑(floorPrefix s n+n/s : Nat) =
      corrected (↑(n+1 : Nat):Int) (s:Int) (↑((n+1)%s : Nat):Int)
    simp only [Int.natCast_add,Int.natCast_one]
    calc
      _ = 2*(s:Int)*(floorPrefix s n:Int) + 2*((n:Int)-(↑(n%s : Nat):Int)) := by
        rw [←qn]
        grind only
      _ = corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) +
            2*((n:Int)-(↑(n%s : Nat):Int)) := by rw [ih]
      _ = _ := by
        by_cases hc : n%s+1< s
        · have eq : (n+1)%s=n%s+1 := hmod.trans (Nat.mod_eq_of_lt hc)
          rw [eq,Int.natCast_add_one]
          exact (ordinary_step (n:Int) (s:Int) (↑(n%s : Nat):Int)).symm
        · have hm := Nat.mod_lt n hs
          have eq0 : n%s+1=s := by omega
          have eq : (n+1)%s=0 := by rw [hmod,eq0,Nat.mod_self]
          have z : (↑(n%s : Nat):Int)=(s:Int)-1 := by omega
          rw [eq,Int.natCast_zero,z]
          exact (wrap_step (n:Int) (s:Int)).symm

theorem floorPrefix_lower (s n : Nat) (hs : 0< s) :
    (n:Int)*(n:Int)-(s:Int)*(n:Int) ≤ 2*(s:Int)*(floorPrefix s n:Int) := by
  rw [floorPrefix_identity s n hs]
  unfold corrected
  have r0 : (0:Int) ≤ (↑(n%s : Nat):Int) := by omega
  have r1 : (0:Int) ≤ (s:Int)-(↑(n%s : Nat):Int) := by
    have h := Nat.mod_lt n hs
    omega
  have prod := Int.mul_nonneg r0 r1
  omega

def stripBound (r s n : Int) : Int := n*r*s-n*n

theorem six_strip_capacity (r s k a b c : Int)
    (haP : s*a≤ stripBound r s k) (haN : -(s*a)≤ stripBound r s k)
    (hbP : s*b≤ stripBound r s (2*k)) (hbN : -(s*b)≤ stripBound r s (2*k))
    (hcP : s*c≤ stripBound r s (3*k)) (hcN : -(s*c)≤ stripBound r s (3*k)) :
    s*(2*a+2*b+c) ≤ 9*k*r*s-19*k*k ∧ -(s*(2*a+2*b+c)) ≤ 9*k*r*s-19*k*k := by
  have ec : 2*stripBound r s k+2*stripBound r s (2*k)+stripBound r s (3*k) =
      9*k*r*s-19*k*k := by unfold stripBound; grind only
  have ed : s*(2*a+2*b+c)=2*(s*a)+2*(s*b)+s*c := by grind only
  rw [ed,←ec]
  constructor <;> omega

end Cubic645Quantile

namespace Cubic645Occupancy

def prefixCount (xs : List Nat) (d : Nat) : Nat :=
  xs.countP (fun x=>decide (x< d))

def deficit (d : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x=>d-x)).sum

theorem prefixCount_succ (xs : List Nat) (d : Nat) :
    prefixCount xs (d+1)=prefixCount xs d+xs.count d := by
  unfold prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    by_cases lt : x< d
    · have lt' : x< d+1 := by omega
      have ne : x≠ d := by omega
      simp [lt,lt',ne] <;> omega
    · by_cases eq : x=d
      · subst x
        simp <;> omega
      · have lt' : ¬x< d+1 := by omega
        simp [lt,lt',eq]

theorem prefix_capacity (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤ s) : prefixCount xs d≤ d*s := by
  induction d with
  | zero => simp [prefixCount]
  | succ d ih =>
    rw [prefixCount_succ,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (cap d)

theorem deficit_succ (xs : List Nat) (d : Nat) :
    deficit (d+1) xs=deficit d xs+prefixCount xs (d+1) := by
  unfold deficit prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.countP_cons,ih]
    by_cases h : x< d+1 <;> simp [h] <;> omega

theorem support_integral (xs : List Nat) (d : Nat) :
    d*xs.length≤ xs.sum+deficit d xs := by
  unfold deficit
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

private theorem deficit_zero (xs : List Nat) : deficit 0 xs=0 := by
  unfold deficit
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.zero_sub,Nat.zero_add]
    simpa only [Nat.zero_sub] using ih

theorem twice_deficit_bound (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤ s) : 2*deficit d xs≤ s*d*(d+1) := by
  induction d with
  | zero => simp [deficit_zero]
  | succ d ih =>
    have pre := prefix_capacity xs (d+1) s cap
    have ec : s*(d+1)*((d+1)+1)=s*d*(d+1)+2*((d+1)*s) := by grind only
    rw [deficit_succ,ec]
    omega

theorem cap_sum_corrected (s : Nat) (xs : List Nat) (hs : 0< s)
    (cap : ∀ j, xs.count j≤ s) :
    Cubic645Quantile.corrected (xs.length:Int) (s:Int) (↑(xs.length%s : Nat):Int)
      ≤ 2*(s:Int)*(xs.sum:Int) := by
  let S : Int := s
  let N : Int := xs.length
  let D : Int := (↑(xs.length/s : Nat):Int)
  let U : Int := (↑(xs.length%s : Nat):Int)
  let sum : Int := xs.sum
  let Qd : Int := deficit (xs.length/s) xs
  change Cubic645Quantile.corrected N S U ≤ 2*S*sum
  have hS : 0≤ S := by dsimp only [S]; omega
  have hU : 0≤ U := by dsimp only [U]; omega
  have Ucap : 0≤ S-U := by
    have hh := Nat.mod_lt xs.length hs
    dsimp only [S,U]
    omega
  have qn : N=S*D+U := by
    simpa only [N,S,D,U,Int.natCast_add,Int.natCast_mul] using
      (congrArg (fun w : Nat => (w:Int)) (Nat.div_add_mod xs.length s)).symm
  have support : D*N≤ sum+Qd := by
    simpa only [D,N,sum,Qd,Int.natCast_add,Int.natCast_mul] using
      Int.ofNat_le.mpr (support_integral xs (xs.length/s))
  have two : ((2:Nat):Int)=2 := by decide
  have dcap : 2*Qd≤ S*D*(D+1) := by
    simpa only [S,D,Qd,Int.natCast_add,Int.natCast_mul,Int.natCast_one,two] using
      Int.ofNat_le.mpr (twice_deficit_bound xs (xs.length/s) s cap)
  have p1 := Int.mul_le_mul_of_nonneg_left support (show 0≤ 2*S by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left dcap hS
  have mulsum : 2*S*(sum+Qd)=2*S*sum+S*(2*Qd) := by grind only
  rw [mulsum] at p1
  have bound : 2*S*(D*N)-S*(S*D*(D+1))≤ 2*S*sum := by omega
  have alg : 2*S*(D*N)-S*(S*D*(D+1))=Cubic645Quantile.corrected N S U := by
    rw [qn]
    unfold Cubic645Quantile.corrected
    grind only
  rwa [alg] at bound

theorem cap_sum_ge_floorPrefix (s : Nat) (xs : List Nat) (hs : 0< s)
    (cap : ∀ j, xs.count j≤ s) : Cubic645Quantile.floorPrefix s xs.length≤ xs.sum := by
  have h := cap_sum_corrected s xs hs cap
  rw [←Cubic645Quantile.floorPrefix_identity s xs.length hs] at h
  have hS : (0:Int)< 2*(s:Int) := by omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left h hS)

end Cubic645Occupancy

namespace Cubic645SelectedStrips

open Cubic645Occupancy

theorem fst_count_cap (s : Nat) (cols : List (Nat×Nat))
    (nd : cols.Nodup) (bounds : ∀ p∈ cols, p.2< s) (r : Nat) :
    (cols.map Prod.fst).count r≤ s := by
  let fiber := cols.filter (fun p=>p.1==r)
  let ws := fiber.map Prod.snd
  have same : (cols.map Prod.fst).count r=ws.length := by
    simp only [List.count_eq_length_filter,List.filter_map,List.length_map,ws,fiber,Function.comp_def]
  have nf : fiber.Nodup := List.Pairwise.filter _ nd
  have nw : ws.Nodup := by
    unfold ws List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nf
    intro a b ha hb ne he
    have a1 : a.1=r := beq_iff_eq.mp (List.mem_filter.mp ha).2
    have b1 : b.1=r := beq_iff_eq.mp (List.mem_filter.mp hb).2
    exact ne (Prod.ext (a1.trans b1.symm) he)
  have hsub : ws ⊆ List.range s := by
    intro w hw
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hw
    rw [←e,List.mem_range]
    exact bounds p (List.mem_filter.mp hp).1
  have h := nw.length_le_of_subset hsub
  rwa [same,←List.length_range (n:=s)]

theorem injected_projection_cap {n r s : Nat}
    (cols : Fin n→ Fin r×Fin s) (inj : Function.Injective cols)
    (is : List (Fin n)) (nis : is.Nodup) (a : Nat) :
    (is.map (fun i=>(cols i).1.val)).count a≤ s := by
  let f := fun i : Fin n=>((cols i).1.val,(cols i).2.val)
  let v := is.map f
  have fi : Function.Injective f := by
    intro i j h
    apply inj
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have nv : v.Nodup := by
    unfold v List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h'=>h (fi h')) nis
  have b : ∀ p∈ v, p.2< s := by
    intro p hp
    obtain ⟨i,hi,e⟩:=List.mem_map.mp hp
    rw [←e]
    exact (cols i).2.isLt
  simpa only [v,f,List.map_map,Function.comp_def] using fst_count_cap s v nv b a

def reflect (r : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun x=>r-1-x)

private theorem reflect_count_lt (r a : Nat) (ha : a< r) (xs : List Nat)
    (bounds : ∀ x∈ xs, x< r) : (reflect r xs).count a=xs.count (r-1-a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈ xs, z< r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    unfold reflect at ih ⊢
    rw [List.map_cons,List.count_cons,List.count_cons,ih ht]
    by_cases e : x=r-1-a
    · simp [e] <;> omega
    · have e' : r-1-x≠ a := by omega
      simp [e,e']

theorem reflect_cap (r s : Nat) (hr : 0< r) (xs : List Nat)
    (bounds : ∀ x∈ xs, x< r) (cap : ∀ x, xs.count x≤ s) :
    ∀ a, (reflect r xs).count a≤ s := by
  intro a
  by_cases ha : a< r
  · rw [reflect_count_lt r a ha xs bounds]
    exact cap _
  · have notin : a∉ reflect r xs := by
      intro hm
      obtain ⟨w,hw,e⟩:=List.mem_map.mp hm
      omega
    rw [List.count_eq_zero_of_not_mem notin]
    exact Nat.zero_le _

theorem reflect_sum (r : Nat) (hr : 0< r) (xs : List Nat)
    (bounds : ∀ x∈ xs, x< r) :
    ((reflect r xs).sum:Int)=(xs.length:Int)*((r:Int)-1)-(xs.sum:Int) := by
  unfold reflect
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := bounds x (List.mem_cons_self ..)
    have ht : ∀ z∈ xs, z< r := fun z hz=>bounds z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ]
    rw [ih ht]
    have hx1 : x≤ r-1 := by omega
    rw [Int.natCast_sub hx1,Int.natCast_sub (show 1≤ r by omega),Int.natCast_one]
    grind only

private theorem cap_sum_plain (s : Nat) (hs : 0< s) (xs : List Nat)
    (cap : ∀ j, xs.count j≤ s) :
    (xs.length:Int)*(xs.length:Int)-(s:Int)*(xs.length:Int)≤ 2*(s:Int)*(xs.sum:Int) := by
  have low := Cubic645Quantile.floorPrefix_lower s xs.length hs
  have cc := Int.ofNat_le.mpr (cap_sum_ge_floorPrefix s xs hs cap)
  have mul := Int.mul_le_mul_of_nonneg_left cc (show (0:Int)≤ 2*(s:Int) by omega)
  omega

theorem strip_upper_bound (r s : Nat) (hr : 0< r) (hs : 0< s)
    (p n : List Nat) (eqLen : p.length=n.length)
    (pBounds : ∀ a∈ p, a< r)
    (pCap : ∀ a, p.count a≤ s) (nCap : ∀ a, n.count a≤ s) :
    (s:Int)*((p.sum:Int)-(n.sum:Int))≤ Cubic645Quantile.stripBound (r:Int) (s:Int) (p.length:Int) := by
  have pb := cap_sum_plain s hs (reflect r p) (reflect_cap r s hr p pBounds pCap)
  have nb := cap_sum_plain s hs n nCap
  have rp : (reflect r p).length=p.length := by simp [reflect]
  rw [rp] at pb
  rw [←eqLen] at nb
  have eq := reflect_sum r hr p pBounds
  let T : Int := p.length
  let R : Int := r
  let S : Int := s
  let P : Int := p.sum
  let N : Int := n.sum
  let F : Int := (reflect r p).sum
  change T*T-S*T≤ 2*S*F at pb
  change T*T-S*T≤ 2*S*N at nb
  change F=T*(R-1)-P at eq
  change S*(P-N)≤ Cubic645Quantile.stripBound R S T
  have balance : 2*(S*(P-N))+2*S*F+2*S*N=2*S*(R-1)*T := by
    rw [eq]
    grind only
  have ringId : 2*Cubic645Quantile.stripBound R S T+(T*T-S*T)+(T*T-S*T)=2*S*(R-1)*T := by
    unfold Cubic645Quantile.stripBound
    grind only
  omega

theorem actual_strip_two_sided {n r s : Nat} (hr : 0< r) (hs : 0< s)
    (cols : Fin n→ Fin r×Fin s) (inj : Function.Injective cols)
    (positives negatives : List (Fin n)) (pnd : positives.Nodup) (nnd : negatives.Nodup)
    (equal : positives.length=negatives.length) :
    let f := fun i : Fin n=>(cols i).1.val
    let v := ((positives.map f).sum:Int)-((negatives.map f).sum:Int)
    (s:Int)*v≤ Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) ∧
    -((s:Int)*v)≤ Cubic645Quantile.stripBound (r:Int) (s:Int) (positives.length:Int) := by
  let f := fun i : Fin n=>(cols i).1.val
  let p := positives.map f
  let n' := negatives.map f
  have bp : ∀ x∈ p, x< r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have bn : ∀ x∈ n', x< r := by
    intro x h
    obtain ⟨i,hi,e⟩:=List.mem_map.mp h
    rw [←e]
    exact (cols i).1.isLt
  have pc := injected_projection_cap cols inj positives pnd
  have nc := injected_projection_cap cols inj negatives nnd
  have nn : p.length=n'.length := by simpa only [p,n',List.length_map]
  have L := strip_upper_bound r s hr hs p n' nn bp pc nc
  have U := strip_upper_bound r s hr hs n' p nn.symm bn nc pc
  simp only [p,n',List.length_map] at L U
  rw [←equal] at U
  constructor
  · exact L
  · have ex : -((s:Int)*((p.sum:Int)-(n'.sum:Int)))=(s:Int)*((n'.sum:Int)-(p.sum:Int)) := by
      grind only
    change -((s:Int)*((p.sum:Int)-(n'.sum:Int)))≤ _
    rw [ex]
    exact U

end Cubic645SelectedStrips

namespace Cubic645SixPhase

open Cubic645SelectedStrips Cubic645Quantile

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

theorem six_phase_count (k : Nat) (p : Nat→ Bool) :
    (List.range (k*6)).countP (fun i=>p (i%6))=k*(List.range 6).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (List.range ((k+1)*6)).countP (fun i=>p (i%6))=(k+1)*(List.range 6).countP p
    rw [Nat.add_mul,Nat.one_mul,List.range_add,List.countP_append,ih,List.countP_map]
    have er : (List.range 6).countP ((fun i=>p (i%6)) ∘ (fun i=>k*6+i)) =
        (List.range 6).countP p := by
      apply List.countP_congr
      intro i hi
      have il := List.mem_range.mp hi
      have hv : (k*6+i)%6=i := by omega
      simp only [Function.comp_def,hv]
    rw [er,Nat.add_mul,Nat.one_mul]

theorem six_phase_fin_count (k : Nat) (p : Nat→ Bool) :
    ((List.finRange (k*6)).filter (fun i=>p (i.val%6))).length=k*(List.range 6).countP p := by
  have h := congrArg (fun l : List Nat=>l.countP (fun i=>p (i%6))) (fin_range_values (k*6))
  rw [List.countP_map] at h
  rw [←List.countP_eq_length_filter]
  exact h.trans (six_phase_count k p)

def phaseTop {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (6-j≤ phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i< j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→ Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→ Nat) (xs : List I) : Int :=
  (xs.map (fun i=>(2*(phase i:Int)-5)*(coord i:Int))).sum

theorem six_phase_decomp {I : Type} (phase coord : I→ Nat) (xs : List I)
    (lt6 : ∀ i∈ xs, phase i< 6) :
    phaseWeighted phase coord xs =
      2*phaseDelta 1 phase coord xs+2*phaseDelta 2 phase coord xs+phaseDelta 3 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt6 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt6 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨ phase x=1∨ phase x=2∨ phase x=3∨ phase x=4∨ phase x=5 := by omega
    rcases split with h0|h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0,Int.natCast_add] at step ⊢ <;>
      simp at step ⊢ <;> first | omega | linarith only [step]

def canonicalPhase {n : Nat} (i : Fin n) : Nat := i.val%6

theorem canonical_top_count (k j : Nat) (h : j=1∨ j=2∨ j=3) :
    (phaseTop j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseTop canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (6-j≤ v))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (6-1≤ i))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-2≤ i))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (6-3≤ i))=3 := by decide
    rw [b]

theorem canonical_bottom_count (k j : Nat) (h : j=1∨ j=2∨ j=3) :
    (phaseBottom j canonicalPhase (List.finRange (k*6))).length=k*j := by
  unfold phaseBottom canonicalPhase
  rw [six_phase_fin_count k (fun v=>decide (v< j))]
  rcases h with rfl|rfl|rfl
  · have b : (List.range 6).countP (fun i=>decide (i< 1))=1 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i< 2))=2 := by decide
    rw [b]
  · have b : (List.range 6).countP (fun i=>decide (i< 3))=3 := by decide
    rw [b]

def actual_weighted_first {k r s : Nat} (cols : Fin (k*6)→ Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).1.val) (List.finRange (k*6))

theorem actual_six_phase_first {k r s : Nat} (hr : 0< r) (hs : 0< s)
    (cols : Fin (k*6)→ Fin r×Fin s) (inj : Function.Injective cols) :
    (s:Int)*actual_weighted_first cols≤ 9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) ∧
    -((s:Int)*actual_weighted_first cols)≤ 9*(k:Int)*(r:Int)*(s:Int)-19*(k:Int)*(k:Int) := by
  let xs := List.finRange (k*6)
  let ph := canonicalPhase (n:=k*6)
  let coord := fun i=>(cols i).1.val
  have delta (j : Nat) (hj : j=1∨ j=2∨ j=3) :
      (s:Int)*phaseDelta j ph coord xs≤ stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) ∧
      -((s:Int)*phaseDelta j ph coord xs)≤ stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) := by
    let pp := phaseTop j ph xs
    let nn := phaseBottom j ph xs
    have hp : pp.length=k*j := canonical_top_count k j hj
    have hn : nn.length=k*j := canonical_bottom_count k j hj
    have pnd : pp.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have nnd : nn.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have aa := actual_strip_two_sided hr hs cols inj pp nn pnd nnd (hp.trans hn.symm)
    change (s:Int)*phaseDelta j ph coord xs≤ stripBound (r:Int) (s:Int) (pp.length:Int) ∧
        -((s:Int)*phaseDelta j ph coord xs)≤ stripBound (r:Int) (s:Int) (pp.length:Int) at aa
    rw [hp,Int.natCast_mul,Int.mul_comm (k:Int) (j:Int)] at aa
    exact aa
  have a := delta 1 (by decide)
  have b := delta 2 (by decide)
  have c := delta 3 (by decide)
  change (s:Int)*phaseWeighted ph coord xs≤ _ ∧ -((s:Int)*phaseWeighted ph coord xs)≤ _
  have phi : ∀ i∈ xs, ph i< 6 := by
    intro i hi
    exact Nat.mod_lt _ (by decide)
  rw [six_phase_decomp ph coord xs phi]
  exact six_strip_capacity (r:Int) (s:Int) (k:Int) _ _ _
    (by simpa only [Int.natCast_one,Int.one_mul] using a.1)
    (by simpa only [Int.natCast_one,Int.one_mul] using a.2)
    (by exact b.1) (by exact b.2) (by exact c.1) (by exact c.2)

theorem actual_six_phase_second {k r s : Nat} (hr : 0< r) (hs : 0< s)
    (cols : Fin (k*6)→ Fin r×Fin s) (inj : Function.Injective cols) :
    let w := phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))
    (r:Int)*w≤ 9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) ∧
    -((r:Int)*w)≤ 9*(k:Int)*(s:Int)*(r:Int)-19*(k:Int)*(k:Int) := by
  let sw := fun i : Fin (k*6)=>((cols i).2,(cols i).1)
  have si : Function.Injective sw := by
    intro i j h
    apply inj
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  exact actual_six_phase_first hs hr sw si

end Cubic645SixPhase

namespace Cubic645NormInterface

open Cubic645SixPhase

private theorem normalize494 (k r s t : Int) (hk : 0< k) (hs : 0< s)
    (shape : 768*r*s< 4750*k)
    (plus : s*t≤ 9*k*r*s-19*k*k) (minus : -(s*t)≤ 9*k*r*s-19*k*k) :
    250*t< 247*(6*k*r) ∧ -(250*t)< 247*(6*k*r) := by
  have margin : 0< k*(4750*k-768*r*s) :=
    Int.mul_pos hk (by omega)
  have budget : 250*(9*k*r*s-19*k*k)+k*(4750*k-768*r*s)=s*(247*(6*k*r)) := by
    grind only
  have pp := Int.mul_le_mul_of_nonneg_left plus (by decide : (0:Int)≤ 250)
  have pm := Int.mul_le_mul_of_nonneg_left minus (by decide : (0:Int)≤ 250)
  have e1 : s*(250*t)=250*(s*t) := by grind only
  have e2 : s*(-(250*t))=250*(-(s*t)) := by grind only
  have h1 : s*(250*t)< s*(247*(6*k*r)) := by omega
  have h2 : s*(-(250*t))< s*(247*(6*k*r)) := by omega
  have hS : 0≤ s := by omega
  exact ⟨Int.lt_of_mul_lt_mul_left h1 hS,Int.lt_of_mul_lt_mul_left h2 hS⟩

theorem actual_first_494 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (768:Int)*(r:Int)*(s:Int)< 4750*(k:Int))
    (cols : Fin (k*6)→ Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_first cols< 247*(6*(k:Int)*(r:Int)) ∧
    -(250*actual_weighted_first cols)< 247*(6*(k:Int)*(r:Int)) := by
  have h := actual_six_phase_first hr hs cols inj
  exact normalize494 (k:Int) (r:Int) (s:Int) _ (by omega) (by omega) shape h.1 h.2

def actual_weighted_second {k r s : Nat} (cols : Fin (k*6)→ Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*6))

theorem actual_second_494 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (768:Int)*(r:Int)*(s:Int)< 4750*(k:Int))
    (cols : Fin (k*6)→ Fin r×Fin s) (inj : Function.Injective cols) :
    250*actual_weighted_second cols< 247*(6*(k:Int)*(s:Int)) ∧
    -(250*actual_weighted_second cols)< 247*(6*(k:Int)*(s:Int)) := by
  have h := actual_six_phase_second hr hs cols inj
  have equiv : (768:Int)*(s:Int)*(r:Int)=768*(r:Int)*(s:Int) := by grind only
  have sh : (768:Int)*(s:Int)*(r:Int)< 4750*(k:Int) := by rwa [equiv]
  exact normalize494 (k:Int) (s:Int) (r:Int) _ (by omega) (by omega) sh h.1 h.2

def rawSecondExponent {k r s : Nat} (cols : Fin (k*6)→ Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum

def sumSecond {k r s : Nat} (cols : Fin (k*6)→ Fin r×Fin s) : Int :=
  ((List.finRange (k*6)).map (fun i=>((cols i).2.val:Int))).sum

theorem second_phase_centering {k r s : Nat} (cols : Fin (k*6)→ Fin r×Fin s) :
    actual_weighted_second cols=2*rawSecondExponent cols-5*sumSecond cols := by
  unfold actual_weighted_second phaseWeighted rawSecondExponent sumSecond
  let ixs := List.finRange (k*6)
  have all (l : List (Fin (k*6))) :
      (l.map (fun i=>(2*(canonicalPhase i:Int)-5)*((cols i).2.val:Int))).sum =
        2*(l.map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum -
        5*(l.map (fun i=>((cols i).2.val:Int))).sum := by
    induction l with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  exact all ixs

theorem norm_exponent_span_494 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (768:Int)*(r:Int)*(s:Int)< 4750*(k:Int))
    (a b : Fin (k*6)→ Fin r×Fin s) (ia : Function.Injective a) (ib : Function.Injective b)
    (same_cols_sum : sumSecond a=sumSecond b) :
    250*(rawSecondExponent a-rawSecondExponent b)< 247*(6*(k:Int)*(s:Int)) := by
  have h1 := (actual_second_494 hk hr hs shape a ia).1
  have h2 := (actual_second_494 hk hr hs shape b ib).2
  rw [second_phase_centering,same_cols_sum] at h1
  rw [second_phase_centering] at h2
  omega

private theorem int_perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons,Int.add_assoc,Int.add_left_comm,Int.add_comm]
  | trans p q hp hq => exact hp.trans hq

theorem same_columns_sum_of_perm {k r s : Nat} (a b : Fin (k*6)→ Fin r×Fin s)
    (perm : ((List.finRange (k*6)).map a).Perm ((List.finRange (k*6)).map b)) :
    sumSecond a=sumSecond b := by
  have h := int_perm_sum (perm.map (fun i : Fin r×Fin s=>(i.2.val:Int)))
  simpa only [sumSecond,List.map_map,Function.comp_def] using h

theorem mapped_bijection_perm {n : Nat} {A : Type} (cols : Fin n→ A) (v : Fin n→ Fin n)
    (inj : Function.Injective v) (surj : ∀ j, ∃ i, v i=j) :
    ((List.finRange n).map (fun i=>cols (v i))).Perm ((List.finRange n).map cols) := by
  have nd : ((List.finRange n).map v).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h' => h (inj h')) (List.nodup_finRange n)
  have pv : ((List.finRange n).map v).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro j
    constructor
    · intro h
      exact List.mem_finRange j
    · intro h
      obtain ⟨i,e⟩:=surj j
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩
  simpa only [List.map_map,Function.comp_def] using pv.map cols

theorem norm_span_same_selected_minor {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (768:Int)*(r:Int)*(s:Int)< 4750*(k:Int))
    (cols : Fin (k*6)→ Fin r×Fin s) (inj : Function.Injective cols)
    (v w : Fin (k*6)→ Fin (k*6)) (vi : Function.Injective v) (wi : Function.Injective w)
    (vs : ∀ j,∃ i,v i=j) (ws : ∀ j,∃ i,w i=j) :
    250*(rawSecondExponent (fun i=>cols (v i))-rawSecondExponent (fun i=>cols (w i)))<
      247*(6*(k:Int)*(s:Int)) := by
  let a := fun i=>cols (v i)
  let b := fun i=>cols (w i)
  have pa := mapped_bijection_perm cols v vi vs
  have pb := mapped_bijection_perm cols w wi ws
  exact norm_exponent_span_494 hk hr hs shape a b (inj.comp vi) (inj.comp wi)
    (same_columns_sum_of_perm a b (pa.trans pb.symm))

end Cubic645NormInterface
end

/- Source module: Cubic590NormWindow. -/
section

namespace Cubic590FivePhase

open Cubic645SelectedStrips Cubic645Quantile

theorem five_strip_capacity (r s k a b : Int)
    (a1 : s*a≤ stripBound r s k) (a2 : -(s*a)≤ stripBound r s k)
    (b1 : s*b≤ stripBound r s (2*k)) (b2 : -(s*b)≤ stripBound r s (2*k)) :
    s*(a+b)≤ 3*k*r*s-5*k*k ∧ -(s*(a+b))≤ 3*k*r*s-5*k*k := by
  unfold stripBound at a1 a2 b1 b2
  rw [Int.mul_add]
  grind only

theorem fixed_shape_capacity (r s k w : Int) (kh : 0< k)
    (shape : 193*r*s< 1000*k)
    (bound : s*w≤ 3*k*r*s-5*k*k ∧ -(s*w)≤ 3*k*r*s-5*k*k) :
    1000*(s*w)< 407*(5*k)*r*s ∧ -(1000*(s*w))< 407*(5*k)*r*s := by
  have H := Int.mul_lt_mul_of_pos_left shape (c:=5*k) (by omega : 0< 5*k)
  grind only

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

theorem five_phase_count (k : Nat) (p : Nat→ Bool) :
    (List.range (k*5)).countP (fun i=>p (i%5))=k*(List.range 5).countP p := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (List.range ((k+1)*5)).countP (fun i=>p (i%5))=(k+1)*(List.range 5).countP p
    rw [Nat.add_mul,Nat.one_mul,List.range_add,List.countP_append,ih,List.countP_map]
    have er : (List.range 5).countP ((fun i=>p (i%5)) ∘ (fun i=>k*5+i)) =
        (List.range 5).countP p := by
      apply List.countP_congr
      intro i hi
      have il := List.mem_range.mp hi
      have hv : (k*5+i)%5=i := by omega
      simp only [Function.comp_def,hv]
    rw [er,Nat.add_mul,Nat.one_mul]

theorem five_phase_fin_count (k : Nat) (p : Nat→ Bool) :
    ((List.finRange (k*5)).filter (fun i=>p (i.val%5))).length=k*(List.range 5).countP p := by
  have h := congrArg (fun l : List Nat=>l.countP (fun i=>p (i%5))) (fin_range_values (k*5))
  rw [List.countP_map] at h
  rw [←List.countP_eq_length_filter]
  exact h.trans (five_phase_count k p)

def phaseTop {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (5-j≤ phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i< j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→ Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→ Nat) (xs : List I) : Int :=
  (xs.map (fun i=>((phase i:Int)-2)*(coord i:Int))).sum

theorem five_phase_decomp {I : Type} (phase coord : I→ Nat) (xs : List I)
    (lt5 : ∀ i∈ xs, phase i< 5) :
    phaseWeighted phase coord xs =
      phaseDelta 1 phase coord xs+phaseDelta 2 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt5 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt5 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨ phase x=1∨ phase x=2∨ phase x=3∨ phase x=4 := by omega
    rcases split with h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0] at step ⊢ <;>
      simp at step ⊢ <;> first | omega | linarith only [step]

def canonicalPhase {n : Nat} (i : Fin n) : Nat := i.val%5

theorem canonical_top_count (k j : Nat) (h : j=1∨ j=2) :
    (phaseTop j canonicalPhase (List.finRange (k*5))).length=k*j := by
  unfold phaseTop canonicalPhase
  rw [five_phase_fin_count k (fun v=>decide (5-j≤ v))]
  rcases h with rfl|rfl
  · have b : (List.range 5).countP (fun i=>decide (5-1≤ i))=1 := by decide
    rw [b]
  · have b : (List.range 5).countP (fun i=>decide (5-2≤ i))=2 := by decide
    rw [b]

theorem canonical_bottom_count (k j : Nat) (h : j=1∨ j=2) :
    (phaseBottom j canonicalPhase (List.finRange (k*5))).length=k*j := by
  unfold phaseBottom canonicalPhase
  rw [five_phase_fin_count k (fun v=>decide (v< j))]
  rcases h with rfl|rfl
  · have b : (List.range 5).countP (fun i=>decide (i< 1))=1 := by decide
    rw [b]
  · have b : (List.range 5).countP (fun i=>decide (i< 2))=2 := by decide
    rw [b]

def actual_weighted_first {k r s : Nat} (cols : Fin (k*5)→ Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).1.val) (List.finRange (k*5))

theorem actual_five_phase_first {k r s : Nat} (hr : 0< r) (hs : 0< s)
    (cols : Fin (k*5)→ Fin r×Fin s) (inj : Function.Injective cols) :
    (s:Int)*actual_weighted_first cols≤ 3*(k:Int)*(r:Int)*(s:Int)-5*(k:Int)*(k:Int) ∧
    -((s:Int)*actual_weighted_first cols)≤ 3*(k:Int)*(r:Int)*(s:Int)-5*(k:Int)*(k:Int) := by
  let xs := List.finRange (k*5)
  let ph := canonicalPhase (n:=k*5)
  let coord := fun i=>(cols i).1.val
  have delta (j : Nat) (hj : j=1∨ j=2) :
      (s:Int)*phaseDelta j ph coord xs≤ stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) ∧
      -((s:Int)*phaseDelta j ph coord xs)≤ stripBound (r:Int) (s:Int) ((j:Int)*(k:Int)) := by
    let pp := phaseTop j ph xs
    let nn := phaseBottom j ph xs
    have hp : pp.length=k*j := canonical_top_count k j hj
    have hn : nn.length=k*j := canonical_bottom_count k j hj
    have pnd : pp.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have nnd : nn.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
    have aa := actual_strip_two_sided hr hs cols inj pp nn pnd nnd (hp.trans hn.symm)
    change (s:Int)*phaseDelta j ph coord xs≤ stripBound (r:Int) (s:Int) (pp.length:Int) ∧
        -((s:Int)*phaseDelta j ph coord xs)≤ stripBound (r:Int) (s:Int) (pp.length:Int) at aa
    rw [hp,Int.natCast_mul,Int.mul_comm (k:Int) (j:Int)] at aa
    exact aa
  have a := delta 1 (by decide)
  have b := delta 2 (by decide)
  change (s:Int)*phaseWeighted ph coord xs≤ _ ∧ -((s:Int)*phaseWeighted ph coord xs)≤ _
  have phi : ∀ i∈ xs, ph i< 5 := by
    intro i hi
    exact Nat.mod_lt _ (by decide)
  rw [five_phase_decomp ph coord xs phi]
  exact five_strip_capacity (r:Int) (s:Int) (k:Int) _ _
    (by simpa only [Int.natCast_one,Int.one_mul] using a.1)
    (by simpa only [Int.natCast_one,Int.one_mul] using a.2)
    b.1 b.2

theorem actual_five_phase_second {k r s : Nat} (hr : 0< r) (hs : 0< s)
    (cols : Fin (k*5)→ Fin r×Fin s) (inj : Function.Injective cols) :
    let w := phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*5))
    (r:Int)*w≤ 3*(k:Int)*(s:Int)*(r:Int)-5*(k:Int)*(k:Int) ∧
    -((r:Int)*w)≤ 3*(k:Int)*(s:Int)*(r:Int)-5*(k:Int)*(k:Int) := by
  let sw := fun i : Fin (k*5)=>((cols i).2,(cols i).1)
  have si : Function.Injective sw := by
    intro i j h
    apply inj
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  exact actual_five_phase_first hs hr sw si

end Cubic590FivePhase

namespace Cubic590NormWindow
open Cubic590FivePhase

theorem scaled_cancel_first {r s k w : Int} (sp : 0< s)
    (h : 1000*(s*w)< 407*(5*k)*r*s ∧ -(1000*(s*w))< 407*(5*k)*r*s) :
    1000*w< 407*(5*k)*r ∧ -(1000*w)< 407*(5*k)*r := by
  constructor
  · apply Int.lt_of_mul_lt_mul_left (a:=s) _ (Int.le_of_lt sp)
    grind only
  · apply Int.lt_of_mul_lt_mul_left (a:=s) _ (Int.le_of_lt sp)
    grind only

theorem actual_first_407 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (193:Int)*(r:Int)*(s:Int)< 1000*(k:Int))
    (cols : Fin (k*5)→ Fin r×Fin s) (inj : Function.Injective cols) :
    1000*actual_weighted_first cols< 407*(5*(k:Int)*(r:Int)) ∧
    -(1000*actual_weighted_first cols)< 407*(5*(k:Int)*(r:Int)) := by
  have h := actual_five_phase_first hr hs cols inj
  have H := fixed_shape_capacity (r:Int) (s:Int) (k:Int) _ (by omega) shape h
  have Q := scaled_cancel_first (s:=(s:Int)) (by omega) H
  grind only

def actual_weighted_second {k r s : Nat} (cols : Fin (k*5)→ Fin r×Fin s) : Int :=
  phaseWeighted canonicalPhase (fun i=>(cols i).2.val) (List.finRange (k*5))

theorem actual_second_407 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (193:Int)*(r:Int)*(s:Int)< 1000*(k:Int))
    (cols : Fin (k*5)→ Fin r×Fin s) (inj : Function.Injective cols) :
    1000*actual_weighted_second cols< 407*(5*(k:Int)*(s:Int)) ∧
    -(1000*actual_weighted_second cols)< 407*(5*(k:Int)*(s:Int)) := by
  have h := actual_five_phase_second hr hs cols inj
  have equiv : (193:Int)*(s:Int)*(r:Int)=193*(r:Int)*(s:Int) := by grind only
  have sh : (193:Int)*(s:Int)*(r:Int)< 1000*(k:Int) := by rwa [equiv]
  have H := fixed_shape_capacity (s:Int) (r:Int) (k:Int)
    (actual_weighted_second cols) (by omega) sh h
  have Q := scaled_cancel_first (s:=(r:Int)) (by omega) H
  grind only

def rawSecondExponent {k r s : Nat} (cols : Fin (k*5)→ Fin r×Fin s) : Int :=
  ((List.finRange (k*5)).map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum

def sumSecond {k r s : Nat} (cols : Fin (k*5)→ Fin r×Fin s) : Int :=
  ((List.finRange (k*5)).map (fun i=>((cols i).2.val:Int))).sum

theorem second_phase_centering {k r s : Nat} (cols : Fin (k*5)→ Fin r×Fin s) :
    actual_weighted_second cols=rawSecondExponent cols-2*sumSecond cols := by
  unfold actual_weighted_second phaseWeighted rawSecondExponent sumSecond
  let ixs := List.finRange (k*5)
  have all (l : List (Fin (k*5))) :
      (l.map (fun i=>((canonicalPhase i:Int)-2)*((cols i).2.val:Int))).sum =
        (l.map (fun i=>(canonicalPhase i:Int)*((cols i).2.val:Int))).sum -
        2*(l.map (fun i=>((cols i).2.val:Int))).sum := by
    induction l with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  exact all ixs

theorem norm_exponent_span_407 {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (193:Int)*(r:Int)*(s:Int)< 1000*(k:Int))
    (a b : Fin (k*5)→ Fin r×Fin s) (ia : Function.Injective a) (ib : Function.Injective b)
    (same_cols_sum : sumSecond a=sumSecond b) :
    500*(rawSecondExponent a-rawSecondExponent b)< 407*(5*(k:Int)*(s:Int)) := by
  have h1 := (actual_second_407 hk hr hs shape a ia).1
  have h2 := (actual_second_407 hk hr hs shape b ib).2
  rw [second_phase_centering,same_cols_sum] at h1
  rw [second_phase_centering] at h2
  omega

private theorem int_perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans p q hp hq => exact hp.trans hq

theorem same_columns_sum_of_perm {k r s : Nat} (a b : Fin (k*5)→ Fin r×Fin s)
    (perm : ((List.finRange (k*5)).map a).Perm ((List.finRange (k*5)).map b)) :
    sumSecond a=sumSecond b := by
  have h := int_perm_sum (perm.map (fun i : Fin r×Fin s=>(i.2.val:Int)))
  simpa only [sumSecond,List.map_map,Function.comp_def] using h

theorem mapped_bijection_perm {n : Nat} {A : Type} (cols : Fin n→ A) (v : Fin n→ Fin n)
    (inj : Function.Injective v) (surj : ∀ j, ∃ i, v i=j) :
    ((List.finRange n).map (fun i=>cols (v i))).Perm ((List.finRange n).map cols) := by
  have nd : ((List.finRange n).map v).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h h' => h (inj h')) (List.nodup_finRange n)
  have pv : ((List.finRange n).map v).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro j
    constructor
    · intro h
      exact List.mem_finRange j
    · intro h
      obtain ⟨i,e⟩:=surj j
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩
  simpa only [List.map_map,Function.comp_def] using pv.map cols

theorem norm_span_same_selected_minor {k r s : Nat} (hk : 0< k) (hr : 0< r) (hs : 0< s)
    (shape : (193:Int)*(r:Int)*(s:Int)< 1000*(k:Int))
    (cols : Fin (k*5)→ Fin r×Fin s) (inj : Function.Injective cols)
    (v w : Fin (k*5)→ Fin (k*5)) (vi : Function.Injective v) (wi : Function.Injective w)
    (vs : ∀ j,∃ i,v i=j) (ws : ∀ j,∃ i,w i=j) :
    500*(rawSecondExponent (fun i=>cols (v i))-rawSecondExponent (fun i=>cols (w i)))<
      407*(5*(k:Int)*(s:Int)) := by
  let a := fun i=>cols (v i)
  let b := fun i=>cols (w i)
  have pa := mapped_bijection_perm cols v vi vs
  have pb := mapped_bijection_perm cols w wi ws
  exact norm_exponent_span_407 hk hr hs shape a b (inj.comp vi) (inj.comp wi)
    (same_columns_sum_of_perm a b (pa.trans pb.symm))

end Cubic590NormWindow
end

/- Source module: Cubic590PermutationBounds. -/
section

namespace Cubic590Window

open CubicPermutationWindow CubicCanonicalArchCapacity
open Cubic590FivePhase Cubic590NormWindow
open Lean.Grind

theorem exponent_cast_is_quantile {K R S : Nat}
    (cols : Fin (K*5)→ Fin R×Fin S) (p : SignedPermutation (K*5)) :
    ((exponentOf (fun i => i.val%5) (fun j => (cols j).2.val) p : Nat):Int) =
      rawSecondExponent (fun i => cols (p.fn i)) := by
  unfold exponentOf rawSecondExponent
  rw [int_cast_nat_sum]
  simp only [List.map_map,Function.comp_def,Int.natCast_mul,canonicalPhase]

theorem actual_quantile_laurent_window_590 {K R S : Nat}
    (hK : 0< K) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*5)→ Fin R×Fin S) (ci : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (coef : Fin (K*5)→ Fin (K*5)→ Int)
    (ps : List (SignedPermutation (K*5))) (psne : ps≠[]) :
    ∃ nmin D : Nat, (500:Int)*(D:Int)< 407*(5*(K:Int)*(S:Int)) ∧
      ∀ t ∈ ps.map (permutationTerm coef (fun i=>i.val%5)
        (fun j=>(cols j).1.val) (fun j=>(cols j).2.val)),
          nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
  let e : Fin (K*5)→ Nat := fun i=>i.val%5
  let w : Fin (K*5)→ Nat := fun j=>(cols j).2.val
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf e w) ps psne
  obtain ⟨z,hz,hhi⟩ := max_nat_on_nonempty (exponentOf e w) ps psne
  have span := norm_span_same_selected_minor hK hR hS shape cols ci z.fn p.fn z.inj p.inj z.surj p.surj
  rw [←exponent_cast_is_quantile cols z,←exponent_cast_is_quantile cols p] at span
  change (500:Int)*((exponentOf e w z:Int)-(exponentOf e w p:Int))< 407*(5*(K:Int)*(S:Int)) at span
  have epz := hlo z hz
  refine ⟨exponentOf e w p,exponentOf e w z-exponentOf e w p,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  change exponentOf e w p≤ exponentOf e w v ∧ exponentOf e w v≤
    exponentOf e w p+(exponentOf e w z-exponentOf e w p)
  exact ⟨hlo v hv,by have h:=hhi v hv; omega⟩

theorem doubledCenter_first_590 {K R S : Nat}
    (cols : Fin (K*5)→ Fin R×Fin S) (p : SignedPermutation (K*5)) :
    doubledCenter 5 (rowPhase (K:=K) (L:=5)) (fun j=>(cols j).1.val) p =
      2*actual_weighted_first (fun i=>cols (p.fn i)) := by
  have h (d:Int) : 2*d-(5:Int)+1=2*(d-2) := by omega
  have c5 : ((5:Nat):Int)=(5:Int) := rfl
  unfold doubledCenter actual_weighted_first phaseWeighted
  simp only [canonicalPhase,rowPhase,c5,h]
  have pull (xs : List (Fin (K*5))) :
      (xs.map (fun i=>(2*(((i.val%5:Nat):Int)-2))*(↑(cols (p.fn i)).1.val:Int))).sum =
      2*(xs.map (fun i=>(((i.val%5:Nat):Int)-2)*(↑(cols (p.fn i)).1.val:Int))).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  exact pull (List.finRange (K*5))

private theorem lift_budget_natAbs (u a b : Int)
    (ha : 500*u< 407*(5*a*b)) (hb : -(500*u)< 407*(5*a*b)) :
    (2500:Int)*(u.natAbs:Int)< 407*(a*5)*5*b := by
  have e : 407*(a*5)*5*b=5*(407*(5*a*b)) := by grind only
  rw [e]
  by_cases h : 0≤ u
  · rw [Int.natAbs_of_nonneg h]
    omega
  · rw [Int.ofNat_natAbs_of_nonpos (by omega : u≤ 0)]
    omega

theorem actual_first_doubled_budget_590 {K R S : Nat}
    (hK : 0< K) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*5)→ Fin R×Fin S) (hc : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int)) (p : SignedPermutation (K*5)) :
    2500*(doubledCenter 5 (rowPhase (K:=K) (L:=5)) (fun j=>(cols j).1.val) p).natAbs<
      407*(K*5)*5*R := by
  let r := fun j : Fin (K*5)=>(cols j).1.val
  have h := actual_first_407 hK hR hS shape (fun i=>cols (p.fn i)) (hc.comp p.inj)
  have i := doubledCenter_first_590 cols p
  have hZ : (500:Int)*doubledCenter 5 (rowPhase (K:=K) (L:=5)) r p< 407*(5*(K:Int)*(R:Int)) ∧
      -(500*doubledCenter 5 (rowPhase (K:=K) (L:=5)) r p)< 407*(5*(K:Int)*(R:Int)) := by
    dsimp only [r]
    rw [i]
    omega
  have z := lift_budget_natAbs _ (K:Int) (R:Int) hZ.1 hZ.2
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul]
  change (2500:Int)*((doubledCenter 5 (rowPhase (K:=K) (L:=5)) r p).natAbs:Int) <
    407*((K:Int)*5)*5*(R:Int)
  exact z

end Cubic590Window

end

/- Source module: Cubic590Weight. -/
section

namespace Cubic590Weight
open CubicBivariateTaylor CubicDeterminantConstants Lean.Grind

theorem scaled_two_layer_identity (D u n h0 h1 : Int) :
    2*(2*D^2*(h0^2+h1^2)+4*D*u*n*(h1+2*(n-h0-h1))-
      (D^2+2*D*u-u^2)*n^2) =
    (2*D*h0-(D+u)*n)^2+(2*D*h1-(D-u)*n)^2+
      4*D*(3*u-D)*n*(n-h0-h1) := by
  grind only

theorem scaled_two_layer_weight (D u n h0 h1 d0 d1 d e : Int)
    (Dp : 0≤ D) (up : 0≤ u) (su : D≤ 3*u) (hn : 0≤ n)
    (hs : h0+h1≤ n) (hd : d0+d1≤ d) (he : h1+2*(n-h0-h1)≤ e)
    (h0d : h0^2≤ 2*d0+h0) (h1d : h1^2≤ 2*d1+h1) :
    (D^2+2*D*u-u^2)*n^2≤ 4*D^2*d+4*D*u*n*e+2*D^2*n := by
  have e0 := scaled_two_layer_identity D u n h0 h1
  have sq1 := Int.sq_nonneg (2*D*h0-(D+u)*n)
  have sq2 := Int.sq_nonneg (2*D*h1-(D-u)*n)
  have rem : 0≤ 4*D*(3*u-D)*n*(n-h0-h1) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) Dp)
      (by omega)) hn) (by omega)
  have bl : (D^2+2*D*u-u^2)*n^2≤
      2*D^2*(h0^2+h1^2)+4*D*u*n*(h1+2*(n-h0-h1)) := by omega
  have w0 : h0^2+h1^2≤ 2*d+n := by omega
  have w1 := Int.mul_le_mul_of_nonneg_left w0
    (Int.mul_nonneg (by decide : (0:Int)≤ 2) (Int.sq_nonneg D))
  have w2 := Int.mul_le_mul_of_nonneg_left he
    (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int)≤ 4) Dp) up) hn)
  have e1 : 2*D^2*(2*d+n)=4*D^2*d+2*D^2*n := by grind only
  rw [e1] at w1
  omega

theorem distinct_pairs_gap590 (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    719*ds.length^2 ≤
      1600*(ds.map Prod.fst).sum+880*ds.length*(ds.map Prod.snd).sum+800*ds.length := by
  obtain ⟨hs,hd,he⟩ := layer_budgets ds
  let n := ds.length
  let r0 := (layer 0 ds).length
  let r1 := (layer 1 ds).length
  let d := (ds.map Prod.fst).sum
  let e := (ds.map Prod.snd).sum
  let d0 := (layer 0 ds).sum
  let d1 := (layer 1 ds).sum
  have h0 := distinct_orders_weight (layer 0 ds) (layer_nodup 0 ds hn)
  have h1 := distinct_orders_weight (layer 1 ds) (layer_nodup 1 ds hn)
  change r0+r1≤ n at hs
  change d0+d1≤ d at hd
  change 2*n≤ e+2*r0+r1 at he
  change 2*d0+r0≥ r0*r0 at h0
  change 2*d1+r1≥ r1*r1 at h1
  have z := scaled_two_layer_weight (20:Int) (11:Int) n r0 r1 d0 d1 d e
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
    (by rw [Int.pow_succ,Int.pow_one,←Int.natCast_mul]; omega)
  change 719*(n:Int)^2≤ 1600*(d:Int)+880*(n:Int)*(e:Int)+800*(n:Int) at z
  change 719*n^2≤ 1600*d+880*n*e+800*n
  rw [←Int.ofNat_le]
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((719:Nat):Int)=719 by rfl,
    show ((1600:Nat):Int)=1600 by rfl,show ((880:Nat):Int)=880 by rfl,
    show ((800:Nat):Int)=800 by rfl] using z

def gap (n : Nat) : Nat := 719*n^2-800*n
def weight (n d c : Nat) : Nat := 1600*d+880*n*c
theorem distinct_pairs_not_below (ds : List (Nat×Nat)) (hn : ds.Nodup) :
    gap ds.length ≤ weight ds.length (ds.map Prod.fst).sum (ds.map Prod.snd).sum := by
  have h := distinct_pairs_gap590 ds hn
  unfold gap weight
  omega

theorem exact_gap_after_prefactor (K P : Nat) (hK : 0< K)
    (hP : 2*P=(K-1)*(5*K)) :
    1600*P+2795*(5*K)*K = gap (5*K) := by
  unfold gap
  have p1 : 1600*P=800*((K-1)*(5*K)) := by omega
  have kp : (K-1)*(5*K)+(5*K)=K*(5*K) := by
    calc
    _ = ((K-1)+1)*(5*K) := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤ K)]
  have calc1 : 1600*P+2795*(5*K)*K+800*(5*K)=719*(5*K)^2 := by
    rw [p1]
    calc
    _ = 800*((K-1)*(5*K)+(5*K))+2795*(5*K)*K := by
      rw [Nat.mul_add]; omega
    _ = _ := by rw [kp]; grind only
  omega

end Cubic590Weight
end

/- Source module: Cubic590WeightedCoefficient. -/
section
local instance (priority := 2000) cubicBoundOfNat10 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590WeightedCoefficient
open Lean.Grind CubicBivariateTaylor CubicDeterminantConstants
local instance cubicBoundNatCast83 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
variable {F J : Type} [Lean.Grind.Field F]

theorem pair_degree_sum_590 {n D C : Nat} (ds cs : List Nat)
    (hd : ds∈ degreeCompositions n D) (hc : cs∈ degreeCompositions n C)
    (inj : Function.Injective (fun i : Fin n => (degAt ds i,degAt cs i))) :
    719*n^2≤ 1600*D+880*n*C+800*n := by
  let ps := (List.finRange n).map (fun i =>(degAt ds i,degAt cs i))
  have pd : ps.Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp (fun h e=>h (inj e))
  have b := Cubic590Weight.distinct_pairs_gap590 ps pd
  obtain ⟨dl,dv⟩ := (mem_degreeCompositions n D ds).mp hd
  obtain ⟨cl,cv⟩ := (mem_degreeCompositions n C cs).mp hc
  simpa only [ps,List.length_map,List.length_finRange,List.map_map,Function.comp_def,
    degree_vector_list n ds dl,degree_vector_list n cs cl,dv,cv] using b

theorem bivariate_term_zero_590 {n D C : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : J→ F) (ds cs : List Nat)
    (hd : ds∈ degreeCompositions n D) (hc : cs∈ degreeCompositions n C)
    (low : 1600*D+880*n*C+800*n< 719*n^2)
    (alt : ∀ M : Fin n→ J→ F, ∀ i j, i≠ j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→ J→ F, ∀ w : Fin n→ F,det M=0 → det (scaleSeriesRows w M)=0) :
    det (bivariateRows m a b k z r ds cs)=0 := by
  unfold bivariateRows
  apply scale
  apply Classical.byContradiction
  intro hz
  have inj : Function.Injective (fun i : Fin n =>(degAt ds i,degAt cs i)) := by
    intro i j e
    apply Classical.byContradiction
    intro neq
    apply hz
    apply alt _ _ _ neq
    intro t
    have e0 : degAt ds i=degAt ds j := congrArg Prod.fst e
    have e1 : degAt cs i=degAt cs j := congrArg Prod.snd e
    simp only [normalizedBivariateRows,e0,e1]
  exact Nat.not_lt_of_le (pair_degree_sum_590 ds cs hd hc inj) low

theorem finiteBivarCoefficient_zero_590 {n : Nat} (det : (Fin n → J → F) → F)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : J→ F) (D C : Nat)
    (low : 1600*D+880*n*C+800*n< 719*n^2)
    (alt : ∀ M : Fin n→ J→ F, ∀ i j, i≠ j → (∀ t, M i t=M j t) → det M=0)
    (scale : ∀ M : Fin n→ J→ F, ∀ w : Fin n→ F,det M=0 → det (scaleSeriesRows w M)=0) :
    finiteBivarCoefficient det m a b k z r D C=0 := by
  unfold finiteBivarCoefficient
  apply sum_of_zero_terms
  intro ds hd
  apply sum_of_zero_terms
  intro cs hc
  exact bivariate_term_zero_590 det m a b k z r ds cs hd hc low alt scale

end Cubic590WeightedCoefficient
end

/- Source module: Cubic590WeightedMajorant. -/
section
local instance (priority := 2000) cubicBoundOfNat11 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590WeightedMajorant

open Lean.Grind Std CubicDeterminantElimination CubicDeterminantListLaws CubicNumericActualDet
open CubicFactorialCauchy CubicCompositionCauchy CubicActualCauchyCoefficient CubicBivariateTaylor
open CubicCompletePermutations (completePerms)
open CubicDeterminantConstants (fac degreeCompositions degAt taylorRowWeight)
open CubicFiniteMagnitude CubicActualMajorant CubicMagnitudeLimit CubicExponentialCentering
open CubicSyntheticRoots (numericDet)
local instance cubicBoundNatCast84 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast85 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]

theorem actual_bivariate_complete_determinant_zero_590 {n : Nat}
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (D C : Nat)
    (two : (2:F)≠ 0)
    (low : 1600*D+880*n*C+800*n< 719*n^2) :
    CubicBivariateTaylor.finiteBivarCoefficient
      (fun M=>CubicSyntheticRoots.numericDet M (completeChoices F n)) m a b k z r D C=0 := by
  apply Cubic590WeightedCoefficient.finiteBivarCoefficient_zero_590 _ _ _ _ _ _ _ _ _ low
  · intro M i j ne e
    exact complete_numeric_det_equal_rows M i j ne two e
  · intro M v hv
    exact complete_numeric_det_row_scaled_zero v M hv

theorem merged_coefficient_zero_below_gap_590 {n : Nat} (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (D C : Nat) (hnat : Function.Injective fun x : Nat=>(x:F))
    (two : (2:F)≠ 0) (low : 1600*D+880*n*C+800*n< 719*n^2) :
    mergedCoefficient m a b k z r D C=0 := by
  rw [←finite_coeff_eq_merged m a b k z r D C hnat]
  exact actual_bivariate_complete_determinant_zero_590
    m a b k z r D C two low

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

def gapWeight590 (n d c : Nat) : Nat := 1600*d+880*n*c
def gapThreshold590 (n : Nat) : Nat := 719*n^2-800*n

theorem term_weight_exact_590 {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F) (q : E)
    (p : CubicPermutationWindow.SignedPermutation n) (d c : Nat) :
    q^(gapWeight590 n d c)*mag (exposedTerm m a b k z r p d c) =
      (prefNorm mag m k z p*(q^1600)^((List.finRange n).map k).sum*
        shift ((List.finRange n).map k).sum (ecoef (q^1600*argNorm mag a z p)) d)*
      ecoef (q^(880*n)*argNorm mag b r p) c := by
  simp only [gapWeight590,Lean.Grind.Semiring.pow_add,integer_power_mul q 1600 d,
    integer_power_mul q (880*n) c,exposedTerm,hm.multiply,
    magnitude_shift_ecoef mag hm,magnitude_ecoef mag hm]
  let R := q^1600
  let Y := q^(880*n)
  let P := ((List.finRange n).map k).sum
  let A := argNorm mag a z p
  let B := argNorm mag b r p
  change R^d*Y^c*(mag (p.sign:F)*
    (mag (((List.finRange n).map (fun i=>rowPrefactor m (z (p.fn i)) (k i))).prod)*
      shift P (ecoef A) d*ecoef B c))=_
  calc
    _ = (prefNorm mag m k z p*(R^d*shift P (ecoef A) d))*(Y^c*ecoef B c) := by
      unfold prefNorm
      grind only
    _ = _ := by rw [exp_shift_scale,exp_coeff_scale,←Lean.Grind.Semiring.mul_assoc (prefNorm mag m k z p) (R^P)]
def actualPartialBound590 {n : Nat} (mag : F→ E) (m : F) (a b : Fin n→ F) (k : Fin n→ Nat)
    (z r : Fin n→ F) (q : E) (D C : Nat) : E :=
  ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^1600)^((List.finRange n).map k).sum*
    shift ((List.finRange n).map k).sum (partialExp (q^1600*argNorm mag a z p)) D*
    partialExp (q^(880*n)*argNorm mag b r p) C)).sum

theorem actual_weighted_partial_bound_590 {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (D C : Nat)
    (hnat : Function.Injective fun x : Nat=>(x:F)) (two : (2:F)≠ 0) :
    q^(gapThreshold590 n)*mag (rectSum (List.range (D+1)) (List.range (C+1))
          (mergedCoefficient m a b k z r)) ≤
      actualPartialBound590 mag m a b k z r q D C := by
  let ds := List.range (D+1)
  let cs := List.range (C+1)
  let ps := completePerms n
  let f := mergedCoefficient m a b k z r
  have zeroL : ∀ d∈ ds,∀ c∈ cs,gapWeight590 n d c< gapThreshold590 n→ f d c=0 := by
    intro d hd c hc low
    have low' : 1600*d+880*n*c+800*n< 719*n^2 := by
      simp only [gapWeight590,gapThreshold590] at low
      omega
    exact merged_coefficient_zero_below_gap_590 m a b k z r d c hnat two low'
  have h := rect_norm_gap mag hm ds cs f (gapWeight590 n) q hq (gapThreshold590 n) zeroL
  apply IsPreorder.le_trans _ _ _ h
  have h2 : rectSum ds cs (fun d c=>q^(gapWeight590 n d c)*mag (f d c))≤
      rectSum ds cs (fun d c=>(ps.map (fun p=>q^(gapWeight590 n d c)*mag (exposedTerm m a b k z r p d c))).sum) := by
    apply rect_sum_order
    intro d hd c hc
    rw [CubicDeterminantListLaws.sum_map_mul_left]
    apply Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left _ (Preorder.le_of_lt
      (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq) _))
    exact magnitude_sum mag hm ps (fun p=>exposedTerm m a b k z r p d c)
  apply IsPreorder.le_trans _ _ _ h2
  rw [rect_sum_exchange]
  unfold actualPartialBound590
  apply sum_order
  intro p hp
  simp only [term_weight_exact_590 mag hm,rectangular_product,ds,cs,sum_shift_ecoef,partialExp]
  exact IsPreorder.le_refl _

theorem bound_partial_by_majorants_590 {n : Nat} (mag : F→ E) (hm : Magnitude mag)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (D C : Nat)
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→ E)
    (hM1 : ∀ p,0≤ M1 p)
    (h1 : ∀ p t,partialExp (q^1600*argNorm mag a z p) t≤ M1 p)
    (h2 : ∀ p t,partialExp (q^(880*n)*argNorm mag b r p) t≤ M2 p) :
    actualPartialBound590 mag m a b k z r q D C≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^1600)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  unfold actualPartialBound590
  apply sum_order
  intro p hp
  have q0 := Preorder.le_of_lt (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq)
  let v := prefNorm mag m k z p*(q^1600)^((List.finRange n).map k).sum
  have v0 : 0≤ v := Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.mul_nonneg (hm.nonnegative _) (hm.nonnegative _))
    (power_nonnegative _ (power_nonnegative _ q0 _) _)
  refine IsPreorder.le_trans _ (v*M1 p*partialExp (q^(880*n)*argNorm mag b r p) C) _ ?_ ?_
  · exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (shift_partial_bound _ _ _ _ (hM1 p) (h1 p)) v0)
      (partial_exp_nonnegative _ (Lean.Grind.OrderedRing.mul_nonneg (power_nonnegative _ q0 _) (hm.nonnegative _)) _)
  · exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (h2 p C) (Lean.Grind.OrderedRing.mul_nonneg v0 (hM1 p))

open CubicDeterminantLimit (TaylorHypothesis actual_determinant_taylor_limit)
theorem actual_determinant_weighted_majorant_590 {n : Nat}
    (mag : F→ E) (hm : Magnitude mag) (exp : F→ F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp)
    (m : F) (a b : Fin n→ F) (k : Fin n→ Nat) (z r : Fin n→ F)
    (q : E) (hq : 1< q) (two : (2:F)≠ 0) (hnat : Function.Injective fun v : Nat=>(v:F))
    (M1 M2 : CubicPermutationWindow.SignedPermutation n→ E)
    (hM1 : ∀ p,0≤ M1 p)
    (h1 : ∀ p t,partialExp (q^1600*argNorm mag a z p) t≤ M1 p)
    (h2 : ∀ p t,partialExp (q^(880*n)*argNorm mag b r p) t≤ M2 p) :
    q^(gapThreshold590 n)*mag (numericDet (exponentialMatrix exp m a b k z r 1 1) (completeChoices F n))≤
      ((completePerms n).map (fun p=>prefNorm mag m k z p*(q^1600)^((List.finRange n).map k).sum*
        M1 p*M2 p)).sum := by
  have lim := actual_determinant_taylor_limit mag hm exp he hTaylor m a b k z r
  refine norm_upper_of_approaches mag hm _ _ lim _ _
    (CubicOrderedAlgebra.power_positive q (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq) _) ?_
  intro n'
  exact IsPreorder.le_trans _ _ _
    (actual_weighted_partial_bound_590 mag hm m a b k z r q hq n' n' hnat two)
    (bound_partial_by_majorants_590 mag hm m a b k z r q hq n' n' M1 M2 hM1 h1 h2)

end Cubic590WeightedMajorant
end

/- Source module: Cubic590JointArch. -/
section
local instance (priority := 2000) cubicBoundOfNat12 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590JointArch

open Lean.Grind Std CubicCanonicalArchCapacity CubicArchArgumentBridge CubicFiniteMagnitude
  CubicExponentialCentering CubicActualCauchyCoefficient CubicDeterminantLimit
  CubicActualMajorant CubicPermutationMajorant CubicCanonicalArchMajorant
  CubicPermutationWindow Cubic590FivePhase Cubic590NormWindow Cubic590WeightedMajorant Cubic590Weight
open CubicMagnitudeLimit (mag_neg)
open CubicDeterminantConstants (fac)
open CubicCompletePermutations (completePerms)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)

local instance cubicBoundNatCast86 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E]
  [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem quantile_phase_dot_first {K R S : Nat}
    (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*5)→ Fin R×Fin S) (hc : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (p : SignedPermutation (K*5))
    (mag : F→ E) (hm : Magnitude mag) (two : (2:F)≠ 0) :
    mag (phaseDot hL (fun j=>(cols j).1.val) p)< geometricG 407 2500 K 5 R := by
  exact mag_phase_dot_bound mag hm hL _ p two 407 2500 R (by decide)
    (Cubic590Window.actual_first_doubled_budget_590 hK hR hS cols hc shape p)

theorem quantile_error_argument {K R S : Nat}
    (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*5)→ Fin R×Fin S) (hc : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (p : SignedPermutation (K*5)) (lam : F)
    (mag : F→ E) (hm : Magnitude mag) (two : (2:F)≠ 0) :
    argNorm mag (fun i=> -(tau hL i*lam)) (fun j=>((cols j).1.val:F)) p≤
      mag lam*geometricG 407 2500 K 5 R := by
  let r := fun j : Fin (K*5)=>(cols j).1.val
  change mag (argValue (fun i=> -(tau hL i*lam)) (fun j=>(r j:F)) p)≤ _
  rw [error_arg_center hL r lam p,hm.multiply,mag_neg mag hm,Lean.Grind.CommSemiring.mul_comm (mag lam)]
  exact Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
    (Preorder.le_of_lt (quantile_phase_dot_first hK hL hR hS cols hc shape p mag hm two))
    (hm.nonnegative lam)

theorem joint_centered_arch_590 {K R S : Nat}
    (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (cols : Fin (K*5)→ Fin R×Fin S) (hc : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (mag : F→ E) (hm : Magnitude mag) (exp : F→ F) (he : ExpLaws exp)
    (hTaylor : TaylorHypothesis mag exp) (realExp : E→ E) (hr : ScalarMajorant realExp)
    (m : Nat) (ell lam C : F) (two : (2:F)≠ 0)
    (hnat : Function.Injective fun v : Nat=>(v:F))
    (q V : E) (hq : 1< q) (V0 : 0≤ V)
    (joint : ∀ p∈ completePerms (K*5),
      prefNorm mag 1 rowDegree (centerW m C cols) p*
        realExp (q^1600*argNorm mag (fun i=>tau hL i*ell) (centerW m C cols) p)≤ V) :
    q^(gapThreshold590 (K*5))*mag (numericDet (centeredExpArray hL exp ell lam C 1 1 m cols)
        (completeChoices F (K*5))) ≤
      (fac (K*5):E)*(V*(q^1600)^((List.finRange (K*5)).map rowDegree).sum*
        realExp (q^(880*(K*5))*(mag lam*geometricG 407 2500 K 5 R))) := by
  let rho := q^1600
  let y0 := q^(880*(K*5))
  let P := ((List.finRange (K*5)).map (rowDegree (K:=K) (L:=5))).sum
  let A := fun i : Fin (K*5)=>tau hL i*ell
  let B := fun i : Fin (K*5)=> -(tau hL i*lam)
  let r := fun j : Fin (K*5)=>(cols j).1.val
  let zr := centerW m C cols
  let qm := mag lam*geometricG 407 2500 K 5 R
  let M1 := fun p=>realExp (rho*argNorm mag A zr p)
  let M2 := fun p=>realExp (y0*argNorm mag B (fun j=>(r j:F)) p)
  have q0 : 0≤ q := Preorder.le_of_lt (Preorder.lt_trans Lean.Grind.OrderedRing.zero_lt_one hq)
  have rho0 : 0≤ rho := power_nonnegative _ q0 _
  have y00 : 0≤ y0 := power_nonnegative _ q0 _
  have hM1 : ∀ p,0≤ M1 p := fun p=>hr.nonnegative _
  have hM2 : ∀ p,0≤ M2 p := fun p=>hr.nonnegative _
  have h1 (p) (t : Nat) :
      partialExp (rho*argNorm mag A zr p) t≤ M1 p :=
    hr.taylor_upper _ (Lean.Grind.OrderedRing.mul_nonneg rho0 (hm.nonnegative _)) t
  have h2 (p) (t : Nat) :
      partialExp (y0*argNorm mag B (fun j=>(r j:F)) p) t≤ M2 p :=
    hr.taylor_upper _ (Lean.Grind.OrderedRing.mul_nonneg y00 (hm.nonnegative _)) t
  rw [actual_exponential_matrix hL exp]
  have h := actual_determinant_weighted_majorant_590 mag hm exp he hTaylor
    1 A B rowDegree zr (fun j=>(r j:F)) q hq two hnat M1 M2 hM1 h1 h2
  refine IsPreorder.le_trans _ _ _ h ?_
  change ((completePerms (K*5)).map (fun p=>prefNorm mag 1 rowDegree zr p*rho^P*M1 p*M2 p)).sum≤
    (fac (K*5):E)*(V*rho^P*realExp (y0*qm))
  apply perm_sum_uniform
  intro p hp
  have cap := quantile_error_argument hK hL hR hS cols hc shape p lam mag hm two
  have mq : M2 p≤ realExp (y0*qm) :=
    hr.monotone _ _ (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left cap y00)
  have jp : prefNorm mag 1 rowDegree zr p*M1 p≤ V := joint p hp
  have P0 := power_nonnegative rho rho0 P
  calc
    _ = (prefNorm mag 1 rowDegree zr p*M1 p)*rho^P*M2 p := by grind only
    _ ≤ V*rho^P*M2 p := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right jp P0) (hM2 p)
    _ ≤ _ := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left mq (Lean.Grind.OrderedRing.mul_nonneg V0 P0)

end Cubic590JointArch
end

/- Source module: Cubic590QuantileLaurentNorm. -/
section
local instance (priority := 2000) cubicBoundOfNat13 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicCanonicalNorm

open Lean.Grind
local instance cubicBoundIntCast87 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast
variable {F : Type} [Lean.Grind.Field F]

theorem actual_quantile_canonical_minor_norm_590 (q s : Int) (U : CubicOrderCore.C)
    (K R S : Nat) (coef : Fin (K*5)→ Fin (K*5)→ Int)
    (cols : Fin (K*5)→ Fin R×Fin S) (ci : Function.Injective cols)
    (ps : List (CubicPermutationWindow.SignedPermutation (K*5))) (psne : ps≠[])
    (hK : 0< K) (hR : 0< R) (hS : 0< S)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (x y z ax ay az : F) (hci : Function.Injective fun a : Int=>(a:F))
    (hq : q%2=1) (hs : s=1 ∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (h1 : x+y+z=0) (h2 : x*y+x*z+y*z= -1) (h3 : x*y*z= -(q:F))
    (hra : ax*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) x=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) x)
    (hrb : ay*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) y=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) y)
    (hrc : az*CubicOrderCore.evalInt (CubicOrderCore.mul q ⟨0,1,0⟩ ⟨s,1,0⟩) z=
      CubicOrderCore.evalInt (CubicOrderCore.pow q ⟨-s,1,0⟩ 2) z) :
    let e := fun i : Fin (K*5)=>i.val%5
    let r := fun j : Fin (K*5)=>(cols j).1.val
    let w := fun j : Fin (K*5)=>(cols j).2.val
    let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
    let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
    let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
    dx≠ 0 → ∃ D : Nat, ∃ N : Int,
      (500:Int)*(D:Int)< 407*(5*(K:Int)*(S:Int)) ∧
      dy≠ 0 ∧ dz≠ 0 ∧ 1≤ N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F) := by
  let e := fun i : Fin (K*5)=>i.val%5
  let r := fun j : Fin (K*5)=>(cols j).1.val
  let w := fun j : Fin (K*5)=>(cols j).2.val
  let dx := signedArrayValue coef e r w (CubicOrderCore.evalInt U x) ax ps
  let dy := signedArrayValue coef e r w (CubicOrderCore.evalInt U y) ay ps
  let dz := signedArrayValue coef e r w (CubicOrderCore.evalInt U z) az ps
  change dx≠ 0 → ∃ D : Nat, ∃ N : Int,
    (500:Int)*(D:Int)< 407*(5*(K:Int)*(S:Int)) ∧
    dy≠ 0 ∧ dz≠ 0 ∧ 1≤ N.natAbs ∧ ((q^(2*D):Int):F)*(dx*dy*dz)=(N:F)
  intro dxne
  have cap := Cubic590Window.actual_quantile_laurent_window_590 hK hR hS cols ci shape coef ps psne
  obtain ⟨nmin,D,bd,hw⟩ := cap
  let terms := (ps.map (CubicPermutationWindow.permutationTerm coef e r w)).map toNormTerm
  have tr : ∀ t∈ terms,nmin≤ t.aexp ∧ t.aexp≤ nmin+D := by
    intro t mem
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp mem
    exact hw k km
  let A := CubicOrderCore.pow q ⟨-s,1,0⟩ 2
  have sa : -s=1 ∨ -s= -1 := by rcases hs with hh|hh <;> rw [hh] <;> decide
  have na : CubicOrderCore.norm q A=q*q := by
    unfold A
    rw [CubicOrderCore.norm_pow,CubicOrderCore.norm_beta_sign q (-s) sa]
    grind only
  have np := CubicOrderCore.evalInt_norm q A x y z h1 h2 h3
  rw [na] at np
  have qn : q≠ 0 := by omega
  have rab : ((q*q:Int):F)≠ 0 := fun z=>Int.mul_ne_zero qn qn (hci
    (z.trans (Lean.Grind.Ring.intCast_zero).symm))
  have ap : CubicOrderCore.evalInt A x≠ 0 ∧ CubicOrderCore.evalInt A y≠ 0 ∧
      CubicOrderCore.evalInt A z≠ 0 := by
    constructor
    · intro ha
      rw [ha,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul] at np
      exact rab np.symm
    · constructor
      · intro hb
        rw [hb,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul] at np
        exact rab np.symm
      · intro hc
        rw [hc,Lean.Grind.Semiring.mul_zero] at np
        exact rab np.symm
  have bx : ax≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hra
    exact ap.1 hra.symm
  have byy : ay≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hrb
    exact ap.2.1 hrb.symm
  have bz : az≠ 0 := by
    intro hh
    rw [hh,Lean.Grind.Semiring.zero_mul] at hrc
    exact ap.2.2 hrc.symm
  let tx := (ax^nmin)⁻¹*dx
  let ty := (ay^nmin)⁻¹*dy
  let tz := (az^nmin)⁻¹*dz
  have xv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U x) ax ps
  have yv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U y) ay ps
  have zv := value_is_converted_monomial_sum coef e r w (CubicOrderCore.evalInt U z) az ps
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U x) ax terms=dx at xv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U y) ay terms=dy at yv
  change CubicOrderCore.termValueList (CubicOrderCore.evalInt U z) az terms=dz at zv
  have cx : ax^nmin*tx=dx := by
    unfold tx
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero ax bx _),Lean.Grind.Semiring.one_mul]
  have cy : ay^nmin*ty=dy := by
    unfold ty
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero ay byy _),Lean.Grind.Semiring.one_mul]
  have cz : az^nmin*tz=dz := by
    unfold tz
    rw [←Lean.Grind.Semiring.mul_assoc,Lean.Grind.Field.mul_inv_cancel (pow_nonzero_of_nonzero az bz _),Lean.Grind.Semiring.one_mul]
  have nz : tx≠ 0 := by
    intro t0
    rw [t0,Lean.Grind.Semiring.mul_zero] at cx
    exact dxne cx.symm
  obtain ⟨nz2,nz3,nn,ne⟩ := CubicOrderCore.determinant_monomial_norm q s U nmin D terms
    x y z ax ay az tx ty tz hci hq hs hx hy hz h1 h2 h3 tr hra hrb hrc
    (xv.trans cx.symm) (yv.trans cy.symm) (zv.trans cz.symm) nz
  refine ⟨D,_,bd,?_,?_,nn,?_⟩
  · intro zero
    change dy=0 at zero
    rw [zero] at cy
    exact nz2 ((Lean.Grind.Field.of_mul_eq_zero cy).resolve_left (pow_nonzero_of_nonzero ay byy _))
  · intro zero
    change dz=0 at zero
    rw [zero] at cz
    exact nz3 ((Lean.Grind.Field.of_mul_eq_zero cz).resolve_left (pow_nonzero_of_nonzero az bz _))
  · rw [xv,yv,zv] at ne
    exact ne

end CubicCanonicalNorm
end

/- Source module: Cubic590CenteredNorm. -/
section
local instance (priority := 2000) cubicBoundOfNat14 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace CubicSameActualMinor

open Lean.Grind Std CubicOrderCore CubicActualRootValues CubicCanonicalArchCapacity
  CubicCanonicalNorm CubicExponentialCentering CubicActualSelectedMinor CubicFiniteMagnitude
open CubicSyntheticRoots (numericDet pascalChoose)
open CubicCompletePermutations (completePerms complete_perms_nonempty)
open CubicNumericActualDet (completeChoices)
open CubicPermutationMajorant (magnitude_int_cast)
open CubicArchArgumentBridge (cast_nat_strict)

local instance cubicBoundNatCast88 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast89 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F : Type} [Lean.Grind.Field F]
theorem exact_same_minor_norm_590 {K R S : Nat} (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (q s : Int) (U : C) (m : Nat) (cols : Fin (K*5)→ Fin R×Fin S) (ci : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : q%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠ 0) :
    ∃ D : Nat, ∃ N : Int, (500:Int)*(D:Int)< 407*(5*(K:Int)*(S:Int)) ∧
      minorAt hL q s U m cols y≠ 0 ∧ minorAt hL q s U m cols z≠ 0 ∧ 1≤ N.natAbs ∧
      ((q^(2*D):Int):F)*(minorAt hL q s U m cols x*minorAt hL q s U m cols y*
        minorAt hL q s U m cols z)=(N:F) := by
  simp only [equivalent_signed_minor_at hL q s U m cols] at nz ⊢
  have h := actual_quantile_canonical_minor_norm_590 q s (pow q U 3) K R S (canonicalCoef m cols)
    cols ci (completePerms (K*5)) (complete_perms_nonempty (K*5)) hK hR hS shape
    x y z (alphaTwo q s x) (alphaTwo q s y) (alphaTwo q s z) hci hq hs hx hy hz hs1 hs2 hs3
    (alpha_two_cross q s x hs hx hq0) (alpha_two_cross q s y hs hy hq0)
    (alpha_two_cross q s z hs hz hq0)
  exact h nz

variable {E : Type} [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem same_minor_magnitude_lower_590 {K R S : Nat} (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*5)→ Fin R×Fin S) (ci : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : (q:Int)%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (nz : minorAt hL q s U m cols x≠ 0) (mag : F→ E) (hm : Magnitude mag) :
    ∃ D : Nat, 500*D< 407*(5*K*S) ∧
      minorAt hL q s U m cols y≠ 0 ∧ minorAt hL q s U m cols z≠ 0 ∧
      1≤ (q:E)^(2*D)*(mag (minorAt hL q s U m cols x)*mag (minorAt hL q s U m cols y)*
        mag (minorAt hL q s U m cols z)) := by
  have hqI : ((q:Int):F)≠ 0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hq0
  have hxI : x*x*x-x+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hx
  have hyI : y*y*y-y+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hy
  have hzI : z*z*z-z+((q:Int):F)=0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hz
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Lean.Grind.Ring.intCast_natCast] using hs3
  obtain ⟨D,N,cap,yne,zne,nabs,e⟩ := exact_same_minor_norm_590 hK hL hR hS q s U m cols ci shape x y z hci hqI hq hs hxI hyI hzI hs1 hs2 hs3I nz
  refine ⟨D,?_,yne,zne,?_⟩
  · apply Int.ofNat_lt.mp
    simp only [Int.natCast_mul]
    change (500:Int)*(D:Int)< 407*(5*(K:Int)*(S:Int))
    exact cap
  · have v := congrArg mag e
    simp only [hm.multiply,Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_natCast,magnitude_pow mag hm,hm.naturals,
      magnitude_int_cast mag hm] at v
    rw [v,←Lean.Grind.Semiring.natCast_one]
    rcases Nat.lt_or_eq_of_le nabs with h|h
    · exact Preorder.le_of_lt (cast_nat_strict h)
    · rw [h]
      exact IsPreorder.le_refl _

end CubicSameActualMinor

namespace CubicClosedNormLink

open Lean.Grind Std CubicSameActualMinor CubicCenterNormCancellation CubicActualRootValues
  CubicExponentialCentering CubicFiniteMagnitude CubicCanonicalArchCapacity
open CubicOrderCore (C norm)
open CubicNumericActualDet (completeChoices)
open CubicSyntheticRoots (numericDet)
local instance cubicBoundNatCast90 {A : Type _} [h : Lean.Grind.Semiring A] : NatCast A := h.natCast
local instance cubicBoundIntCast91 {A : Type _} [h : Lean.Grind.Ring A] : IntCast A := h.intCast

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E] [LE E] [LT E] [Std.LawfulOrderLT E] [Std.IsLinearOrder E] [Lean.Grind.OrderedRing E]

theorem same_centered_minor_norm_lower_590 {K R S : Nat}
    (hK : 0< K) (hL : 0< (5:Nat)) (hR : 0< R) (hS : 0< S)
    (q : Nat) (s : Int) (U : C) (m : Nat) (cols : Fin (K*5)→ Fin R×Fin S) (ci : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (x y z : F) (hci : Function.Injective fun v : Int=>(v:F))
    (hq0 : (q:F)≠ 0) (hq : (q:Int)%2=1) (hs : s=1∨ s= -1)
    (hx : x*x*x-x+(q:F)=0) (hy : y*y*y-y+(q:F)=0) (hz : z*z*z-z+(q:F)=0)
    (hs1 : x+y+z=0) (hs2 : x*y+x*z+y*z= -1) (hs3 : x*y*z= -(q:F))
    (hU : norm q U=1) (nz : minorAt hL q s U m cols x≠ 0)
    (ell1 ell2 ell3 lam1 lam2 lam3 C : F)
    (exp : F→ F) (he : ExpLaws exp) (mag : F→ E) (hm : Magnitude mag)
    (two : (2:F)≠ 0) (hnat : Function.Injective fun t : Nat=>(t:F))
    (l1 : exp ((m:F)*ell1-lam1)=alphaOne q U x)
    (l2 : exp ((m:F)*ell2-lam2)=alphaOne q U y)
    (l3 : exp ((m:F)*ell3-lam3)=alphaOne q U z)
    (t1 : exp ell1=alphaTwo q s x)
    (t2 : exp ell2=alphaTwo q s y)
    (t3 : exp ell3=alphaTwo q s z) :
    ∃ D : Nat,500*D< 407*(5*K*S) ∧
      1≤ (q:E)^(2*D)*(mag (centeredAt hL exp ell1 lam1 C m cols)*
        mag (centeredAt hL exp ell2 lam2 C m cols)*
        mag (centeredAt hL exp ell3 lam3 C m cols)) := by
  obtain ⟨D,cap,yne,zne,lower⟩ := same_minor_magnitude_lower_590 hK hL hR hS q s U m cols ci shape x y z hci hq0 hq hs hx hy hz hs1 hs2 hs3 nz mag hm
  have hs3I : x*y*z= -((q:Int):F) := by simpa only [Lean.Grind.Ring.intCast_natCast] using hs3
  have v1 := norm_alpha_one_values q U x y z hU hs1 hs2 hs3I
  have hqI : ((q:Int):F)≠ 0 := by simpa only [Lean.Grind.Ring.intCast_natCast] using hq0
  have v2 := norm_alpha_two_values q s x y z hs hs1 hs2 hs3I hqI
  have mul1 : exp ((m:F)*ell1-lam1)*exp ((m:F)*ell2-lam2)*exp ((m:F)*ell3-lam3)=1 := by
    rwa [l1,l2,l3]
  have mul2 : exp ell1*exp ell2*exp ell3=1 := by rwa [t1,t2,t3]
  have m1 := same_minor_exact_center_prefactor hL q s U m cols x ell1 lam1 C exp he two hnat l1 t1
  have m2 := same_minor_exact_center_prefactor hL q s U m cols y ell2 lam2 C exp he two hnat l2 t2
  have m3 := same_minor_exact_center_prefactor hL q s U m cols z ell3 lam3 C exp he two hnat l3 t3
  have unit := triple_center_factors_mag_one 5 m (rTotal cols) (wTotal cols) hL two
    ell1 ell2 ell3 lam1 lam2 lam3 exp he mul1 mul2 mag hm
  have result := centered_norm_product _ _ _ _ _ _ _ _ _ mag hm m1 m2 m3 unit
  rw [result] at lower
  exact ⟨D,cap,lower⟩

end CubicClosedNormLink
end

/- Source module: Cubic590Radius. -/
section

noncomputable section
namespace Cubic590Radius

def smallRadius : ℝ := Real.exp (Real.log (279/20:ℝ)/1600)

theorem smallRadius_greater_one : 1< smallRadius := by
  unfold smallRadius
  apply Real.one_lt_exp_iff.mpr
  apply div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem log_smallRadius : Real.log smallRadius=Real.log (279/20:ℝ)/1600 :=
  Real.log_exp _

theorem smallRadius_first : smallRadius^1600=(279/20:ℝ) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  have h : (1600:ℝ)*(Real.log (279/20:ℝ)/1600)=Real.log (279/20:ℝ) := by ring
  push_cast
  rw [h,Real.exp_log (by norm_num)]

theorem smallRadius_second (N : Nat) :
    smallRadius^(880*N)=Real.exp ((11/20:ℝ)*(N:ℝ)*Real.log (279/20:ℝ)) := by
  unfold smallRadius
  rw [←Real.exp_nat_mul]
  push_cast
  congr 1
  ring

end Cubic590Radius
end
end

/- Source module: Cubic590WeightedUpper. -/
section

noncomputable section
namespace Cubic590WeightedUpper

open Cubic590NormalizedBudget Cubic590RealJoint
open CubicClosedNormLink (centeredAt same_centered_minor_norm_lower_590)
open Cubic590Radius (smallRadius smallRadius_greater_one smallRadius_first)
open CubicDeterminantConstants (fac)
open Cubic590WeightedMajorant (gapThreshold590)
open CubicCanonicalArchCapacity (rowDegree)
open CubicArchArgumentBridge (geometricG)
open CubicConcreteMinorSandwich
open CubicSameActualMinor (minorAt)
open CubicOrderCore (C)

def P (K : Nat) : Nat := ((List.finRange (K*5)).map (rowDegree (K:=K) (L:=5))).sum

def secondG (K R : Nat) : ℝ := geometricG 407 2500 K 5 R

def commonCap (K : Nat) (h : ℝ) : ℝ :=
  (fac (K*5):ℝ)*baseWeight K h*(279/20:ℝ)^(P K)*Real.exp (jointMass K*J+1)

theorem secondG_formula (K R : Nat) :
    secondG K R=(407/1000:ℝ)*((K*5:Nat):ℝ)*(R:ℝ) := by
  unfold secondG geometricG
  norm_num [div_eq_mul_inv] <;> ring

theorem commonCap_nonnegative (K : Nat) (h : ℝ) (hh : 0< h) :
    0≤ commonCap K h := by
  have bp := baseWeight_pos K h hh
  unfold commonCap
  positivity

theorem concrete_weighted_upper {K R S : Nat}
    (hK : 9546< K) (hL : 0< (5:Nat)) (hR : 35≤ R) (hS : 1≤ S)
    (m : Nat) (hSm : S≤ m)
    (cols : Fin (K*5)→Fin R×Fin S) (inj : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (sGate : (S:ℝ)≤ (Cubic590Numeric.sPlus:ℝ)*(m:ℝ))
    (density : (R:ℝ)*(S:ℝ)≤ ((K*5:Nat):ℝ)*(Cubic590Numeric.Q0:ℝ))
    (ell lam : ℂ)
    (scale : (279/20:ℝ)*‖ell‖*halfWidth R S m≤ ((K:ℝ)/2)*(Cubic590Numeric.A:ℝ))
    (smallErr : smallRadius^(880*(K*5))*(‖lam‖*secondG K R)≤ 1) :
    smallRadius^(gapThreshold590 (K*5))*‖centeredAt hL Complex.exp ell lam (ctr R S m) m cols‖≤
      commonCap K (halfWidth R S m) := by
  let h := halfWidth R S m
  have h0 : 0< h := halfWidth_positive R S m hR hS (by omega)
  have B0 : 0≤ budget K h := mul_nonneg (baseWeight_pos K h h0).le (Real.exp_pos _).le
  have U := Cubic590JointArch.joint_centered_arch_590
    (by omega : 0< K) hL (by omega : 0< R) (by omega : 0< S) cols inj shape
    (fun z : ℂ=>‖z‖) CubicConcreteRoots.complexMagnitude Complex.exp complexExpLaws
    actualTaylor Real.exp actualRealMajorant m ell lam (ctr R S m)
    (by norm_num) (fun i j e=>Nat.cast_injective (show (i:ℂ)=(j:ℂ) from e))
    smallRadius (budget K h) smallRadius_greater_one B0 (by
      intro p hp
      rw [smallRadius_first]
      exact actual_joint_product hK hL hR hS m hSm cols inj sGate density ell
        (279/20:ℝ) (by norm_num) scale p hp)
  rw [smallRadius_first] at U
  change smallRadius^(gapThreshold590 (K*5))*‖centeredAt hL Complex.exp ell lam (ctr R S m) m cols‖≤
    (fac (K*5):ℝ)*(budget K h*(279/20:ℝ)^(P K)*
      Real.exp (smallRadius^(880*(K*5))*(‖lam‖*secondG K R))) at U
  have es := Real.exp_le_exp.mpr smallErr
  have mh : 0≤ (fac (K*5):ℝ)*budget K h*(279/20:ℝ)^(P K) := by positivity
  refine U.trans ?_
  calc
    _ = ((fac (K*5):ℝ)*budget K h*(279/20:ℝ)^(P K))*
      Real.exp (smallRadius^(880*(K*5))*(‖lam‖*secondG K R)) := by ring
    _ ≤ ((fac (K*5):ℝ)*budget K h*(279/20:ℝ)^(P K))*Real.exp 1 :=
      mul_le_mul_of_nonneg_left es mh
    _ = _ := by unfold commonCap budget; rw [Real.exp_add]; ring

theorem concrete_joint_sandwich {K R S : Nat}
    (hK : 9546< K) (hL : 0< (5:Nat)) (hR : 35≤ R) (hS : 1≤ S)
    (m : Nat) (hSm : S≤ m)
    (cols : Fin (K*5)→Fin R×Fin S) (inj : Function.Injective cols)
    (shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int))
    (sGate : (S:ℝ)≤ (Cubic590Numeric.sPlus:ℝ)*(m:ℝ))
    (density : (R:ℝ)*(S:ℝ)≤ ((K*5:Nat):ℝ)*(Cubic590Numeric.Q0:ℝ))
    (q : Nat) (s : Int) (U : C) (q0 : 0< q) (qodd : (q:Int)%2=1)
    (sign : s=1∨s= -1) (x y z : ℂ)
    (rx : x*x*x-x+(q:ℂ)=0) (ry : y*y*y-y+(q:ℂ)=0) (rz : z*z*z-z+(q:ℂ)=0)
    (v1 : x+y+z=0) (v2 : x*y+x*z+y*z= -1) (v3 : x*y*z= -(q:ℂ))
    (normU : CubicOrderCore.norm q U=1) (nz : minorAt hL q s U m cols x≠ 0)
    (ell lam : ℂ→ℂ)
    (L1 : ∀ w, w=x∨w=y∨w=z→
        Complex.exp ((m:ℂ)*ell w-lam w)=CubicActualRootValues.alphaOne q U w)
    (L2 : ∀ w, w=x∨w=y∨w=z → Complex.exp (ell w)=CubicActualRootValues.alphaTwo q s w)
    (scale : ∀ w, w=x∨w=y∨w=z→
      (279/20:ℝ)*‖ell w‖*halfWidth R S m≤ ((K:ℝ)/2)*(Cubic590Numeric.A:ℝ))
    (smallErr : ∀ w, w=x∨w=y∨w=z→smallRadius^(880*(K*5))*(‖lam w‖*secondG K R)≤ 1) :
    ∃ D : Nat, 500*D< 407*(5*K*S) ∧
      (smallRadius^(gapThreshold590 (K*5)))^3≤ (q:ℝ)^(2*D)*commonCap K (halfWidth R S m)^3 := by
  have xp : x=x∨x=y∨x=z := Or.inl rfl
  have yp : y=x∨y=y∨y=z := Or.inr (Or.inl rfl)
  have zp : z=x∨z=y∨z=z := Or.inr (Or.inr rfl)
  obtain ⟨D,Dcap,normL⟩ := same_centered_minor_norm_lower_590
    (by omega : 0< K) hL (by omega : 0< R) (by omega : 0< S) q s U m cols inj shape
    x y z (fun i j e=>Int.cast_injective (show (i:ℂ)=(j:ℂ) from e)) (by exact_mod_cast q0.ne')
    qodd sign rx ry rz v1 v2 v3 normU nz (ell x) (ell y) (ell z) (lam x) (lam y) (lam z)
    (ctr R S m) Complex.exp complexExpLaws (fun w : ℂ=>‖w‖) CubicConcreteRoots.complexMagnitude
    (by norm_num) (fun i j e=>Nat.cast_injective (show (i:ℂ)=(j:ℂ) from e))
    (L1 x xp) (L1 y yp) (L1 z zp) (L2 x xp) (L2 y yp) (L2 z zp)
  have up (w : ℂ) (hw : w=x∨w=y∨w=z) :=
    concrete_weighted_upper hK hL hR hS m hSm cols inj shape sGate density (ell w) (lam w)
      (scale w hw) (smallErr w hw)
  have r0 : 0≤ smallRadius^(gapThreshold590 (K*5)) :=
    pow_nonneg (zero_le_one.trans smallRadius_greater_one.le) _
  have qR : (0:ℝ)≤ (q:ℝ) := Nat.cast_nonneg _
  have hC := commonCap_nonnegative K (halfWidth R S m) (halfWidth_positive R S m hR hS (by omega))
  exact ⟨D,Dcap,Cubic645GeometryAlgebra.triple_norm_sandwich (F:=ℝ) _ _ _ _ _ _ r0 (pow_nonneg qR _) hC
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) normL (up x xp) (up y yp) (up z zp)⟩

end Cubic590WeightedUpper
end
end

/- Source module: Cubic590GeometryBudget. -/
section

noncomputable section
namespace Cubic590GeometryBudget

open Cubic590Geometry Cubic590NormalizedBudget Cubic590RealJoint Cubic590WeightedUpper

def widthCap : ℝ := (c0/2)*(r0+sp/x0)

theorem width_div_K (m : Nat) (x : ℝ) (hm : 10856< m) (hx : x0< x) (G : Packet m x) :
    halfWidth (R x) (S m) m/(K m x:ℝ)≤ widthCap := by
  have x0p : 0< x0 := by norm_num [x0]
  have mp : (0:ℝ)< (m:ℝ) := by exact_mod_cast (by omega : 0< m)
  have kp : (0:ℝ)< (K m x:ℝ) := by exact_mod_cast (by have e:=G.largeK; omega : 0< K m x)
  have c0p : 0< c0 := by norm_num [c0]
  have mr : (m:ℝ)*x≤ c0*(K m x:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ c0p).mp G.lowerK
  have sp0 : 0≤ sp := by norm_num [sp,s0]
  have r00 : 0≤ r0 := by norm_num [r0]
  have rs : ((R x:ℝ)-1)*(m:ℝ)≤ r0*((m:ℝ)*x) := by
    calc
      _ ≤ (r0*x)*(m:ℝ) := mul_le_mul_of_nonneg_right G.predR.le mp.le
      _ = _ := by ring
  have ss : (S m:ℝ)-1≤ (sp/x0)*((m:ℝ)*x) := by
    have d : (1:ℝ)≤ x/x0 := (le_div_iff₀ x0p).mpr (by simpa using hx.le)
    calc
      _ ≤ (S m:ℝ) := sub_le_self _ (by norm_num)
      _ ≤ sp*(m:ℝ) := G.upperS.le
      _ ≤ (sp*(m:ℝ))*(x/x0) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left d (mul_nonneg sp0 mp.le)
      _ = _ := by ring
  have eW : ((Cubic590ActualMoments.width (R x) (S m) m:Int):ℝ)=
      ((R x:ℝ)-1)*(m:ℝ)+((S m:ℝ)-1) := by
    unfold Cubic590ActualMoments.width
    push_cast
    ring
  have wa : ((Cubic590ActualMoments.width (R x) (S m) m:Int):ℝ)≤
      (r0+sp/x0)*(c0*(K m x:ℝ)) := by
    rw [eW]
    calc
      _ ≤ r0*((m:ℝ)*x)+(sp/x0)*((m:ℝ)*x) := add_le_add rs ss
      _ = (r0+sp/x0)*((m:ℝ)*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mr (add_nonneg r00 (div_nonneg sp0 x0p.le))
  apply (div_le_iff₀ kp).mpr
  unfold halfWidth widthCap
  calc
    _ ≤ ((r0+sp/x0)*(c0*(K m x:ℝ)))/2 := div_le_div_of_nonneg_right wa (by norm_num)
    _ = _ := by ring

private theorem encoded_widthCap : widthCap=(Cubic590Numeric.wHalf:ℝ) := by
  simp only [widthCap,Cubic590Numeric.wHalf,sp,Cubic590Numeric.sPlus,c0,Cubic590Numeric.c0,
    r0,Cubic590Numeric.r0,s0,Cubic590Numeric.s0,x0,Cubic590Numeric.x0,Cubic590Numeric.m0,
    Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem width_over_K_exp (m : Nat) (x : ℝ) (hm : 10856< m) (hx : x0< x) (G : Packet m x) :
    halfWidth (R x) (S m) m/(K m x:ℝ)< Real.exp (14829/5000) := by
  have raw := width_div_K m x hm hx G
  have wc := congrArg (fun r : Rat=>(r:ℝ)) Cubic590Numeric.exact_log_w_upper_cert.1
  have eq : widthCap=(Cubic590Numeric.wNum:ℝ)/(Cubic590Numeric.wDen:ℝ) := by
    rw [encoded_widthCap]
    simpa only [Rat.cast_div,Rat.cast_natCast] using wc
  have wp : 0< Cubic590Numeric.wNum := by decide +kernel
  have dp : 0< Cubic590Numeric.wDen := by decide +kernel
  have ps : (0:ℝ)< widthCap := by rw [eq]; exact div_pos (by exact_mod_cast wp) (by exact_mod_cast dp)
  apply raw.trans_lt
  apply (Real.log_lt_iff_lt_exp ps).mp
  rw [eq]
  exact Cubic590RealScalars.real_log_w_half_upper

theorem first_radius_scale (m : Nat) (x t : ℝ) (hm : 10856< m) (hx : x0< x)
    (G : Packet m x) (ht : 590≤ t) (ell : ℂ) (hl : ‖ell‖≤ (1503/500:ℝ)/t) :
    (279/20:ℝ)*‖ell‖*halfWidth (R x) (S m) m≤ ((K m x:ℝ)/2)*(Cubic590Numeric.A:ℝ) := by
  let h := halfWidth (R x) (S m) m
  have kp : (0:ℝ)< (K m x:ℝ) := by exact_mod_cast (by have e:=G.largeK; omega : 0< K m x)
  have hp : 0< h := halfWidth_positive (R x) (S m) m
    (by have hr := G.largeR; omega) (by unfold S; omega) (by omega)
  have mx : h/(K m x:ℝ)≤ widthCap := width_div_K m x hm hx G
  have ell1 : ‖ell‖≤ (1503/500:ℝ)/590 :=
    hl.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
  have E : (279/20:ℝ)*((1503/500:ℝ)/590)*widthCap< (Cubic590Numeric.A:ℝ)/2 := by
    norm_num [widthCap,c0,r0,sp,s0,x0,Cubic590Numeric.A,Rat.cast_div]
  have c : ((279/20:ℝ)*‖ell‖*h)/(K m x:ℝ)≤ (Cubic590Numeric.A:ℝ)/2 := by
    calc
      _ = (279/20:ℝ)*‖ell‖*(h/(K m x:ℝ)) := by ring
      _ ≤ (279/20:ℝ)*(((1503/500:ℝ)/590)*widthCap) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul ell1 mx (div_nonneg hp.le kp.le) (by norm_num)) (by norm_num)
      _ ≤ _ := by simpa only [mul_assoc] using E.le
  have cc := (div_le_iff₀ kp).mp c
  calc
    _ ≤ ((Cubic590Numeric.A:ℝ)/2)*(K m x:ℝ) := cc
    _ = _ := by ring

theorem density_and_column_shape (m : Nat) (x : ℝ) (G : Packet m x) :
    (R x:ℝ)*(S m:ℝ)≤ ((K m x*5:Nat):ℝ)*(Cubic590Numeric.Q0:ℝ) ∧
    (S m:ℝ)≤ (Cubic590Numeric.sPlus:ℝ)*(m:ℝ) := by
  have sp_eq : (Cubic590Numeric.sPlus:ℝ)=sp := by
    simp only [Cubic590Numeric.sPlus,Cubic590Numeric.s0,Cubic590Numeric.m0,sp,s0,
      Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  have rp_eq : (Cubic590Numeric.rPlus:ℝ)=rp := by
    simp only [Cubic590Numeric.rPlus,Cubic590Numeric.r0,Cubic590Numeric.x0,rp,r0,x0,
      Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  have c_eq : (Cubic590Numeric.c0:ℝ)=c0 := by
    simp only [Cubic590Numeric.c0,c0,Rat.cast_div,Rat.cast_ofNat]
  refine ⟨?_,by rw [sp_eq]; exact G.upperS.le⟩
  calc
    _ ≤ (rp*sp*c0)*(K m x:ℝ) := G.density.le
    _ = _ := by
      simp only [Cubic590Numeric.Q0,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,sp_eq,rp_eq,c_eq,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem error_secondG (m : Nat) (x : ℝ) (hx : x0< x) (G : Packet m x) :
    5*secondG (K m x) (R x)< 13*(m:ℝ)*x^2 := by
  have xp : 0< x := (by norm_num [x0] : 0< x0).trans hx
  have mp : (0:ℝ)< (m:ℝ) := by
    exact pos_of_mul_pos_left ((by positivity : (0:ℝ)≤ (K m x:ℝ)*5).trans_lt G.upperN) xp.le
  have NN : ((K m x*5:Nat):ℝ)< (m:ℝ)*x := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using G.upperN
  have rg : (0:ℝ)< (R x:ℝ) := by exact_mod_cast (by have e:=G.largeR; omega : 0< R x)
  have H : ((K m x*5:Nat):ℝ)*(R x:ℝ)< ((m:ℝ)*x)*(6*x) :=
    (mul_lt_mul_of_pos_right NN rg).trans_le
      (mul_le_mul_of_nonneg_left G.upperR6.le (mul_nonneg mp.le xp.le))
  have C := mul_lt_mul_of_pos_left H (by norm_num : (0:ℝ)< 5*(407/1000:ℝ))
  have M := mul_pos mp (sq_pos_of_pos xp)
  rw [secondG_formula]
  nlinarith only [C,M]

theorem denominator_debt (m : Nat) (x : ℝ) (hx : x0< x) (G : Packet m x) (D : Nat)
    (b : 500*D< 407*(5*(K m x)*(S m))) :
    2*(D:ℝ)*x< jointMass (K m x)*(8*(Cubic590Numeric.gp:ℝ)*c0*sp) := by
  let K := K m x
  let N : ℝ := ((K*5:Nat):ℝ)
  let B : ℝ := (S m:ℝ)
  have xp : 0< x := (by norm_num [x0] : 0< x0).trans hx
  have kp : (0:ℝ)< (K:ℝ) := by exact_mod_cast (by have e:=G.largeK; omega : 0< K)
  have np : 0< N := by
    simpa only [N,Nat.cast_mul,Nat.cast_ofNat] using mul_pos kp (by norm_num : (0:ℝ)< 5)
  have sp0 : 0≤ sp := by norm_num [sp,s0]
  have upperD : (500:ℝ)*(D:ℝ)< 407*N*B := by
    have a : (500:ℝ)*(D:ℝ)< 407*(5*(K:ℝ)*(S m:ℝ)) := by exact_mod_cast b
    calc
      _ < 407*(5*(K:ℝ)*(S m:ℝ)) := a
      _ = _ := by dsimp only [N,B]; push_cast <;> ring
  have dB : (D:ℝ)< (407/500:ℝ)*N*B := by
    calc
      (D:ℝ) < (407*N*B)/500 := (lt_div_iff₀ (by norm_num : (0:ℝ)< 500)).mpr
        (by simpa only [mul_comm (D:ℝ) (500:ℝ)] using upperD)
      _ = (407/500:ℝ)*N*B := by ring
  have mr : (m:ℝ)*x≤ c0*(K:ℝ) := by
    have c0p : 0< c0 := by norm_num [c0]
    simpa only [mul_comm] using (div_le_iff₀ c0p).mp G.lowerK
  have xs : B*x≤ sp*(c0*(K:ℝ)) := calc
    _ ≤ (sp*(m:ℝ))*x := mul_le_mul_of_nonneg_right G.upperS.le xp.le
    _ = sp*((m:ℝ)*x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mr sp0
  have gp_eq : (Cubic590Numeric.gp:ℝ)=407/1000 := by
    simp only [Cubic590Numeric.gp,Rat.cast_div,Rat.cast_ofNat]
  calc
    _ < 2*((407/500:ℝ)*N*B)*x := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left dB (by norm_num)) xp
    _ = (2*(407/500:ℝ)*N)*(B*x) := by ring
    _ ≤ (2*(407/500:ℝ)*N)*(sp*(c0*(K:ℝ))) :=
      mul_le_mul_of_nonneg_left xs (by positivity)
    _ = _ := by rw [gp_eq]; unfold jointMass; change _=(K:ℝ)*N/2*(8*(407/1000:ℝ)*c0*sp); ring

end Cubic590GeometryBudget
end
end

/- Source module: Cubic645TailScalingAlgebra. -/
section
local instance (priority := 2000) cubicBoundOfNat15 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic645TailScalingAlgebra
open Lean.Grind Std
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem anchor_linear (u A B t : F) (A1 : 1≤ A) (AB : A≤ B) (t1 : 1≤ t)
    (lu : u< A+t-1) : u< B*t := by
  have st : 0≤ t-1 := by grind only
  have sA : 0≤ A-1 := by grind only
  have a0 := Lean.Grind.OrderedRing.mul_nonneg sA st
  have id : A*t-(A+t-1)=(A-1)*(t-1) := by grind only
  have h : A+t-1≤ A*t := by grind only
  have ht : 0≤ t := by grind only
  exact Preorder.lt_of_lt_of_le lu
    (IsPreorder.le_trans _ _ _ h (Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right AB ht))

theorem two_from_anchor (u B t x : F) (B4 : 4≤ B) (t1 : 1≤ t)
    (eq : x=B*t) (lu : u< t+1) : 2*u< x := by
  have t0 : 0≤ t := by grind only
  have q := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right B4 t0
  rw [←eq] at q
  grind only

theorem scaled_log_sum_negative (x t a b c : F)
    (xp : 0≤ x) (xt : 6469≤ 1000*x) (t1 : 1≤ t)
    (aB : 50*a< 77*x*t) (bB : b< x) (cB : c< 3) :
    500*(a+b+c)+(3951+(500-3350*t)*x)< 0 := by
  have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right t1 xp
  rw [Lean.Grind.Semiring.one_mul] at h
  have ee : x*t=t*x := Lean.Grind.CommSemiring.mul_comm _ _
  rw [←ee] at h
  have e : 500*(a+b+c)+(3951+(500-3350*t)*x)=
      10*(50*a)+(500*b)+(500*c)+3951+500*x-3350*(x*t) := by grind only
  rw [e]
  grind only

theorem tail_exp_cap (exp ln : F→ F)
    (exp0 : exp 0=1) (exp_add : ∀ a b, exp (a+b)=exp a*exp b)
    (exp_pos : ∀ a,0< exp a)
    (exp_lt : ∀ {a b},a< b→ exp a< exp b)
    (exp_ln : ∀ t,0< t→ exp (ln t)=t)
    (a b g c s : F) (hp : 0< c)
    (hsize : s*g< c) (hlog : a+b+ln c< 0) :
    exp a*(s*exp b)*g< 1 := by
  calc
    _ = exp (a+b)*(s*g) := by rw [exp_add]; grind only
    _ < exp (a+b)*c := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hsize (exp_pos _)
    _ = exp (a+b+ln c) := by rw [exp_add (a+b) (ln c),exp_ln c hp]
    _ < exp 0 := exp_lt hlog
    _ = 1 := exp0

end Cubic645TailScalingAlgebra
end

/- Source module: Cubic590TailArithmetic. -/
section
local instance (priority := 2000) cubicBoundOfNat16 {A : Type _} [Lean.Grind.Field A] (k : Nat) [k.AtLeastTwo] : OfNat A k := Lean.Grind.Semiring.ofNat k

namespace Cubic590TailArithmetic
open Lean.Grind Std
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem scaled_log_sum_negative (x t a b c : F)
    (x4 : 4≤ x) (t1 : 1≤ t)
    (aB : 2*a< 3*x*t) (bB : b< x) (cB : c< 3) :
    500*(a+b+c)+(3624+(500-3350*t)*x)< 0 := by
  have xp : 0≤ x := by grind only
  have h := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right t1 xp
  rw [Lean.Grind.Semiring.one_mul] at h
  have ee : x*t=t*x := Lean.Grind.CommSemiring.mul_comm _ _
  rw [←ee] at h
  have hq := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left x4 (by grind only : (0:F)≤ 1600)
  have eeq : (1600:F)*4=6400 := by grind only
  rw [eeq] at hq
  have e : 500*(a+b+c)+(3624+(500-3350*t)*x)=
      250*(2*a)+(500*b)+(500*c)+3624+500*x-3350*(x*t) := by grind only
  rw [e]
  grind only

end Cubic590TailArithmetic
end

/- Source module: Cubic590ErrorScale. -/
section

noncomputable section
namespace Cubic590ErrorScale
open Cubic590RealScalars

theorem log_rescale (u y : ℝ) (u0 : 0< u) (y0 : 0< y) :
    Real.log y≤ Real.log u+y/u-1 := by
  have z := Real.log_le_sub_one_of_pos (div_pos y0 u0)
  rw [Real.log_div y0.ne' u0.ne'] at z
  linarith only [z]

theorem log_m_majorized (m x : ℝ) (hm : (10856:ℝ)≤ m) (hx : (159503/25000:ℝ)≤ x) :
    Real.log m< (3/2:ℝ)*x*(m/10856) := by
  have m0 : 0< m := by linarith only [hm]
  have e := log_rescale 10856 m (by norm_num) m0
  have a : (1:ℝ)≤ m/10856 := (le_div_iff₀ (by norm_num : (0:ℝ)< 10856)).mpr (by simpa using hm)
  have b : Real.log m< (4647/500:ℝ)+(m/10856)-1 := by
    linarith only [e,real_log_m0_upper]
  exact Cubic645TailScalingAlgebra.anchor_linear (F:=ℝ) (Real.log m) (4647/500)
    ((3/2:ℝ)*x) (m/10856) (by norm_num) (by linarith only [hx]) a b

theorem two_log_lt (x : ℝ) (hx : (159503/25000:ℝ)≤ x) : 2*Real.log x< x := by
  have xp : 0< x := by linarith only [hx]
  have r := log_rescale 4 x (by norm_num) xp
  linarith only [hx,r,real_log_four_upper]

theorem scaled_log_error_negative (m x : ℝ) (hm : 10856≤ m) (hx : 159503/25000≤ x) :
    (906/125:ℝ)+(1-(67/10:ℝ)*(m/10856))*x+Real.log (13*m*x^2)< 0 := by
  have m0 : 0< m := by linarith only [hm]
  have x0 : 0< x := by linarith only [hx]
  have e : Real.log (13*m*x^2)=Real.log 13+Real.log m+2*Real.log x := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) m0.ne',Real.log_pow]
    norm_num
  rw [e]
  have a := log_m_majorized m x hm hx
  have b := two_log_lt x hx
  have t : (1:ℝ)≤ m/10856 := by linarith only [hm]
  have x4 : 4≤ x := by linarith only [hx]
  have a2 : 2*Real.log m< 3*x*(m/10856) := by nlinarith only [a]
  have E := Cubic590TailArithmetic.scaled_log_sum_negative (F:=ℝ)
    x (m/10856) (Real.log m) (2*Real.log x) (Real.log 13) x4 t a2 b real_log_thirteen_upper
  apply (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (by norm_num : (0:ℝ)< 500)).mp
  rw [zero_mul]
  convert E using 1 <;> ring

theorem uniform_error_term
    (m x N G1 : ℝ)
    (hm : 10856≤ m) (hx : 159503/25000≤ x)
    (N0 : 0≤ N) (hN : N< 5*(m*x/(1451/200:ℝ)+1))
    (G0 : 0≤ G1) (hG : 5*G1< 13*m*x^2) :
    Real.exp ((11/20:ℝ)*N*Real.log (279/20:ℝ))*
      (5*Real.exp (x-m*x))*G1< 1 := by
  let A : ℝ := (11/20:ℝ)*5*Real.log (279/20:ℝ)
  let C : ℝ := 1451/200
  have C0 : 0< C := by norm_num [C]
  have m0 : 0< m := by linarith only [hm]
  have x0 : 0< x := by linarith only [hx]
  have mx0 : 0≤ m*x := mul_nonneg m0.le x0.le
  have hApos : 0< A := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hAmax : A< (906/125:ℝ) := by
    dsimp only [A]
    linarith only [real_log_rho_upper]
  have hNfirst : N/5< m*x/C+1 := by
    change N< 5*(m*x/C+1) at hN
    linarith only [hN]
  have E : (11/20:ℝ)*N*Real.log (279/20:ℝ) < (906/125:ℝ)*(m*x/C+1) := calc
    _ = A*(N/5) := by dsimp only [A]; ring
    _ < A*(m*x/C+1) := mul_lt_mul_of_pos_left hNfirst hApos
    _ ≤ _ := mul_le_mul_of_nonneg_right hAmax.le (by positivity)
  have Slack : (67/10:ℝ)/10856< 1-(906/125:ℝ)/C := by norm_num [C]
  have hsl := mul_lt_mul_of_pos_right Slack (mul_pos m0 x0)
  have ex : (11/20:ℝ)*N*Real.log (279/20:ℝ)+(x-m*x) <
      (906/125:ℝ)+(1-(67/10:ℝ)*(m/10856))*x := by
    calc
      _ < (906/125:ℝ)*(m*x/C+1)+(x-m*x) := by linarith only [E]
      _ = (906/125:ℝ)+x-(1-(906/125:ℝ)/C)*(m*x) := by ring
      _ < (906/125:ℝ)+x-((67/10:ℝ)/10856)*(m*x) := by linarith only [hsl]
      _ = _ := by ring
  have hneg := scaled_log_error_negative m x hm hx
  have zw : 0< 13*m*x^2 := by positivity
  exact Cubic645TailScalingAlgebra.tail_exp_cap (F:=ℝ) Real.exp Real.log
    Real.exp_zero Real.exp_add Real.exp_pos (fun H => Real.exp_lt_exp.mpr H)
    (fun _ H => Real.exp_log H) ((11/20:ℝ)*N*Real.log (279/20:ℝ))
    (x-m*x) G1 (13*m*x^2) 5 zw hG (by linarith only [ex,hneg])

end Cubic590ErrorScale
end
end

/- Source module: Cubic590Growth. -/
section

noncomputable section
namespace Cubic590Growth
open CubicDeterminantConstants (fac)
open CubicCanonicalArchCapacity (rowDegree canonical_rows canonical_total_degree)
open Cubic590RealJoint

private theorem fac_eq_factorial (n : Nat) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fac,Nat.factorial_succ,ih,Nat.mul_comm]

theorem degree_pushforward {K L : ℕ} (hL : 0< L) (f : Nat→ℝ) :
    ((List.finRange (K*L)).map (fun i=>f (rowDegree i))).sum=
      (L:ℝ)*(CubicLogFactorial.nsum f K) := by
  have h := ((canonical_rows (K:=K) hL).map (fun p : Nat×Nat=>f p.1)).sum_eq
  change ((List.finRange (K*L)).map (fun i=>f (rowDegree i))).sum=
      (L:ℝ)*(CubicLogFactorial.nsum f K)
  have step (ks : List Nat) :
      ((ks.flatMap (fun k=>(List.range L).map (fun j=>(k,j)))).map
        (fun p : Nat×Nat=>f p.1)).sum=(L:ℝ)*(ks.map f).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
      simp only [List.map_map,Function.comp_def,List.map_const',List.length_range,List.sum_replicate,
        nsmul_eq_mul,List.map_cons,List.sum_cons]
      ring
  have q := h.trans (step (List.range K))
  simpa only [CubicLaurentWindow.rowPairs,List.map_map,Function.comp_def,CubicLogFactorial.nsum] using q

private def weight (x : ℝ) (j : ℕ) : ℝ := x^j*(fac j:ℝ)⁻¹

private theorem weight_pos (x : ℝ) (xp : 0< x) (j : Nat) : 0< weight x j := by
  unfold weight
  rw [fac_eq_factorial]
  exact mul_pos (pow_pos xp _) (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos j))

private theorem weight_prod_pos (x : ℝ) (xp : 0< x) (js : List Nat) :
    0< (js.map (weight x)).prod := by
  induction js with
  | nil => simp
  | cons j js ih => simpa only [List.map_cons,List.prod_cons] using mul_pos (weight_pos x xp j) ih

private theorem log_weight (x : ℝ) (xp : 0< x) (j : Nat) :
    Real.log (weight x j)=(j:ℝ)*Real.log x-Real.log (j.factorial:ℝ) := by
  have f : (0:ℝ)< (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  unfold weight
  rw [fac_eq_factorial,Real.log_mul (pow_pos xp _).ne' (inv_pos.mpr f).ne',
    Real.log_pow,Real.log_inv]
  ring

private theorem log_weight_prod (x : ℝ) (xp : 0< x) (js : List Nat) :
    Real.log ((js.map (weight x)).prod)=
      (js.sum:ℝ)*Real.log x-(js.map (fun j=>Real.log (j.factorial:ℝ))).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.prod_cons,
      Real.log_mul (weight_pos x xp j).ne' (weight_prod_pos x xp js).ne',log_weight x xp j,ih]
    simp only [List.sum_cons,Nat.cast_add,List.map_cons]
    ring

def correctionBudget : ℝ := 3/2+(1833/200+1/2)/9546
def polyBudget : ℝ := 14829/5000+correctionBudget
def factorialBudget : ℝ := 2*(431/40)/9546+2/(5*9546^2)

private theorem actual_factorial_correction (K : Nat) (hK : 9546≤ K) :
    Real.log (K:ℝ)-correctionBudget <
      (2*CubicLogFactorial.nsum (fun j=>Real.log (j.factorial:ℝ)) K)*
        (((K:ℝ)*((K-1:Nat):ℝ))⁻¹) := by
  have hn : K-1+1=K := by omega
  have b := CubicLogFactorial.factorial_prefix_normalized Real.log Real.exp
    CubicPlain840RealLog.realLogLaws CubicPlain840RealLog.realExpTermLaw (K-1) (by omega)
  rw [hn] at b
  have kR : (9546:ℝ)≤ (K:ℝ) := by exact_mod_cast hK
  have log0 : (1:ℝ)≤ Real.log (9546:ℝ) :=
    CubicLogFactorial.log_ge_one_of_four Real.log CubicPlain840RealLog.realLogLaws 9546 (by norm_num)
  have z := CubicLogFactorial.log_plus_inv_tail Real.log CubicPlain840RealLog.realLogLaws
    (K:ℝ) 9546 (2:ℝ)⁻¹ (by norm_num) kR log0 (by norm_num)
  have p := Cubic590RealScalars.real_log_k0_upper
  have e : (Real.log (K:ℝ)+(2:ℝ)⁻¹)*(K:ℝ)⁻¹< correctionBudget-3/2 := by
    refine z.trans_lt ?_
    unfold correctionBudget
    norm_num at p ⊢
    linarith only [p]
  have E : Real.log (K:ℝ)-correctionBudget <
      Real.log (K:ℝ)-3*(2:ℝ)⁻¹-(Real.log (K:ℝ)+(2:ℝ)⁻¹)*(K:ℝ)⁻¹ := by
    norm_num at e ⊢
    linarith only [e]
  simpa only [show ∀ j, CubicLogFactorial.fac j=j.factorial from by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [CubicLogFactorial.fac,Nat.factorial_succ,ih,Nat.mul_comm]]
    using E.trans_le b

theorem polynomial_normalized_bound (K : ℕ) (h : ℝ) (Kmin : 9546≤ K)
    (width_pos : 0< h)
    (width_exp : h/(K:ℝ)< Real.exp (14829/5000)) :
    Real.log (baseWeight K h)< jointMass K*polyBudget := by
  let x := h
  let js := (List.finRange (K*5)).map (rowDegree (K:=K) (L:=5))
  let F := CubicLogFactorial.nsum (fun j=>Real.log (j.factorial:ℝ)) K
  have Kp : (0:ℝ)< (K:ℝ) := by exact_mod_cast (by omega : 0< K)
  have Kone : 1≤ K := by omega
  have Km1 : (0:ℝ)< ((K-1:Nat):ℝ) := by exact_mod_cast (by omega : 0< K-1)
  have hlog : Real.log (x/(K:ℝ))< 14829/5000 :=
    (Real.log_lt_iff_lt_exp (div_pos width_pos Kp)).mpr width_exp
  rw [Real.log_div width_pos.ne' Kp.ne'] at hlog
  have d : (((K-1):Nat):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub Kone]; norm_num
  have denom : (0:ℝ)< (K:ℝ)*((K-1:Nat):ℝ) := mul_pos Kp Km1
  have factor := actual_factorial_correction K Kmin
  have factor' : (Real.log (K:ℝ)-(correctionBudget:ℝ))*((K:ℝ)*((K-1:Nat):ℝ))< 2*F := by
    apply (lt_div_iff₀ denom).mp
    simpa only [F,div_eq_mul_inv] using factor
  have hg := congrArg (fun n : Nat=>(n:ℝ)) (canonical_total_degree (K:=K) (L:=5) (by omega) (by decide))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hg
  change (2:ℝ)*(js.sum:ℝ)=((K-1:Nat):ℝ)*((K:ℝ)*5) at hg
  have he : (js.sum:ℝ)=(5/2:ℝ)*((K:ℝ)*((K-1:Nat):ℝ)) := by nlinarith only [hg]
  have pfac : (js.sum:ℝ)*(Real.log (K:ℝ)-correctionBudget)< (5:ℝ)*F := calc
    _ = (5/2:ℝ)*((Real.log (K:ℝ)-correctionBudget)*((K:ℝ)*((K-1:Nat):ℝ))) := by rw [he]; ring
    _ < (5/2:ℝ)*(2*F) := mul_lt_mul_of_pos_left factor' (by norm_num)
    _ = _ := by ring
  have wpos : 0< (js.sum:ℝ) := by rw [he]; positivity
  have wmax : (js.sum:ℝ)≤ (K:ℝ)*((5*K:Nat):ℝ)/2 := by
    rw [he,d]
    push_cast
    nlinarith only [Kp]
  have wpoly : Real.log (baseWeight K h)=
    (js.sum:ℝ)*Real.log x-(5:ℝ)*F := by
    have e : baseWeight K h=(js.map (weight x)).prod := by
      simp only [baseWeight,scalarWeight,x,js,weight,List.map_map,Function.comp_def]
    rw [e,log_weight_prod x width_pos]
    have le := degree_pushforward (K:=K) (L:=5) (by decide) (fun j=>Real.log (j.factorial:ℝ))
    simpa only [js,F,List.map_map,Function.comp_def,Nat.cast_ofNat] using
      congrArg (fun y : ℝ=>(js.sum:ℝ)*Real.log x-y) le
  rw [wpoly]
  have wMax : (js.sum:ℝ)≤ jointMass K := by
    unfold jointMass
    simpa only [Nat.mul_comm] using wmax
  calc
    _ < (js.sum:ℝ)*(Real.log x-(Real.log (K:ℝ)-correctionBudget)) := by
      nlinarith only [pfac]
    _ = (js.sum:ℝ)*(Real.log x-Real.log (K:ℝ)+correctionBudget) := by ring
    _ < (js.sum:ℝ)*polyBudget := by
      apply mul_lt_mul_of_pos_left _ wpos
      unfold polyBudget
      linarith only [hlog]
    _ ≤ jointMass K*polyBudget := mul_le_mul_of_nonneg_right wMax
      (by norm_num [polyBudget,correctionBudget])

private theorem factorial_pos (j : Nat) : 0< fac j := by
  induction j with
  | zero => decide
  | succ j ih => exact Nat.mul_pos (by omega) ih

private theorem factorial_le_bound (N j : Nat) (h : j≤ N) : fac j≤ N^j := by
  induction j with
  | zero => simp [fac]
  | succ j ih =>
    rw [fac,Nat.pow_succ']
    exact Nat.mul_le_mul h (ih (by omega))

theorem log_factorial_small (K : Nat) (hK : 9546≤ K) :
    Real.log (fac (K*5):ℝ)+1< jointMass K*factorialBudget := by
  have K0 : (9546:ℝ)≤ (K:ℝ) := by exact_mod_cast hK
  have Kp : (0:ℝ)< (K:ℝ) := by linarith only [K0]
  let N : ℝ := 5*(K:ℝ)
  have Npos : 0< N := mul_pos (by norm_num) Kp
  have F0 : (0:ℝ)< (fac (K*5):ℝ) := by exact_mod_cast factorial_pos (K*5)
  have fb : (fac (K*5):ℝ)≤ ((K*5:Nat):ℝ)^(K*5) := by
    exact_mod_cast factorial_le_bound (K*5) (K*5) le_rfl
  have lf := Real.log_le_log F0 fb
  rw [Real.log_pow] at lf
  have lf' : Real.log (fac (K*5):ℝ)≤ N*Real.log N := by
    simpa only [N,Nat.cast_mul,Nat.cast_ofNat,mul_comm (K:ℝ) 5] using lf
  have nLog : Real.log N< (431/40:ℝ)*(K:ℝ)/9546 := by
    have t := Real.log_le_sub_one_of_pos (div_pos Npos (by norm_num : (0:ℝ)< 47730))
    rw [Real.log_div Npos.ne' (by norm_num : (47730:ℝ)≠ 0)] at t
    have rho : (1:ℝ)≤ (K:ℝ)/9546 := (le_div_iff₀ (by norm_num : (0:ℝ)< 9546)).mpr
      (by simpa only [one_mul] using K0)
    dsimp only [N] at t
    linarith only [t,rho,Cubic590RealScalars.real_log_rows_upper]
  have Z : jointMass K=(K:ℝ)*N/2 := by
    unfold jointMass N
    push_cast
    ring
  have square : (9546:ℝ)^2≤ (K:ℝ)^2 := by
    simpa only [pow_two] using mul_le_mul K0 K0 (by norm_num : (0:ℝ)≤ 9546) Kp.le
  have debt : (1:ℝ)≤ jointMass K*(2/(5*9546^2):ℝ) := by
    rw [Z]; dsimp only [N]; nlinarith only [square]
  calc
    _ ≤ N*Real.log N+1 := add_le_add lf' (le_refl (1:ℝ))
    _ < N*((431/40:ℝ)*(K:ℝ)/9546)+1 := by
      have hp := mul_lt_mul_of_pos_left nLog Npos
      linarith only [hp]
    _ = jointMass K*(2*(431/40)/9546)+1 := by rw [Z]; ring
    _ ≤ jointMass K*(2*(431/40)/9546)+jointMass K*(2/(5*9546^2):ℝ) := add_le_add (le_refl _) debt
    _ = _ := by unfold factorialBudget; ring

end Cubic590Growth
end
end

/- Source module: Cubic590Terminal. -/
section

noncomputable section
namespace Cubic590Terminal

open Cubic590Numeric Cubic590Growth Cubic590WeightedUpper Cubic590RealJoint
open Cubic590Radius (smallRadius smallRadius_greater_one log_smallRadius)
open CubicDeterminantConstants (fac)
open Cubic590WeightedMajorant (gapThreshold590)
open CubicCanonicalArchCapacity (canonical_total_degree)

def cap (f V : ℝ) (P : Nat) (A : ℝ) : ℝ :=
  f*V*(279/20:ℝ)^P*Real.exp (A+1)

theorem take_logs_uniform_triple {r q f V A : ℝ} {G D P : Nat}
    (r0 : 0< r) (q0 : 0< q) (fp : 0< f) (Vp : 0< V)
    (h : (r^G)^3≤ q^(2*D)*(cap f V P A)^3) :
    (G:ℝ)*Real.log r≤
      ((2*(D:ℝ))/3)*Real.log q+Real.log f+Real.log V+
       (P:ℝ)*Real.log (279/20:ℝ)+A+1 := by
  have rr : 0< r^G := pow_pos r0 _
  have qp : 0< q^(2*D) := pow_pos q0 _
  have c : 0< cap f V P A := by unfold cap; positivity
  have e := Real.log_le_log (pow_pos rr 3) h
  have hc : Real.log (cap f V P A)=
      Real.log f+Real.log V+(P:ℝ)*Real.log (279/20:ℝ)+(A+1) := by
    unfold cap
    simp (disch := positivity) only [Real.log_mul,Real.log_exp,Real.log_pow]
  rw [Real.log_mul qp.ne' (pow_pos c 3).ne',Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow,hc] at e
  push_cast at e
  nlinarith only [e]

def denBudget : ℝ := 8*(gp:ℝ)*(c0:ℝ)*(sPlus:ℝ)

private theorem rhs_components :
    (budgetRhs:ℝ)=factorialBudget+polyBudget+J+denBudget := by
  simp only [budgetRhs,factorialBudget,polyBudget,correctionBudget,J,denBudget,K0,
    Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
  ring

theorem terminal_contradiction (K D q : Nat) (h x : ℝ)
    (Kp : 0< K) (qp : 0< q) (hp : 0< h)
    (qlog : Real.log (q:ℝ)=3*x)
    (factorialB : Real.log (fac (K*5):ℝ)+1< jointMass K*factorialBudget)
    (polyB : Real.log (baseWeight K h)< jointMass K*polyBudget)
    (denB : 2*(D:ℝ)*x< jointMass K*denBudget)
    (H : (smallRadius^(gapThreshold590 (K*5)))^3≤ (q:ℝ)^(2*D)*commonCap K h^3) :
    False := by
  let G := gapThreshold590 (K*5)
  let Z := jointMass K
  have hz : 0< Z := by
    unfold Z jointMass
    have HK : (0:ℝ)< (K:ℝ) := by exact_mod_cast Kp
    have hn : (0:ℝ)< ((K*5:Nat):ℝ) := by exact_mod_cast (by omega : 0< K*5)
    positivity
  have qR : (0:ℝ)< (q:ℝ) := by exact_mod_cast qp
  have fp : (0:ℝ)< (fac (K*5):ℝ) := by
    have F (k : Nat) : 0< fac k := by
      induction k with
      | zero => decide
      | succ k ih => exact Nat.mul_pos (by omega) ih
    exact_mod_cast F (K*5)
  have v0 := baseWeight_pos K h hp
  have H' : (smallRadius^G)^3≤ (q:ℝ)^(2*D)*
      (cap (fac (K*5):ℝ) (baseWeight K h) (P K) (Z*J))^3 := H
  have lg := take_logs_uniform_triple
    (lt_trans zero_lt_one smallRadius_greater_one) qR fp v0 H'
  rw [log_smallRadius,qlog] at lg
  have spent : 2*P K=(K-1)*(5*K) := by
    rw [Nat.mul_comm 5 K]
    exact canonical_total_degree Kp (by decide)
  have gap : G=1600*(P K)+2795*(5*K)*K := by
    unfold G
    rw [Nat.mul_comm K 5]
    exact (Cubic590Weight.exact_gap_after_prefactor K (P K) Kp spent).symm
  have Gcast := congrArg (fun k : Nat=>(k:ℝ)) gap
  have ge : (G:ℝ)=1600*(P K:ℝ)+5590*Z := by
    rw [Gcast]
    unfold Z jointMass
    push_cast
    ring
  have absLog : Z*((559/160:ℝ)*Real.log (279/20:ℝ))≤
      Real.log (fac (K*5):ℝ)+1+Real.log (baseWeight K h)+2*(D:ℝ)*x+Z*J := by
    calc
      _ = (G:ℝ)*(Real.log (279/20:ℝ)/1600)-(P K:ℝ)*Real.log (279/20:ℝ) := by
        rw [ge]; ring
      _ ≤ _ := by nlinarith only [lg]
  have rhs : Real.log (fac (K*5):ℝ)+1+Real.log (baseWeight K h)+2*(D:ℝ)*x+Z*J
       < Z*(budgetRhs:ℝ) := calc
    _ < Z*factorialBudget+Z*polyBudget+Z*denBudget+Z*J := by
      linarith only [factorialB,polyB,denB]
    _ = _ := by rw [rhs_components]; ring
  have gapCert : (budgetRhs:ℝ)< (budgetLhs:ℝ) :=
    Rat.cast_lt.mpr (exact_terminal_budget.1.trans (exact_terminal_budget.2.1.trans exact_terminal_budget.2.2))
  have lower : (budgetLhs:ℝ)< (559/160:ℝ)*Real.log (279/20:ℝ) := by
    have eq : (budgetLhs:ℝ)=(559/160:ℝ)*(263547/100000:ℝ) := by
      norm_num [budgetLhs,sigma,Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
    rw [eq]
    exact mul_lt_mul_of_pos_left Cubic590RealScalars.real_log_rho_lower (by norm_num)
  exact (not_lt_of_ge absLog) ((rhs.trans (mul_lt_mul_of_pos_left gapCert hz)).trans
    (mul_lt_mul_of_pos_left lower hz))

end Cubic590Terminal
end
end

/- Source module: Cubic590FullAnalytic. -/
section

noncomputable section
namespace Cubic590FullAnalytic

open Cubic590Geometry Cubic590GeometryBudget Cubic590RootScales Cubic590WeightedUpper
open Cubic590NormalizedBudget Cubic590RealJoint
open CubicConcreteMinorSandwich
open CubicDeterminantConstants (fac)
open Cubic590Radius (smallRadius smallRadius_second)
open CubicActualRootValues (alphaOne alphaTwo)
open CubicSameActualMinor (minorAt)
open CubicOrderCore (C evalInt)
open Cubic590WeightedMajorant (gapThreshold590)

private theorem sign_lift (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (qp : q< p) (hm : 14≤ m) (eqn : p^3=q^m+(p-q)) :
    ∃ s J : Int, (s=1∨s= -1) ∧ ((p:Int)-s=(q:Int)*J) := by
  have e : p^3-p=q^m-q := by omega
  have dq : q∣p^3-p := by
    rw [e]
    exact Nat.dvd_sub (dvd_pow_self _ (by omega : m≠ 0)) (Nat.dvd_refl _)
  have eq' : p^3-p=p*(p^2-1) := by
    rw [Nat.mul_sub,Nat.mul_one]
    congr 1
    ring
  rw [eq'] at dq
  have hpq : ¬ q∣p := by
    intro d
    have w := (Nat.dvd_prime hp).mp d
    have q2 := hq.two_le
    omega
  have d2 := (hq.dvd_mul.mp dq).resolve_left hpq
  have fact : (p-1)*(p+1)=p^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_two]
    omega
  rw [←fact] at d2
  rcases hq.dvd_mul.mp d2 with ⟨J,hJ⟩|⟨J,hJ⟩
  · refine ⟨1,J,Or.inl rfl,?_⟩
    have pp : 1≤ p := by have := hp.two_le; omega
    have h := congrArg (fun v:Nat=>(v:Int)) hJ
    simpa only [Int.natCast_sub pp,Int.natCast_one,Int.natCast_mul] using h
  · refine ⟨-1,J,Or.inr rfl,?_⟩
    have h := congrArg (fun v:Nat=>(v:Int)) hJ
    simpa only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,sub_neg_eq_add] using h

private theorem choose_minor {K R S2 : Nat} (hL : 0< (5:Nat))
    (q : Nat) (p s : Int) (m : Nat) (roots : Roots q)
    (qN : 0< q) (sign : s=1∨s= -1)
    (U : C) (unitEq : CubicOrderCore.mul (q:Int) ⟨p,-1,0⟩ U=
      CubicOrderCore.pow (q:Int) ⟨-s,1,0⟩ m)
    (hms : S2≤ m) (hcard : (K-1)*5< R*S2) :
    ∃ cols : Fin (K*5)→Fin R×Fin (S2+5-1), Function.Injective cols∧
      minorAt hL q s U m cols roots.x≠ 0 := by
  have qNZ : ((q:Int):ℝ)≠ 0 := by exact_mod_cast qN.ne'
  have rroot : (-roots.u)*(-roots.u)*(-roots.u)-(-roots.u)+((q:Int):ℝ)=0 := by
    push_cast <;> nlinarith only [roots.uCubic]
  have u1 : 1< roots.u := by linarith only [roots.tmin,roots.tl]
  have sr : (s:ℝ)=1∨(s:ℝ)= -1 := by
    rcases sign with hs|hs
    · left; exact_mod_cast hs
    · right; exact_mod_cast hs
  have two : (2:ℝ)≠ 0 := by norm_num
  have natInj : Function.Injective (fun n : Nat => (n:ℝ)) := by
    intro i j h
    exact Nat.cast_injective (show (i:ℝ)=(j:ℝ) from h)
  have er := CubicActualRootValues.unit_at_root (q:Int) p s m U (-roots.u) rroot unitEq
  have U0 : evalInt U (-roots.u)≠ 0 := by
    intro z
    rw [z,mul_zero] at er
    exact pow_ne_zero m (CubicConcreteLogAlgebra.root_shifts_nonzero
      (q:Int) s (-roots.u) qNZ sign rroot).2.1 er.symm
  have A0 : alphaOne (q:Int) U (-roots.u)≠ 0 := by
    unfold alphaOne
    rw [CubicOrderCore.evalInt_pow _ _ _ rroot]
    exact pow_ne_zero 3 U0
  have rat := CubicActualRootValues.real_alpha_ratio_cross (q:Int) s roots.u rroot sign qNZ
  obtain ⟨cols,inj,nonzeroReal⟩ := CubicActualRankAndCoefficients.actual_laurent_minor_complete hL
    (alphaOne (q:Int) U (-roots.u)) (alphaTwo (q:Int) s (-roots.u))
    roots.u (s:ℝ) m R S2 two natInj A0 u1 sr rat hms hcard
  have nonzero : minorAt hL q s U m cols roots.x≠ 0 := by
    intro z
    have em := real_minor_map hL (q:Int) s U m cols (-roots.u)
    rw [←roots.anchored,z] at em
    exact nonzeroReal (Complex.ofReal_injective (em.trans Complex.ofReal_zero.symm))
  exact ⟨cols,inj,nonzero⟩

theorem q_upper_even_590 (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q< p)
    (hm : 14≤ m) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    q< 205379000 := by
  by_contra! large
  have q590 : (590:ℝ)^3≤ (q:ℝ) := by norm_num; exact_mod_cast large
  have qI : (0:Int)< (q:Int) := by exact_mod_cast hq.pos
  have pI : (0:Int)< (p:Int) := by exact_mod_cast hp.pos
  have qpI : (q:Int)< (p:Int) := by exact_mod_cast qp
  have eqN : p^3+q=q^m+p := by omega
  have eqI := congrArg (fun v : Nat => (v:Int)) eqN
  push_cast at eqI
  have eqC : (p:Int)*(p:Int)*(p:Int)-(p:Int)+(q:Int)=(q:Int)^m := by
    calc
      _ = (p:Int)^3+(q:Int)-(p:Int) := by ring
      _ = _ := by omega
  obtain ⟨s,H,hs,hH⟩ := sign_lift p q m hp hq qp hm eqn
  obtain ⟨roots⟩ := actual_roots_590 q q590
  have mlarge := Cubic590Gamma.actual_m_threshold roots p s H m qpI hs hm even hH eqC
  obtain ⟨U,_,unitEq,_,normU,_,_⟩ := CubicOrderCore.integral_unit_packet
    p (q:Int) s H m qI.ne' eqC hs hH even
  let x : ℝ := Real.log (q:ℝ)/3
  have par := actual_root_parameter roots
  have hx : x0< x := par.1
  have xt : x=Real.log roots.t := by dsimp only [x]; rw [par.2]; ring
  have tp : 0< roots.t := by linarith only [roots.tmin]
  let K := Cubic590Geometry.K m x
  let R := Cubic590Geometry.R x
  let S2 := Cubic590Geometry.S2 m
  let S := S2+5-1
  have Sgeo : S=Cubic590Geometry.S m := by dsimp only [S,S2,Cubic590Geometry.S]; omega
  let G := exact_parameter_geometry m x mlarge hx
  have Klarge : 9546< K := G.largeK
  have K0 : 0< K := by omega
  have Rlarge : 35≤ R := by have e:=G.largeR; change 34< R at e; omega
  have S2pos : 0< S2 := G.posS2
  have S1 : 1≤ S := by unfold S; omega
  have totalS : S< m := by simpa only [Sgeo] using G.smallS
  have Sle : S2≤ m := by unfold S at totalS; omega
  have shape : (193:Int)*(R:Int)*(S:Int)< 1000*(K:Int) := by
    simpa only [Sgeo] using G.exactShape
  obtain ⟨density_G,sGate_G⟩ := density_and_column_shape m x G
  have density : (R:ℝ)*(S:ℝ)≤ ((K*5:Nat):ℝ)*(Cubic590Numeric.Q0:ℝ) := by
    simpa only [Sgeo] using density_G
  have sGate : (S:ℝ)≤ (Cubic590Numeric.sPlus:ℝ)*(m:ℝ) := by
    simpa only [Sgeo] using sGate_G
  let hL : 0< (5:Nat) := by decide
  obtain ⟨cols,inj,nz⟩ := choose_minor hL q p s m roots hq.pos hs U unitEq Sle G.enoughRank
  have qodd : (q:Int)%2=1 := by obtain ⟨d,u⟩ := oq; omega
  have values (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
      Complex.exp (ellAt s w)=alphaTwo q s w ∧
      Complex.exp ((m:ℂ)*ellAt s w-lambdaAt p (q:Int) m w)=alphaOne q U w := by
    have eqw : w*w*w-w+(q:ℂ)=0 := by
      rcases hw with e|e|e
      · rw [e]; exact roots.rx
      · rw [e]; exact roots.ry
      · rw [e]; exact roots.rz
    have ew : w*w*w-w+((q:Int):ℂ)=0 := by simpa only [Int.cast_natCast] using eqw
    have z := embedding_value_at_the_same_unit p (q:Int) s m U w pI qI hs eqC even ew unitEq
    exact ⟨z.1,z.2.2⟩
  have Nupper : ((K*5:Nat):ℝ)< 5*((m:ℝ)*x/(1451/200:ℝ)+1) := by
    push_cast
    have e := G.ceilingK
    change (K:ℝ)< (m:ℝ)*x/(1451/200:ℝ)+1 at e
    linarith only [e]
  have N0 : (0:ℝ)≤ ((K*5:Nat):ℝ) := Nat.cast_nonneg _
  have G0 : 0≤ secondG K R := by rw [secondG_formula]; positivity
  have Herror := Cubic590ErrorScale.uniform_error_term (m:ℝ) x ((K*5:Nat):ℝ) (secondG K R)
    (by exact_mod_cast mlarge.le) hx.le N0 Nupper G0 (error_secondG m x hx G)
  have rootScale : 5*roots.t/roots.t^m=5*Real.exp (x-(m:ℝ)*x) := by
    rw [xt,Real.exp_sub,Real.exp_nat_mul,Real.exp_log tp]
    ring
  have mainScale (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
      (279/20:ℝ)*‖ellAt s w‖*halfWidth R S m≤ ((K:ℝ)/2)*(Cubic590Numeric.A:ℝ) := by
    have bounds := exact_root_upper_logs roots p s m qpI hs hm eqC w hw
    simpa only [Sgeo] using first_radius_scale m x roots.t mlarge hx G roots.tmin (ellAt s w) bounds.1.le
  have errorScale (w : ℂ) (hw : w=roots.x∨w=roots.y∨w=roots.z) :
      smallRadius^(880*(K*5))*(‖lambdaAt p (q:Int) m w‖*secondG K R)≤ 1 := by
    have bounds := exact_root_upper_logs roots p s m qpI hs hm eqC w hw
    have b : ‖lambdaAt p (q:Int) m w‖≤ 5*Real.exp (x-(m:ℝ)*x) := by
      rw [←rootScale]; exact bounds.2.1.le
    have v := mul_le_mul_of_nonneg_right b G0
    rw [smallRadius_second]
    exact (mul_le_mul_of_nonneg_left v (Real.exp_pos _).le).trans
      (by simpa only [mul_assoc] using Herror.le)
  obtain ⟨D,Dcap,compare⟩ := concrete_joint_sandwich Klarge hL Rlarge S1 m totalS.le cols inj
    shape sGate density q s U hq.pos qodd hs roots.x roots.y roots.z roots.rx roots.ry roots.rz
    roots.v1 roots.v2 roots.v3 normU nz (ellAt s) (lambdaAt p (q:Int) m)
    (fun w hw=>(values w hw).2) (fun w hw=>(values w hw).1) mainScale errorScale
  have h0 : 0< halfWidth R S m := halfWidth_positive R S m Rlarge S1 (by omega)
  have width : halfWidth R S m/(K:ℝ)< Real.exp (14829/5000) := by
    simpa only [Sgeo] using width_over_K_exp m x mlarge hx G
  have poly := Cubic590Growth.polynomial_normalized_bound K (halfWidth R S m) (by omega) h0 width
  have factB := Cubic590Growth.log_factorial_small K (by omega)
  have Dnew : 500*D< 407*(5*K*(Cubic590Geometry.S m)) := by simpa only [Sgeo] using Dcap
  have debt := denominator_debt m x hx G D Dnew
  have qlog : Real.log (q:ℝ)=3*x := by dsimp only [x]; ring
  have debt' : 2*(D:ℝ)*x< jointMass K*Cubic590Terminal.denBudget := by
    have dc : (Cubic590Numeric.c0:ℝ)=Cubic590Geometry.c0 := by
      simp only [Cubic590Numeric.c0,Cubic590Geometry.c0,Rat.cast_div,Rat.cast_ofNat]
    have sc : (Cubic590Numeric.sPlus:ℝ)=Cubic590Geometry.sp := by
      simp only [Cubic590Numeric.sPlus,Cubic590Numeric.s0,Cubic590Numeric.m0,
        Cubic590Geometry.sp,Cubic590Geometry.s0,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    simpa only [Cubic590Terminal.denBudget,dc,sc] using debt
  exact Cubic590Terminal.terminal_contradiction K D q (halfWidth R S m) x K0 hq.pos h0 qlog
    factB poly debt' compare

end Cubic590FullAnalytic
end
end

/-- The analytic bound required by the merged cubic reduction. -/
theorem OMA.solution : OMA.R_mse_3202090_R1_H2_R3_H1_R1.H1 :=
  Cubic590FullAnalytic.q_upper_even_590
