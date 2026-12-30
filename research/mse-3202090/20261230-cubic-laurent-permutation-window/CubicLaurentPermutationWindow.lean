
import Init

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

/-- Exact removal of the same weighted column center for every permutation. -/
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
    ∃ a∈l, ∀ b∈l, f a≤f b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f a≤f z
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
    ∃ a∈l, ∀ b∈l, f b≤f a := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,ht⟩ := ih e
      by_cases le : f z≤f a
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

/-- With a bound cap on the absolute doubled center, the actual
    exponent spread of the whole permutation list is at most cap. -/
theorem permutation_exponent_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L cap : Nat) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈perms, -(cap:Int)≤doubledCenter L ell w p ∧ doubledCenter L ell w p≤(cap:Int)) :
    ∃ nmin D : Nat, D≤cap ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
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


/-- The squared form avoids square roots and all rounding of the capacity. -/
theorem permutation_exponent_squared_window {n : Nat} (coef : Fin n → Fin n → Int)
    (L : Nat) (capacity : Int) (ell r w : Fin n → Nat) (perms : List (SignedPermutation n))
    (hne : perms≠[])
    (hc : ∀ p∈perms, 36*(doubledCenter L ell w p)^2 ≤ capacity) :
    ∃ nmin D : Nat, 36*(D:Int)^2≤capacity ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
  obtain ⟨p,hp,hlo⟩ := min_nat_on_nonempty (exponentOf ell w) perms hne
  obtain ⟨q,hq,hhi⟩ := max_nat_on_nonempty (exponentOf ell w) perms hne
  let D := exponentOf ell w q-exponentOf ell w p
  let P := doubledCenter L ell w p
  let Q := doubledCenter L ell w q
  have hP := exponent_center_identity L ell w p
  have hQ := exponent_center_identity L ell w q
  have hPQ : exponentOf ell w p≤exponentOf ell w q := hlo q hq
  have d : 2*(D:Int)=Q-P := by dsimp [D,P,Q]; omega
  have bp : 36*P^2≤capacity := hc p hp
  have bq : 36*Q^2≤capacity := hc q hq
  have nz : 0≤36*(Q+P)^2 := Int.mul_nonneg (by decide) (Int.sq_nonneg _)
  have pair : 4*(36*(D:Int)^2)=2*(36*Q^2)+2*(36*P^2)-36*(Q+P)^2 := by
    have ed : (2*(D:Int))^2=(Q-P)^2 := congrArg (fun k : Int => k^2) d
    grind only
  refine ⟨exponentOf ell w p,D,by omega,?_⟩
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  rw [permutationTerm_exponent]
  exact ⟨hlo v hv,by have h := hhi v hv; dsimp [D]; omega⟩

section FieldExpansion

variable {F : Type} [Field F]
attribute [local instance] Ring.intCast

def monomialValue (U alpha : F) (t : MinorTerm) : F := (t.coeff:F)*U^t.uexp*alpha^t.aexp

theorem value_combine (U alpha : F) (a b : MinorTerm) :
    monomialValue U alpha (combineTerms a b)=monomialValue U alpha a*monomialValue U alpha b := by
  simp only [monomialValue,combineTerms,Ring.intCast_mul,Semiring.pow_add]
  grind only

theorem value_product (U alpha : F) (l : List MinorTerm) :
    monomialValue U alpha (productTerm l)=(l.map (monomialValue U alpha)).prod := by
  induction l with
  | nil => simp only [monomialValue,productTerm,List.map_nil,List.prod_nil,Ring.intCast_one,
      Semiring.pow_zero,Semiring.mul_one]
  | cons t ts ih =>
    change monomialValue U alpha (combineTerms t (productTerm ts)) =
      monomialValue U alpha t*(ts.map (monomialValue U alpha)).prod
    rw [value_combine,ih]

/-- A Leibniz product over one permutation becomes an actual integer
    coefficient and two powers. The sign is kept, not discarded. -/
theorem permutation_monomial_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (p : SignedPermutation n) :
    monomialValue U alpha (permutationTerm coef ell r w p) =
      (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod := by
  unfold permutationTerm
  rw [value_combine,value_product]
  simp only [monomialValue,entryTerm,Semiring.pow_zero,Semiring.mul_one,List.map_map,Function.comp_def]


theorem signed_permutation_sum_value {n : Nat} (coef : Fin n → Fin n → Int)
    (ell r w : Fin n → Nat) (U alpha : F) (ps : List (SignedPermutation n)) :
    ((ps.map (permutationTerm coef ell r w)).map (monomialValue U alpha)).sum =
      (ps.map (fun p => (p.sign:F)*((List.finRange n).map
        (fun i => (coef i (p.fn i):F)*U^(ell i*r (p.fn i))*alpha^(ell i*w (p.fn i)))).prod)).sum := by
  simp only [List.map_map,Function.comp_def,permutation_monomial_value]

end FieldExpansion

#print axioms productTerm_aexp
#print axioms permutationTerm_exponent
#print axioms finRange_perm
#print axioms int_sum_fin_perm
#print axioms int_cast_nat_sum
#print axioms int_sum_linear
#print axioms exponent_center_identity
#print axioms min_nat_on_nonempty
#print axioms max_nat_on_nonempty
#print axioms permutation_exponent_window
#print axioms permutation_exponent_squared_window
#print axioms value_combine
#print axioms value_product
#print axioms permutation_monomial_value
#print axioms signed_permutation_sum_value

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

theorem island_nonnegative (xs : List α) (f : α→Int) (hf : ∀ a,0≤f a) :
    0≤island xs f := by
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

theorem island_le_subset [BEq α] [LawfulBEq α] (f : α → Int) (hf : ∀ a,0≤f a)
    (xs ys : List α) (nd : xs.Nodup) (hs : xs ⊆ ys) : island xs f≤island ys f := by
  induction xs generalizing ys with
  | nil => exact island_nonnegative ys f hf
  | cons a xs ih =>
    obtain ⟨na,nt⟩ := List.nodup_cons.mp nd
    have ma : a∈ys := hs List.mem_cons_self
    have rest : xs ⊆ ys.erase a := by
      intro x hx
      have ne : x≠a := fun e => na (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (hs (List.mem_cons_of_mem a hx))
    have ep := island_perm f (List.perm_cons_erase ma)
    change island ys f=f a+island (ys.erase a) f at ep
    change f a+island xs f≤island ys f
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

theorem gramList_nonnegative (xs : List (Int×Int)) : 0≤gramList xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    exact Int.add_nonneg (island_nonnegative _ _ (fun b => Int.sq_nonneg _)) ih

theorem cauchy_int (xs : List (Int×Int)) : (dab xs)^2≤xa xs*ya xs := by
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
    (h0 : sumX xs=0) (hx : 3*xa xs=rowVal) (hy : 3*ya (xs.map (cY c))≤colVal) :
    36*(dab xs)^2≤rowVal*colVal := by
  have square := cauchy_int (xs.map (cY c))
  rw [centerY_dot,h0,Int.mul_zero,Int.sub_zero,centerY_x] at square
  have hs : 4*(dab xs)^2≤xa xs*ya (xs.map (cY c)) := by
    have p : (2*dab xs)^2=4*(dab xs)^2 := by grind only
    exact p ▸ square
  have hb := Int.mul_le_mul_of_nonneg_left hs (by decide : 0≤(9:Int))
  have nonx : 0≤xa xs := island_nonnegative xs _ (fun a=>Int.sq_nonneg _)
  have hcol := Int.mul_le_mul_of_nonneg_left hy (Int.mul_nonneg (by decide : 0≤(3:Int)) nonx)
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
      have f : (cent (n+1) : Nat→Int) = (fun i:Nat=>1*(cent n i)+(-1)*1) := by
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
    3*island cols (columnSq S)≤(R:Int)*(S:Int)*((S:Int)^2-1) := by
  have le := island_le_subset (columnSq S) (fun c=>Int.sq_nonneg _) cols (rect R S) nd hc
  rw [rect_sum_column_sq] at le
  have e := (centered_sum_and_sq S).2
  have k := Int.mul_le_mul_of_nonneg_left le (by decide : 0≤(3:Int))
  have rhs : 3*((R:Int)*sumCentSq S)=(R:Int)*(S:Int)*((S:Int)^2-1) := by
    calc
      _ = (R:Int)*(3*sumCentSq S) := by grind only
      _ = (R:Int)*((S:Int)*((S:Int)^2-1)) := congrArg (fun k:Int=>(R:Int)*k) e
      _ = _ := by grind only
  rw [rhs] at k
  exact k

#print axioms island_const
#print axioms island_lin
#print axioms island_perm
#print axioms island_le_subset
#print axioms crossSquare_sum_expanded
#print axioms gramList_eq
#print axioms cauchy_int
#print axioms centerY_dot
#print axioms centered_capacity_exact
#print axioms centered_sum_and_sq
#print axioms rect_sum_column_sq
#print axioms selected_column_square_bound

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
    36*(doubledCenter L ell w p)^2≤rowVal K L*colVal R S := by
  have hY : 3*ya ((weightPairs L ell w p).map (cY ((S:Int)-1)))≤colVal R S := by
    rw [weightPairs_col_eq ell r w p]
    exact selected_column_square_bound R S _ hcN hcR
  rw [←weightPairs_dot]
  exact centered_capacity_exact _ _ _ _ (weightPairs_row_zero k ell w p hr)
    (weightPairs_row_sq k ell w p hr) hY

/-- Exact finite exponent window from the row/column rectangles and arbitrary
    determinant permutation list: no assumed Cauchy bound, no rounding. -/
theorem exact_laurent_monomial_window {n K L R S : Nat} (coef : Fin n → Fin n → Int)
    (k ell r w : Fin n → Nat) (perms : List (SignedPermutation n)) (hn : perms≠[])
    (hr : (rowPairs k ell).Perm (rect K L))
    (hcN : (colPairs r w).Nodup) (hcR : colPairs r w ⊆ rect R S) :
    ∃ nmin D : Nat, 36*(D:Int)^2≤rowVal K L*colVal R S ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D :=
  permutation_exponent_squared_window coef L _ ell r w perms hn
    (fun p _ => exact_laurent_centered_capacity k ell r w p hr hcN hcR)

#print axioms rect_sum_second
#print axioms weightPairs_dot
#print axioms weightPairs_row_zero
#print axioms weightPairs_row_sq
#print axioms weightPairs_col_eq
#print axioms exact_laurent_centered_capacity
#print axioms exact_laurent_monomial_window

section IntegerCapacityRatio

theorem square_ge_one_of_pos (v : Int) (hp : 0<v) : 0≤v^2-1 := by
  have h1 : 0≤v-1 := by omega
  have h2 : 0≤v+1 := by omega
  have z := Int.mul_nonneg h1 h2
  have e : (v-1)*(v+1)=v^2-1 := by grind only
  exact e ▸ z

/-- Pure rational comparison turning the checked squared window into the
    paper's unsquared bound D < g*N*L*S. Here g = A/B with A,B > 0. -/
theorem capacity_ratio_bound (D N L R S A B : Int)
    (hD : 0≤D) (hN : 0<N) (hL : 0<L) (hR : 0<R) (hS : 0<S) (hA : 0<A) (hB : 0<B)
    (hC : 36*D^2≤N*(L^2-1)*R*S*(S^2-1))
    (hratio : B^2*(R*S)<36*A^2*N) :
    B*D<A*N*L*S := by
  have hs0 := square_ge_one_of_pos S hS
  have c1 : (L^2-1)*(S^2-1)≤L^2*(S^2-1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hs0
  have c2 : L^2*(S^2-1)≤L^2*S^2 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.sq_nonneg _)
  have c3 := Int.mul_le_mul_of_nonneg_left (Int.le_trans c1 c2)
    (Int.le_of_lt (Int.mul_pos hN (Int.mul_pos hR hS)))
  let T := N*L^2*S^2
  have cc : 36*D^2≤(R*S)*T := by
    calc
      _ ≤ N*(L^2-1)*R*S*(S^2-1) := hC
      _ = (N*(R*S))*((L^2-1)*(S^2-1)) := by grind only
      _ ≤ (N*(R*S))*(L^2*S^2) := c3
      _ = _ := by dsimp [T]; grind only
  have Tpos : 0<T := by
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
  by_cases done : B*D<A*N*L*S
  · exact done
  · have rev : A*N*L*S≤B*D := by omega
    have an : 0≤A*N*L*S := Int.le_of_lt (Int.mul_pos (Int.mul_pos (Int.mul_pos hA hN) hL) hS)
    have bn : 0≤B*D := Int.mul_nonneg (Int.le_of_lt hB) hD
    have mul1 := Int.mul_le_mul_of_nonneg_right rev an
    have mul2 := Int.mul_le_mul_of_nonneg_left rev bn
    have z : (A*N*L*S)^2≤(B*D)^2 := by
      have el : (A*N*L*S)^2=(A*N*L*S)*(A*N*L*S) := by grind only
      have er : (B*D)^2=(B*D)*(B*D) := by grind only
      rw [el,er]
      exact Int.le_trans mul1 mul2
    have bad := Int.mul_le_mul_of_nonneg_left z (by decide : 0≤(36:Int))
    omega

end IntegerCapacityRatio

#print axioms square_ge_one_of_pos
#print axioms capacity_ratio_bound

theorem exact_laurent_window_ratio {n K L R S : Nat}
    (coef : Fin n → Fin n → Int) (A B : Int) (k ell r w : Fin n → Nat)
    (perms : List (SignedPermutation n)) (hne : perms≠[])
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S) (hA : 0<A) (hB : 0<B)
    (shape : B^2*((R:Int)*(S:Int))<36*A^2*((K:Int)*(L:Int)))
    (hr : (rowPairs k ell).Perm (rect K L))
    (hcN : (colPairs r w).Nodup) (hcR : colPairs r w ⊆ rect R S) :
    ∃ nmin D : Nat, B*(D:Int) < A*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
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

#print axioms exact_laurent_window_ratio

theorem rect_member (a b R S : Nat) :
    (a,b)∈rect R S ↔ a<R ∧ b<S := by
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
    (hr : ∀ i,r i<R) (hw : ∀ i,w i<S) : colPairs r w ⊆ rect R S := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact (rect_member _ _ _ _).mpr ⟨hr j,hw j⟩

theorem row_full_rect {n K L : Nat} (k ell : Fin n → Nat)
    (hn : n=K*L) (hinj : Function.Injective (fun i=>(k i,ell i)))
    (hk : ∀ i,k i<K) (he : ∀ i,ell i<L) : (rowPairs k ell).Perm (rect K L) := by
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
  by_cases e : a∈xs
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

/-- Actual rectangular row enumeration and a selected injective column
    map, with no separate shape hypotheses on the resulting lists. -/
theorem canonical_laurent_exponent_window (K L R S : Nat)
    (coef : Fin (K*L) → Fin (K*L) → Int) (A B : Int)
    (cols : Fin (K*L) → Fin R × Fin S) (hc : Function.Injective cols)
    (perms : List (SignedPermutation (K*L))) (hne : perms≠[])
    (hK : 0<K) (hL : 0<L) (hR : 0<R) (hS : 0<S) (hA : 0<A) (hB : 0<B)
    (shape : B^2*((R:Int)*(S:Int))<36*A^2*((K:Int)*(L:Int))) :
    let ell := fun i : Fin (K*L) => i.val%L
    let r := fun i : Fin (K*L) => (cols i).1.val
    let w := fun i : Fin (K*L) => (cols i).2.val
    ∃ nmin D : Nat, B*(D:Int) < A*((K:Int)*(L:Int))*(L:Int)*(S:Int) ∧
      ∀ t∈perms.map (permutationTerm coef ell r w), nmin≤t.aexp ∧ t.aexp≤nmin+D := by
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

#print axioms rect_member
#print axioms rect_nodup
#print axioms rect_length
#print axioms row_full_rect
#print axioms canonical_laurent_exponent_window

end CubicLaurentWindow
