
import Init
import Init.Data.List.Sort.Lemmas
import Init.Data.Rat.Lemmas

open scoped Rat

namespace CubicDeterminantConstants

/-- The minimum sum of any increasing list, with lower endpoint b. -/
theorem increasing_weight (degs : List Nat) (b : Nat)
    (hi : degs.Pairwise (· < ·)) (hb : ∀ x∈degs, b≤x) :
    2*degs.sum+degs.length ≥ 2*(b*degs.length)+degs.length*degs.length := by
  induction degs generalizing b with
  | nil => simp
  | cons a degs ih =>
    have ha := hb a List.mem_cons_self
    have htail : ∀ x∈degs, b+1≤x := by
      intro x hx
      have z := List.rel_of_pairwise_cons hi hx
      omega
    have step := ih (b+1) hi.tail htail
    simp only [List.sum_cons,List.length_cons]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at step ⊢
    omega

theorem distinct_orders_weight (degs : List Nat) (hn : degs.Nodup) :
    2*degs.sum+degs.length ≥ degs.length*degs.length := by
  let leB := fun a b : Nat => decide (a≤b)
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

/-- Coefficient choices below the triangular degree cutoff necessarily repeat. -/
theorem repeated_degree_below_cutoff (degs : List Nat)
    (h : 2*degs.sum+degs.length < degs.length*degs.length) : ¬degs.Nodup :=
  fun hn => Nat.not_lt_of_le (distinct_orders_weight degs hn) h

/-- The one-billion determinant parameters have mu=209/250.  This is the exact
    no-rounding square-completion identity scaled by 62500. -/
theorem error_weight_identity (n h : Int) :
    104500*n*(n-h)+62500*h*(h-1)-(60819*n*n-62500*n) =
      (250*h-209*n)^2+62500*(n-h) := by grind

theorem error_weight_ge (n h : Int) (hn : h≤n) :
    60819*n*n-62500*n ≤ 104500*n*(n-h)+62500*h*(h-1) := by
  have e := error_weight_identity n h
  have hs := Int.sq_nonneg (250*h-209*n)
  have hm : 0≤62500*(n-h) := Int.mul_nonneg (by decide) (Int.sub_nonneg.mpr hn)
  omega

def natRat (x : Nat) : Rat := Rat.ofInt (Int.ofNat x)

/-- Numerator of the partial sum of exp(a/b), denominator b^n n!.
    The second output is that denominator. -/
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

theorem expPartialND_positive (a b n : Nat) (hb : 0<b) :
    0<(expPartialND a b n).2 := by
  induction n with
  | zero => exact Nat.succ_pos _
  | succ n ih =>
    change 0<b*(n+1)*(expPartialND a b n).2
    exact Nat.mul_pos (Nat.mul_pos hb (Nat.succ_pos _)) ih

theorem common_den_add (x y d : Int) (hd : d≠0) :
    (x /. d)+(y /. d)=(x+y) /. d := by
  rw [Rat.divInt_add_divInt _ _ hd hd,←Int.add_mul,Rat.divInt_mul_right hd]

theorem natRat_frac_eq_divInt (n d : Nat) :
    natRat n/natRat d=(n:Int) /. (d:Int) :=
  (Rat.divInt_eq_div _ _).symm

theorem scaled_fraction (s a f d : Nat) (hf : f≠0) (hd : d≠0) :
    natRat (f*s+a)/natRat (f*d) =
      natRat s/natRat d + natRat a/natRat (f*d) := by
  simp only [natRat_frac_eq_divInt,Int.natCast_mul,Int.natCast_add]
  have fi : (f : Int)≠0 := by exact mt Int.natCast_eq_zero.mp hf
  have di : (d : Int)≠0 := by exact mt Int.natCast_eq_zero.mp hd
  calc
    _ = ((f:Int)*s) /. ((f:Int)*d)+(a:Int) /. ((f:Int)*d) :=
      (common_den_add _ _ _ (Int.mul_ne_zero fi di)).symm
    _ = _ := by rw [Rat.divInt_mul_left fi]

/-- Taylor partial sum including its degree-zero term. -/
def taylorPartial (a b : Nat) : Nat → Rat
  | 0 => 1
  | n+1 => taylorPartial a b n+
      natRat (a^(n+1))/natRat (b^(n+1)*fac (n+1))

theorem expPartialND_ratio (a b n : Nat) (hb : 0<b) :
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


theorem expHi_is_partial_plus_tail (a b : Nat) (hb : 0<b) (h : a<b*(eTerms+2)) :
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

theorem root_reciprocals : 1/(1-1/1000^2)<w ∧ w/1000<1/999 := by decide +kernel

theorem ell_upper : 3*w/(1-1/999)<3004/1000 := by decide +kernel

theorem ell_real_lower : u+1/1000<2 ∧ u<2 := by decide +kernel

theorem nontriviality_and_lambda :
    3*u/(1-u/1000^13)<4 ∧ (2/(1000^15) : Rat)<1 ∧
    (5/(1000^13) : Rat)<1/1000 ∧ (5/(1000^12) : Rat)<14 := by decide +kernel

theorem m_lower : (3*(466/25)-1/1000)*1000/(3004/1000)>m0 := by decide +kernel

theorem rank_and_capacity : r*s>L/c ∧ s<1 ∧ rp*sp*c/L<(6*g)^2 := by decide +kernel

theorem K_and_factorial :
    m0*x0/c>9900 ∧ expLo 93 10>9900 ∧ (98/10/9900 : Rat)<1/1000 := by decide +kernel

theorem determinant_b : expLo 3669 1000>c*(r+sp/x0)/2 := by decide +kernel

theorem N_log_term :
    expLo 12 1>12*9900 ∧ (24/9900 : Rat)<25/10000 := by decide +kernel

theorem error_row :
    (L/2)*rp*5<93 ∧ (93/1000^12 : Rat)<1 ∧ expHi 1 1<3 ∧
    93*3<300 ∧ expLo 6 1>300 ∧ x0>6 := by decide +kernel

theorem rho_log_upper_and_margin :
    expLo 12905 5016>rho ∧
    (m0*(1-12905/1000/c)-3)*x0>12905/1000 := by decide +kernel

theorem rho_log_lower_and_main_gap :
    expHi 2572 1000<rho ∧ rhs<12419604/1000000 ∧ 12419604/1000000<lhs ∧
    lhs=12444940928/1000000000 := by decide +kernel

theorem portable_cutoff : radius^3=1000000000 ∧ radius^3<1000000001 := by decide +kernel

theorem exp_tail_factors :
  ([(69,10),(466,25),(93,10),(3669,1000),(12,1),(1,1),(6,1),
    (12905,5016),(2572,1000)] : List (Nat×Nat)).all
      (fun a => decide (0<a.2 ∧ a.1<a.2*(eTerms+2)))=true := by decide +kernel

#print axioms expPartialND_denominator
#print axioms expPartialND_positive
#print axioms scaled_fraction
#print axioms expPartialND_ratio
#print axioms expHi_is_partial_plus_tail
#print axioms increasing_weight
#print axioms distinct_orders_weight
#print axioms repeated_degree_below_cutoff
#print axioms error_weight_identity
#print axioms error_weight_ge
#print axioms t_and_unit_lower
#print axioms root_reciprocals
#print axioms ell_upper
#print axioms ell_real_lower
#print axioms nontriviality_and_lambda
#print axioms m_lower
#print axioms rank_and_capacity
#print axioms K_and_factorial
#print axioms determinant_b
#print axioms N_log_term
#print axioms error_row
#print axioms rho_log_upper_and_margin
#print axioms rho_log_lower_and_main_gap
#print axioms portable_cutoff
#print axioms exp_tail_factors

section RowSupport

variable {I C α : Type} [DecidableEq I] [Lean.Grind.Semiring α]

/-- After scaling genuine Taylor rows, their shape depends only on the chosen
    nonnegative degree. Rows from the error subset are arbitrary. -/
def normalizedSeriesRows (good : List I) (degree : I → Nat)
    (nodes : C → α) (errorRows : I → C → α) : I → C → α :=
  fun i j => if i∈good then nodes j^(degree i) else errorRows i j

def scaleSeriesRows (weights : I → α) (A : I → C → α) : I → C → α :=
  fun i j => weights i * A i j

/-- Abstract determinant step with the standard alternating and row-scaling
    laws as arguments; it does not assume the wanted coefficient vanishing. -/
theorem low_degree_term_vanishes
    (det : (I → C → α) → α) (good : List I) (hd : good.Nodup)
    (degree : I → Nat) (nodes : C → α) (errorRows : I → C → α) (weights : I → α)
    (total : Nat) (hs : (good.map degree).sum≤total)
    (hlow : 2*total+good.length<good.length*good.length)
    (alt : ∀ A : I → C → α, ∀ i j, i≠j → (∀ t, A i t=A j t) → det A=0)
    (scaled : ∀ A : I → C → α, ∀ v : I → α, det A=0 → det (scaleSeriesRows v A)=0) :
    det (scaleSeriesRows weights (normalizedSeriesRows good degree nodes errorRows))=0 := by
  apply scaled
  apply Classical.byContradiction
  intro hn
  have hne : ∀ a b, a∈good → b∈good → a≠b → degree a≠degree b := by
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

/-- A coefficient expressed as a finite list sum of row choices vanishes
    when every row choice obeys the same low-degree cutoff. -/
theorem low_degree_sum_vanishes {T : Type} (terms : List T)
    (det : (I → C → α) → α) (good : List I) (hd : good.Nodup)
    (degree : T → I → Nat) (nodes : C → α)
    (errorRows : T → I → C → α) (weights : T → I → α) (total : Nat)
    (hs : ∀ z∈terms, (good.map (degree z)).sum≤total)
    (hlow : 2*total+good.length<good.length*good.length)
    (alt : ∀ A : I → C → α, ∀ i j, i≠j → (∀ t, A i t=A j t) → det A=0)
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

#print axioms low_degree_term_vanishes
#print axioms low_degree_sum_vanishes

end CubicDeterminantConstants
