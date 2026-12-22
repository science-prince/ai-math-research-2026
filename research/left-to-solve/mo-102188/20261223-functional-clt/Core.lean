import Lean

namespace MarkovCardinalProcess

def firstSum : Nat → Nat
  | 0 => 0
  | n + 1 => firstSum n + (n + 1)

def secondSum : Nat → Nat
  | 0 => 0
  | n + 1 => secondSum n + (n + 1) * (n + 1)

theorem first_moment (n : Nat) : 2 * firstSum n = n * (n + 1) := by
  induction n <;> simp only [firstSum, Nat.mul_zero] <;> grind

theorem second_moment (n : Nat) :
    6 * secondSum n = n * (n + 1) * (2*n + 1) := by
  induction n <;> simp only [secondSum, Nat.mul_zero] <;> grind

theorem overlap_moment_clear (n : Nat) :
    6 * n * firstSum n = 6 * secondSum n + n * (n+1) * (n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    have h1 := first_moment (n+1)
    have h2 := second_moment (n+1)
    simp only [Nat.add_sub_cancel] at *
    grind

theorem pair_covariance (p q : Rat) :
    q - p*q = q*(1-p) := by grind

theorem conditional_variance_center (p a b : Rat) :
    p*a*a + (1-p)*b*b - (p*a + (1-p)*b)*(p*a + (1-p)*b)
      = p*(1-p)*(a-b)*(a-b) := by grind

theorem variance_around_sentinel (s u : Rat) :
    s-u*u ≤ s := by
  have h : 0 ≤ u*u := by
    by_cases hh : 0 ≤ u
    · exact Rat.mul_nonneg hh hh
    · have hm : 0 ≤ -u := by grind
      have hh2 := Rat.mul_nonneg hm hm
      grind
  grind

theorem chord_gap (a b c d : Rat)
    (h1 : a*a+b*b=1) (h2 : c*c+d*d=1) :
    2*(1-(a*c+b*d)) = (a-c)*(a-c) + (b-d)*(b-d) := by grind

theorem overlap_formula (m l a b : Rat) (hm : m ≠ 0) (hl : l ≠ 0)
    (h1 : 2*a=m*(m+1)) (h2 : 6*b=m*(m+1)*(2*m+1)) :
    2*(a/l-b/(m*l)) = (m*m-1)/(3*l) := by
  grind

theorem gauss_markov_covariance (s t u : Rat) (ht : t ≠ 0) :
    (s*s/(3*t))*(t*t/(3*u)) = (s*s/(3*u))*(t/3) := by grind

theorem switch_mass (m l a : Rat) (hm : m ≠ 0) (hl : l ≠ 0)
    (h : 2*a=m*(m+1)) :
    a*(1/m-1/l) = (m+1)*(l-m)/(2*l) := by grind

def bandMass : List (Rat × Rat) → Rat
  | [] => 0
  | (p,_) :: xs => p + bandMass xs

def centeredSecond : List (Rat × Rat) → Rat
  | [] => 0
  | (p,d) :: xs => p*(d*d) + centeredSecond xs

theorem sentinel_second_bound (xs : List (Rat × Rat))
    (h : ∀ pd ∈ xs, 0 ≤ pd.1 ∧ pd.2*pd.2 ≤ 1) :
    centeredSecond xs ≤ bandMass xs := by
  induction xs with
  | nil => simp [centeredSecond, bandMass]
  | cons pd xs ih =>
    rcases pd with ⟨p,d⟩
    have hp := h (p,d) (List.mem_cons_self)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hpd : p*(d*d) ≤ p := by
      have hm := Rat.mul_le_mul_of_nonneg_left hp.2 hp.1
      simpa using hm
    simp only [centeredSecond, bandMass]
    grind

theorem centered_bracket (ca cm cb ea em eb xa xm xb : Rat)
    (hc1 : ca ≤ cm) (hc2 : cm ≤ cb) (he1 : ea ≤ em) (he2 : em ≤ eb) :
    ca-ea-xa + (xa-xm) - (eb-ea) ≤ cm-em-xm ∧
    cm-em-xm ≤ cb-eb-xb + (xb-xm) + (eb-ea) := by
  constructor <;> grind

theorem fourth_moment_expansion (s2 s4 diag : Rat) :
    s4 + 3*(s2*s2-diag) = s4 + 3*s2*s2-3*diag := by grind

#print axioms first_moment
#print axioms second_moment
#print axioms overlap_moment_clear
#print axioms pair_covariance
#print axioms conditional_variance_center
#print axioms variance_around_sentinel
#print axioms chord_gap
#print axioms overlap_formula
#print axioms gauss_markov_covariance
#print axioms switch_mass
#print axioms sentinel_second_bound
#print axioms centered_bracket
#print axioms fourth_moment_expansion

end MarkovCardinalProcess
