import Lean

namespace W18Shadow

def raw : List (Fin 3) → Nat
  | [] => 0
  | d :: ds => 2^ds.length*d.val + 3*raw ds

theorem two_pow_nonzero_mod3 (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h|h <;> simp [h]

theorem raw_mod (d : Fin 3) (ds : List (Fin 3)) :
    raw (d::ds) %3 = ((2^ds.length %3)*d.val)%3 := by
  rw [raw, Nat.add_mod]
  have h : 3*raw ds %3 = 0 := by omega
  rw [h, Nat.add_zero, Nat.mod_mod, Nat.mul_mod]
  simp only [Nat.mod_eq_of_lt d.isLt]

theorem raw_same_length_inj {xs ys : List (Fin 3)} (hl : xs.length=ys.length)
    (h : raw xs=raw ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length=ys.length := by simpa using hl
      have hm := congrArg (fun t => t%3) h
      rw [raw_mod,raw_mod,← hl'] at hm
      have he : x=y := by
        apply Fin.ext
        have xlt := x.isLt
        have ylt := y.isLt
        rcases two_pow_nonzero_mod3 xs.length with hp|hp <;> rw [hp] at hm <;> omega
      subst y
      have hr : raw xs=raw ys := by
        rw [raw,raw,← hl'] at h
        omega
      rw [ih hl' hr]

inductive Arrow | short | pos | neg deriving DecidableEq

def ds : Arrow → List (Fin 3)
  | .short => [1]
  | .pos => [2,1]
  | .neg => [0,1]

def expand : List Arrow → List (Fin 3)
  | [] => []
  | b :: bs => ds b ++ expand bs

theorem expand_inj {a b : List Arrow} (h : expand a=expand b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons z zs => cases z <;> simp [expand,ds] at h
  | cons x xs ih =>
    cases b with
    | nil => cases x <;> simp [expand,ds] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [expand,ds] at h ⊢ <;> exact ih h

def translatedNum (w : List Arrow) : Nat := raw (expand w)
def timeCost (w : List Arrow) : Nat := (expand w).length

theorem word_equal_map_implies_equal {a b : List Arrow}
    (hlen : timeCost a=timeCost b) (hnum : translatedNum a=translatedNum b) : a=b :=
  expand_inj (raw_same_length_inj hlen hnum)

theorem distinct_word_unit_gap {a b : List Arrow} (hl : timeCost a=timeCost b) (h : a≠b) :
    translatedNum a+1≤translatedNum b ∨ translatedNum b+1≤translatedNum a := by
  have hn : translatedNum a≠translatedNum b := fun he => h (word_equal_map_implies_equal hl he)
  omega

def S0 (x : Rat) : Rat := (2/3)*x
def Sp (x : Rat) : Rat := (4/9)*x+2/9
def Sm (x : Rat) : Rat := (4/9)*x-2/9

theorem support_images :
    Sm (-2/5) = -2/5 ∧ Sm (2/5) = -2/45 ∧
    S0 (-2/5) = -4/15 ∧ S0 (2/5) = 4/15 ∧
    Sp (-2/5) = 2/45 ∧ Sp (2/5) = 2/5 := by decide +kernel

theorem image_overlap_and_endpoint_gap :
    S0 (-2/5) ≤ Sm (2/5) ∧ Sp (-2/5) ≤ S0 (2/5) ∧
    Sp (2/5)-S0 (2/5) = 2/15 := by decide +kernel

theorem pair_decode_margin :
    (2/9 : Rat) - ((2/3 : Rat)-4/9)*(2/5) = 2/15 ∧
    (2/9 : Rat) + ((2/3 : Rat)-4/9)*(2/5) = 14/45 := by decide +kernel

theorem ref_second_moment :
    ((1/2 : Rat)*(2/3)^2+(1/2 : Rat)*(4/9)^2) * (2/55) +
      (1/2 : Rat)*(2/9)^2 = 2/55 := by decide +kernel

theorem ref_odd_second_moment :
    (1/3 : Rat)^2+(2/3 : Rat)^2*(2/55) = 7/55 := by decide +kernel

theorem ref_total_second_moment :
    (2/3 : Rat)*(2/55)+(1/3 : Rat)*(7/55)=1/15 := by decide +kernel

theorem ref_valuation_covariance_correlation :
    (4/3 : Rat) - (4/3)^2 = -4/9 ∧
    (4 : Rat) - (4/3)^2 = 20/9 ∧ (-4/9 : Rat)/(20/9) = -1/5 := by decide +kernel

theorem ref_return_decode_coefficients :
    (81 : Rat)*(2/3)^2-81*(4/9)^2=20 ∧
    81*(2 : Rat)*(4/9)*(2/9)=16 ∧ 81*(2/9 : Rat)^2=4 ∧
    81*(4/9 : Rat)^2=16 := by decide +kernel


def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => isum f n + f n

theorem square_step (x y s e : Int) (h : 3*x=2*y+s*e) :
    9*(x*x) = 4*(y*y)+4*s*(e*y)+(s*s)*(e*e) := by
  have hh := congrArg (fun q : Int => q*q) h
  grind

theorem shadow_energy_balance (g e : Nat → Int) (s : Int) (N : Nat)
    (h : ∀ n < N, 3*g n = 2*g (n+1)+s*e n) :
    5*isum (fun n => g n*g n) N + 4*(g 0*g 0) =
    (s*s)*isum (fun n => e n*e n) N +
      4*s*isum (fun n => e n*g (n+1)) N + 4*(g N*g N) := by
  induction N with
  | zero => simp [isum]
  | succ n ih =>
    have ha := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))
    have hb := square_step _ _ s _ (h n (Nat.lt_succ_self _))
    simp only [isum,Int.mul_add]
    omega

theorem short_square_step (x y : Int) (h : 9*x=6*y) :
    81*(x*x) = 36*(y*y) := by
  have hh := congrArg (fun v : Int => v*v) h
  grind

theorem long_square_step (x y s e : Int) (h : 9*x=4*y+2*s*e) (he : e = 1 ∨ e = -1) :
    81*(x*x) = 16*(y*y)+16*s*(e*y)+4*(s*s) := by
  have hh := congrArg (fun v : Int => v*v) h
  rcases he with he|he <;> subst e <;> grind

theorem return_square_sum (x y : Nat → Int) (tag : Nat → Bool) (sgn : Nat → Int) (s : Int) (N : Nat)
    (h : ∀ i < N, if tag i then 9*x i=6*y i else 9*x i=4*y i+2*s*sgn i)
    (hs : ∀ i < N, tag i=false → sgn i=1 ∨ sgn i= -1) :
    81*isum (fun i => x i*x i) N =
      16*isum (fun i => y i*y i) N + 20*isum (fun i => if tag i then y i*y i else 0) N +
      16*s*isum (fun i => if tag i then 0 else sgn i*y i) N +
      4*(s*s)*isum (fun i => if tag i then 0 else 1) N := by
  induction N with
  | zero => simp [isum]
  | succ n ih =>
    have ht := h n (Nat.lt_succ_self _)
    have he := hs n (Nat.lt_succ_self _)
    have hi := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _)))
      (fun j hj => hs j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    simp only [isum,Int.mul_add]
    cases htag : tag n <;> simp [htag] at ht he ⊢
    · have hLong := long_square_step _ _ s _ ht he
      omega
    · have hShort := short_square_step _ _ ht
      omega

#print axioms two_pow_nonzero_mod3
#print axioms raw_mod
#print axioms raw_same_length_inj
#print axioms expand_inj
#print axioms word_equal_map_implies_equal
#print axioms distinct_word_unit_gap
#print axioms support_images
#print axioms image_overlap_and_endpoint_gap
#print axioms pair_decode_margin
#print axioms ref_second_moment
#print axioms ref_odd_second_moment
#print axioms ref_total_second_moment
#print axioms ref_valuation_covariance_correlation
#print axioms ref_return_decode_coefficients

#print axioms square_step
#print axioms shadow_energy_balance
#print axioms short_square_step
#print axioms long_square_step
#print axioms return_square_sum

end W18Shadow
