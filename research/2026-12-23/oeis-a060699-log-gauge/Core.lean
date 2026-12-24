import Lean

/-! Finite rational mass-relocation and clipping arithmetic for the
log-cylinder argument. The short-interval prime theorem, real interval
argument, weak limits and Hausdorff gauges are NOT formalized here. -/
namespace MillsLogCylinders

def addLoss (L : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => addLoss L n + L n

theorem killedMassIdentity (M L : Nat → Rat)
    (h : ∀ n, M (n+1) = M n - L n) (n : Nat) :
    M n = M 0 - addLoss L n := by
  induction n with
  | zero => simp only [addLoss]; grind
  | succ n ih => rw [h n, ih, addLoss]; grind

theorem upperLossMonotone (L U : Nat → Rat) (h : ∀ j, L j ≤ U j)
    (n : Nat) : addLoss L n ≤ addLoss U n := by
  induction n with
  | zero => simp [addLoss]
  | succ n ih =>
    rw [addLoss, addLoss]
    have hh := h n
    grind

theorem killedMassBudget (M L U : Nat → Rat)
    (h : ∀ n, M (n+1) = M n - L n)
    (hLU : ∀ n, L n ≤ U n) (n : Nat) :
    M 0 - addLoss U n ≤ M n := by
  rw [killedMassIdentity M L h n]
  have hh := upperLossMonotone L U hLU n
  grind

theorem halfMassSurvives (M L U : Nat → Rat)
    (h : ∀ n, M (n+1) = M n - L n)
    (hLU : ∀ n, L n ≤ U n) (n : Nat)
    (hp : 0 < M 0) (hb : 2 * addLoss U n ≤ M 0) :
    0 < M n ∧ M 0 ≤ 2 * M n := by
  have hh := killedMassBudget M L U h hLU n
  grind

def sumRat : List Rat → Rat
  | [] => 0
  | x::xs => x + sumRat xs

theorem sumScale (a : Rat) (xs : List Rat) :
    sumRat (xs.map (fun x => a*x)) = a*sumRat xs := by
  induction xs with
  | nil => simp [sumRat]
  | cons x xs ih => simp only [List.map_cons, sumRat, ih]; grind

theorem splitMassConserved (M inv : Rat) (widths : List Rat)
    (hi : inv * sumRat widths = 1) :
    sumRat (widths.map (fun w => (M*inv)*w)) = M := by
  rw [sumScale]
  calc
    M * inv * sumRat widths = M * (inv * sumRat widths) := by grind
    _ = M := by rw [hi]; grind

theorem newDensityBound {M A parent width G inv : Rat}
    (hA : 0 ≤ A) (hi : 0 ≤ inv) (hm : M ≤ A*parent)
    (hcover : parent ≤ G*width) (hinv : inv*width = 1) :
    M*inv ≤ A*G := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hm hi
  have h2 := Rat.mul_le_mul_of_nonneg_left hcover hA
  have h3 := Rat.mul_le_mul_of_nonneg_right h2 hi
  have he : (A*(G*width))*inv = A*G := by
    calc
      (A*(G*width))*inv = (A*G)*(inv*width) := by grind
      _ = A*G := by rw [hinv]; grind
  rw [he] at h3
  exact Rat.le_trans h1 h3

theorem childMassBound {density A G w : Rat}
    (hw : 0 ≤ w) (hd : density ≤ A*G) :
    density*w ≤ (A*G)*w := Rat.mul_le_mul_of_nonneg_right hd hw

theorem restrictedMassBound (A : Rat) (xs : List (Rat × Rat))
    (hb : ∀ x ∈ xs, x.1 ≤ A*x.2) :
    sumRat (xs.map Prod.fst) ≤ A*sumRat (xs.map Prod.snd) := by
  induction xs with
  | nil => simp [sumRat]
  | cons x xs ih =>
    have h1 := hb x (by simp)
    have h2 := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, sumRat] at *
    grind

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

theorem triangularTwice (n : Nat) : 2*triangular n = n*(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [triangular, Nat.mul_add, ih]
    grind

def cap (K c : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => cap K c n * (K*c^(n+1))

theorem ratPowAdd (x : Rat) (a b : Nat) :
    x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]
    grind

theorem capFormula (K c : Rat) (n : Nat) :
    cap K c n = K^n*c^(triangular n) := by
  induction n with
  | zero => simp [cap,triangular]
  | succ n ih => rw [cap, ih, triangular, Rat.pow_succ K n, ratPowAdd]; grind

theorem parentContainment {a b u v q h : Rat}
    (ha : a+2 ≤ u) (hb : v ≤ b-2)
    (hl : u ≤ q) (hr : q ≤ v) (hh1 : h ≤ 1) :
    a < q ∧ q+h < b := by grind

theorem centralStartsInside {u s L h : Rat}
    (hl : 0 ≤ L)
    (h1 : u+L/4 ≤ s) (h2 : s ≤ u+L/2) (h3 : h ≤ L/4) :
    u ≤ s ∧ s+h ≤ u+L := by grind

theorem manySupportsCounting {B t H g D : Rat}
    (hl : g*t ≤ B) (hu : B ≤ D*H) (hH : 0 ≤ H) (hD : D ≤ g) :
    g*t ≤ g*H := by
  exact Rat.le_trans hl (Rat.le_trans hu (Rat.mul_le_mul_of_nonneg_right hD hH))

theorem logHullBound {r delta width : Rat}
    (hd : delta ≤ r) (hw : width ≤ r+2*delta) :
    width ≤ 3*r := by grind

theorem oldExponentEndpoint : (6 : Rat)/5 * (1 - (1 : Rat)/6) = 1 := by decide +kernel

theorem newExponentEndpoint : (15 : Rat)/13 * (1 - (2 : Rat)/15) = 1 := by decide +kernel

theorem actualOEISDistances :
    (15 : Rat)/13 < (1221 : Rat)/1000 ∧
    (6 : Rat)/5 < (1221 : Rat)/1000 ∧
    (1 : Rat)/6 < (17 : Rat)/100 ∧
    (2 : Rat)/15 < (17 : Rat)/100 ∧
    (1221 : Rat)/1000 * (1-(17 : Rat)/100) > 1 := by decide +kernel

#print axioms killedMassIdentity
#print axioms upperLossMonotone
#print axioms killedMassBudget
#print axioms halfMassSurvives
#print axioms sumScale
#print axioms splitMassConserved
#print axioms newDensityBound
#print axioms childMassBound
#print axioms restrictedMassBound
#print axioms triangularTwice
#print axioms ratPowAdd
#print axioms capFormula
#print axioms parentContainment
#print axioms centralStartsInside
#print axioms manySupportsCounting
#print axioms logHullBound
#print axioms oldExponentEndpoint
#print axioms newExponentEndpoint
#print axioms actualOEISDistances

end MillsLogCylinders
