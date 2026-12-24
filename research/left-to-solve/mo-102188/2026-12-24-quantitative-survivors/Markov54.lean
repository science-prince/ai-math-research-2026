import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768

namespace Markov54
open Lean.Grind

def Mon (f : Rat → Rat) : Prop := ∀ ⦃u v : Rat⦄, u ≤ v → f u ≤ f v

theorem middle_in {f : Rat → Rat} (mono : Mon f)
    (b x y : Rat) (hx : 1/2-b ≤ x) (hy : y ≤ 1/2+b)
    (h : f (1/2-b) = 1/2+b) : y ≤ f x := by
  have ht := mono hx
  grind

theorem middle_out {f : Rat → Rat} (mono : Mon f)
    (b x y : Rat) (hx : x ≤ 1/2+b) (hy : 1/2-b < y)
    (h : f (1/2+b) = 1/2-b) : f x < y := by
  have ht := mono hx
  grind

theorem child_areas (b : Rat) :
    (1/2-b)*(1/2+b) = 1/4-b*b ∧
    (1-(1/2-b))*(1-(1/2+b)) = 1/4-b*b := by
  constructor <;> grind

theorem middle_area (b : Rat) :
    ((1/2+b)-(1/2-b))*((1/2+b)-(1/2-b)) = 4*b*b := by
  grind

theorem child_intensity_step (l b n k q : Rat)
    (h : 4*b*b*l = 1) (hl : l ≠ 0) (hq : 4*q = k) :
    (1/4-b*b)*(n*l*k) = n*(l-1)*q := by
  grind

theorem decision_intensity_step (l b n k : Rat)
    (h : 4*b*b*l = 1) :
    4*b*b*(n*l*k) = n*k := by
  grind

theorem budget_telescope (ell : Nat) (l : Rat) (scale : Nat → Rat)
    (h0 : scale 0 = l*(ell : Rat))
    (hstep : ∀ j : Nat, j < ell →
      4*scale (j+1) = scale j - l/(4:Rat)^j) :
    ∀ j : Nat, j ≤ ell → (4:Rat)^j*scale j = l*((ell : Rat)-(j : Rat)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hz : ((0 : Nat) : Rat) = 0 := rfl
    rw [Rat.pow_zero, hz]
    grind
  | succ j ih =>
    intro hj
    have hle : j ≤ ell := by omega
    have hlt : j < ell := by omega
    have a := ih hle
    have b := hstep j hlt
    have hp : (4:Rat)^j ≠ 0 := by
      have hpos : (0 : Rat) < (4:Rat)^j := Rat.pow_pos (by decide)
      grind
    rw [Rat.pow_succ]
    have hcast : (((j+1 : Nat)) : Rat) = (j : Rat)+1 := by simp
    rw [hcast]
    have hmul := congrArg (fun x : Rat => (4:Rat)^j*x) b
    have hd : l/(4:Rat)^j * (4:Rat)^j = l := Rat.div_mul_cancel hp
    grind

theorem powers_product (j : Nat) : (2:Rat)^j * (2:Rat)^j = (4:Rat)^j := by
  induction j with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
  | succ j ih => rw [Rat.pow_succ, Rat.pow_succ]; grind

theorem constant_gain_squared (j : Nat) (g q : Rat)
    (h : (4:Rat)^j*q*q = g*g) : ((2:Rat)^j*q)^2 = g*g := by
  have hw := powers_product j
  rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
  grind

def put (b : Bool) : Nat → List Bool → List Bool
  | 0, xs => b :: xs
  | _+1, [] => [b]
  | n+1, x::xs => x :: put b n xs

def clearFirst : List Bool → List Bool
  | [] => []
  | true::xs => false::xs
  | false::xs => false::clearFirst xs

def service : Nat → List Bool → List Bool
  | 0, xs => false :: clearFirst xs
  | _+1, [] => [false]
  | n+1, x::xs => x :: service n xs

def live : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat + live xs

theorem put_length (i : Nat) (xs : List Bool) (b : Bool) :
    (put b i xs).length = xs.length+1 := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i <;> simp [put, ih, Nat.add_assoc]

theorem put_live (i : Nat) (xs : List Bool) (b : Bool) :
    live (put b i xs) = live xs+b.toNat := by
  induction xs generalizing i with
  | nil => cases i <;> cases b <;> rfl
  | cons x xs ih =>
    cases i <;> simp [put, live, ih] <;> omega

theorem clear_length (xs : List Bool) : (clearFirst xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [clearFirst,ih]

theorem clear_live (xs : List Bool) : live (clearFirst xs) = live xs-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [clearFirst,live,ih,Nat.add_comm]

theorem service_length (i : Nat) (xs : List Bool) :
    (service i xs).length = xs.length+1 := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i <;> simp [service, ih, clear_length, Nat.add_assoc]

theorem service_split (a b : List Bool) :
    service a.length (a++b) = a ++ (false :: clearFirst b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [service, ih]

theorem live_concat (a b : List Bool) : live (a++b) = live a+live b := by
  induction a with
  | nil => simp [live]
  | cons x xs ih => simp [live,ih,Nat.add_assoc]

theorem service_live (a b : List Bool) :
    live (service a.length (a++b)) = live a+(live b-1) := by
  rw [service_split, live_concat]
  simp [live,clear_live]

def expand (xs : List Bool) : List (List Bool) :=
  (List.range (xs.length+1)).flatMap fun i =>
    (List.range (xs.length+2)).map fun j => service j (put true i xs)

def levels : Nat → List (List Bool)
  | 0 => [[true]]
  | m+1 => (levels m).flatMap expand

def counts (m : Nat) : List Nat :=
  (List.range (m+2)).map fun n => ((levels m).filter fun h => live h == n).length

theorem n_one : counts 0 = [0,1] := by decide
theorem n_two : counts 1 = [0,4,2] := by decide
theorem n_three : counts 2 = [0,54,52,14] := by decide

theorem n_four : counts 3 = [0,1534,2196,1108,202] := by decide

theorem miss_if_max (x : Rat) :
    x*(1-x) + (1-x)*(1-x)/2 = (1-x*x)/2 := by
  grind

theorem rareODE_factor (z x : Rat) :
    z*(1-x) + z*(2*x-1)/2 = z/2 := by
  grind

theorem rareODE_mass (u v z x b d : Rat)
    (h : b*v = 1+z*(1-x)*u) (hd : d = z*(2*x-1)) :
    b*v + (d/2-z/2)*u = 1 := by
  grind

end Markov54

#print axioms Markov54.middle_in
#print axioms Markov54.middle_out
#print axioms Markov54.child_areas
#print axioms Markov54.middle_area
#print axioms Markov54.child_intensity_step
#print axioms Markov54.decision_intensity_step
#print axioms Markov54.budget_telescope
#print axioms Markov54.powers_product
#print axioms Markov54.constant_gain_squared
#print axioms Markov54.put_length
#print axioms Markov54.put_live
#print axioms Markov54.clear_length
#print axioms Markov54.clear_live
#print axioms Markov54.service_length
#print axioms Markov54.service_split
#print axioms Markov54.live_concat
#print axioms Markov54.service_live
#print axioms Markov54.n_one
#print axioms Markov54.n_two
#print axioms Markov54.n_three
#print axioms Markov54.n_four
#print axioms Markov54.miss_if_max
#print axioms Markov54.rareODE_factor
#print axioms Markov54.rareODE_mass
