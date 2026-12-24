import Lean

namespace BooleSurvivorAlgebra

def qsum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => qsum f n + f n

def loss (d : Nat → Rat) (n : Nat) : Rat := d n - d (n + 1)

theorem qsum_add (f g : Nat → Rat) (n : Nat) :
    qsum (fun k => f k + g k) n = qsum f n + qsum g n := by
  induction n with
  | zero => simp only [qsum]; grind
  | succ n ih => simp only [qsum, ih]; grind

theorem qsum_sub (f g : Nat → Rat) (n : Nat) :
    qsum (fun k => f k - g k) n = qsum f n - qsum g n := by
  induction n with
  | zero => simp only [qsum]; grind
  | succ n ih => simp only [qsum, ih]; grind

theorem qsum_scale (f : Nat → Rat) (r : Rat) (n : Nat) :
    qsum (fun k => r * f k) n = r * qsum f n := by
  induction n with
  | zero => simp [qsum]
  | succ n ih => simp only [qsum, ih]; grind

theorem tail_mass (d : Nat → Rat) (k m : Nat) :
    qsum (fun j => loss d (k + j)) m = d k - d (k + m) := by
  induction m with
  | zero => simp only [qsum, Nat.add_zero]; grind
  | succ m ih =>
      rw [qsum, ih]
      unfold loss
      grind

theorem finite_occupation (d f : Nat → Rat) (m : Nat) :
    qsum (fun n => loss d n * qsum f (n + 1)) m =
      qsum (fun k => (d k - d m) * f k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have H :
          qsum (fun k => (d k - d (m + 1)) * f k) m =
            qsum (fun k => (d k - d m) * f k) m + loss d m * qsum f m := by
        rw [← qsum_scale, ← qsum_add]
        apply congrArg (fun g : Nat → Rat => qsum g m)
        funext k
        unfold loss
        grind
      change qsum (fun n => loss d n * qsum f (n + 1)) m +
          loss d m * (qsum f m + f m) =
        qsum (fun k => (d k - d (m + 1)) * f k) m +
          (d m - d (m + 1)) * f m
      rw [ih, H]
      unfold loss
      grind

theorem recursion_mass (d e square p : Rat)
    (hderivative : d * (1 + square) = e * square)
    (hbranch : p * (1 + square) = e) (hpos : 0 < square) : p = e - d := by
  have hz : 1 + square ≠ 0 := by grind
  grind

theorem first_corrector (l1 lu d1 du u m : Rat)
    (hl1 : l1 = 1) (heq : u - lu = d1 - m) :
    l1 + lu + d1 + du - (1 + u) = m + du := by
  grind

theorem two_correctors (l1 lu lv d1 du dv u v m q : Rat)
    (hl1 : l1 = 1) (hu : u - lu = d1 - m) (hv : v - lv = du - q) :
    l1 + lu + lv + d1 + du + dv - (1 + u + v) = m + q + dv := by
  grind

theorem pressure_constant
    (pi invPi k halfMoment u0 bu epsilon c : Rat) (hp : pi * invPi = 1)
    (hc : c = k * invPi ^ 2 - halfMoment * invPi ^ 3 +
         u0 * invPi - bu * invPi ^ 2) :
    pi * (c + epsilon) - k * invPi + halfMoment * invPi ^ 2 - u0 + bu * invPi =
      pi * epsilon := by
  grind

theorem cutoff_gap (b c r : Rat)
    (hgap : c * (c - b) = 1) :
    c * (r - b) + c * (c - r) = 1 := by
  grind

theorem cutoff_reciprocal (r b rb bb : Rat)
    (hr : r * rb = 1) (hb : b * bb = 1) :
    (rb - bb) * (r * b) = b - r := by
  grind

end BooleSurvivorAlgebra

#print axioms BooleSurvivorAlgebra.qsum_add
#print axioms BooleSurvivorAlgebra.qsum_sub
#print axioms BooleSurvivorAlgebra.qsum_scale
#print axioms BooleSurvivorAlgebra.tail_mass
#print axioms BooleSurvivorAlgebra.finite_occupation
#print axioms BooleSurvivorAlgebra.recursion_mass
#print axioms BooleSurvivorAlgebra.first_corrector
#print axioms BooleSurvivorAlgebra.two_correctors
#print axioms BooleSurvivorAlgebra.pressure_constant
#print axioms BooleSurvivorAlgebra.cutoff_gap
#print axioms BooleSurvivorAlgebra.cutoff_reciprocal
