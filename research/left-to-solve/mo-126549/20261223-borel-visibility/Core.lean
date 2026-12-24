import Lean

namespace Visibility

def choose (v : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x :: xs => if v x then some x else choose v xs

theorem chooseNone (v : Nat → Bool) (xs : List Nat) :
    choose v xs = none ↔ xs.any v = false := by
  induction xs with
  | nil => simp [choose]
  | cons x xs ih => cases hx : v x <;> simp [choose, hx, ih]

theorem chooseSome (v : Nat → Bool) (xs : List Nat) (i : Nat)
    (h : choose v xs = some i) : i ∈ xs ∧ v i = true := by
  induction xs with
  | nil => simp [choose] at h
  | cons x xs ih =>
    cases hx : v x
    · simp [choose, hx] at h
      obtain ⟨hm, hv⟩ := ih h
      exact ⟨List.mem_cons_of_mem x hm, hv⟩
    · simp [choose, hx] at h
      subst i
      exact ⟨List.mem_cons_self, hx⟩

theorem chooseAppend (v : Nat → Bool) (ps ss : List Nat) :
    choose v (ps ++ ss) = (choose v ps).orElse (fun _ => choose v ss) := by
  induction ps with
  | nil => rfl
  | cons x xs ih => cases hx : v x <;> simp [choose, hx, ih, Option.orElse]

/-- One priority choice saturates all initial-segment visibility capacities. -/
theorem prefixExact (v : Nat → Bool) (ps ss : List Nat) :
    (choose v (ps ++ ss)).any (fun i => ps.contains i) = ps.any v := by
  rw [chooseAppend]
  cases hp : choose v ps with
  | none =>
    have h0 := (chooseNone v ps).mp hp
    cases hs : choose v ss with
    | none => simp [Option.orElse, Option.any, h0]
    | some i =>
      have hi := (chooseSome v ss i hs).2
      have hn : ps.contains i = false := by
        cases hc : ps.contains i
        · rfl
        · have hm := List.contains_iff_mem.mp hc
          have ht := List.any_eq_true.mpr ⟨i, hm, hi⟩
          rw [h0] at ht
          contradiction
      have hnmem : i ∉ ps := by
        intro hmem
        have contra := List.contains_iff_mem.mpr hmem
        rw [hn] at contra
        contradiction
      simp [Option.orElse, Option.any, h0, hnmem]
  | some i =>
    obtain ⟨hm, hv⟩ := chooseSome v ps i hp
    have ht : ps.any v = true := List.any_eq_true.mpr ⟨i, hm, hv⟩
    simp [Option.orElse, Option.any, hm, ht]

def Row := Rat × (Nat → Bool)

def value (w : Rat) (b : Bool) : Rat := if b then w else 0

def cap (rs : List Row) (s : List Nat) : Rat :=
  (rs.map fun r => value r.1 (s.any r.2)).sum

def mass (rs : List Row) (all s : List Nat) : Rat :=
  (rs.map fun r => value r.1 ((choose r.2 all).any (fun i => s.contains i))).sum

theorem chainSaturates (rs : List Row) (ps ss : List Nat) :
    mass rs (ps ++ ss) ps = cap rs ps := by
  unfold mass cap
  simp only [prefixExact]

theorem greedySupported (v : Nat → Bool) (xs : List Nat) (i : Nat)
    (h : choose v xs = some i) : v i = true := (chooseSome v xs i h).2

theorem overlapHit (v : Nat → Bool) (a b : List Nat)
    (h : (a.filter fun i => b.contains i).any v = true) :
    a.any v = true ∧ b.any v = true := by
  obtain ⟨i, hm, hv⟩ := List.any_eq_true.mp h
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hm
  exact ⟨List.any_eq_true.mpr ⟨i, ha, hv⟩,
    List.any_eq_true.mpr ⟨i, List.contains_iff_mem.mp hb, hv⟩⟩

theorem rowSubmod (w : Rat) (hw : 0 ≤ w) (v : Nat → Bool) (a b : List Nat) :
    value w ((a ++ b).any v) + value w ((a.filter fun i => b.contains i).any v)
      ≤ value w (a.any v) + value w (b.any v) := by
  rw [List.any_append]
  cases ha : a.any v <;> cases hb : b.any v <;>
    cases hi : (a.filter fun i => b.contains i).any v <;>
    try (simp [value] <;> grind)
  all_goals have h := overlapHit v a b hi; grind

theorem capSubmod (rs : List Row) (ha : ∀ r ∈ rs, 0 ≤ r.1) (a b : List Nat) :
    cap rs (a ++ b) + cap rs (a.filter fun i => b.contains i) ≤ cap rs a + cap rs b := by
  induction rs with
  | nil => simp [cap]
  | cons r rs ih =>
    have h1 := rowSubmod r.1 (ha r List.mem_cons_self) r.2 a b
    have h2 := ih (fun x hx => ha x (List.mem_cons_of_mem r hx))
    simp only [cap, List.map_cons, List.sum_cons] at *
    grind

/-- Prefix bounds imply the ordered score bound by nonnegative slope differences. -/
theorem chainBound (xs : List (Rat × Rat × Rat))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ x.2.1 ≤ x.2.2) :
    (xs.map fun x => x.1 * x.2.1).sum ≤ (xs.map fun x => x.1 * x.2.2).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have h1 := Rat.mul_le_mul_of_nonneg_left hx.2 hx.1
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem x hr))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Finite summation by parts, including a common total mass constant. -/
def slopes (tail : Rat) : List (Rat × Rat) → List Rat
  | [] => []
  | p :: ps => (p.1 - (ps.headD (tail, 0)).1) :: slopes tail ps

def prefixes (b : Rat) : List (Rat × Rat) → List Rat
  | [] => []
  | p :: ps => (b + p.2) :: prefixes (b + p.2) ps

def dot : List Rat → List Rat → Rat
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0

theorem telescoping (xs : List (Rat × Rat)) (base offset : Rat) :
    (xs.map fun p => p.1*p.2).sum =
      base*(xs.map Prod.snd).sum + dot (slopes base xs) (prefixes offset xs)
       - ((xs.headD (base, 0)).1 - base)*offset := by
  induction xs generalizing offset with
  | nil => simp [slopes, prefixes, dot]; grind
  | cons p ps ih =>
    rcases p with ⟨x, w⟩
    simp only [List.map_cons, List.sum_cons, slopes, prefixes, dot, List.headD_cons]
    have h := ih (offset+w)
    grind

#print axioms chooseNone
#print axioms chooseSome
#print axioms chooseAppend
#print axioms prefixExact
#print axioms chainSaturates
#print axioms greedySupported
#print axioms overlapHit
#print axioms rowSubmod
#print axioms capSubmod
#print axioms chainBound
#print axioms telescoping

end Visibility
