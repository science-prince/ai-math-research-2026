import Lean

namespace Wider86AffineTrace

structure Aff where
  slope : Bool
  offset : Bool
  deriving DecidableEq, Repr

def Aff.val (f : Aff) (x : Bool) : Bool :=
  Bool.xor (f.slope && x) f.offset

def Aff.unit : Aff := ⟨true, false⟩

def Aff.after (f g : Aff) : Aff :=
  ⟨f.slope && g.slope, Bool.xor f.offset (f.slope && g.offset)⟩

theorem val_unit (x : Bool) : (Aff.unit).val x = x := by
  cases x <;> rfl

theorem val_after (f g : Aff) (x : Bool) :
    (f.after g).val x = f.val (g.val x) := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> rfl

theorem unit_after (f : Aff) : Aff.unit.after f = f := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem after_unit (f : Aff) : f.after Aff.unit = f := by
  rcases f with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem after_assoc (f g h : Aff) :
    (f.after g).after h = f.after (g.after h) := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  rcases h with ⟨e,j⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases j <;> rfl

def Aff.fromPair (zero one : Bool) : Aff := ⟨Bool.xor zero one, zero⟩

theorem val_fromPair (f : Bool → Bool) (x : Bool) :
    (Aff.fromPair (f false) (f true)).val x = f x := by
  cases x <;> simp [Aff.fromPair, Aff.val]
  cases f false <;> cases f true <;> rfl

def exactlyOne (a b c : Bool) : Bool :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) == (1 : Nat)

theorem exactlyOne_gate (a b c : Bool) :
    exactlyOne a b c = Bool.xor (Bool.xor (Bool.xor a b) c) (a && b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

def localMap (lo prev n nw : Bool) (x : Bool) : Bool :=
  Bool.xor lo (exactlyOne n (exactlyOne x lo prev) nw)

def ruleAff (lo prev n nw : Bool) : Aff :=
  Aff.fromPair (localMap lo prev n nw false) (localMap lo prev n nw true)

theorem val_ruleAff (lo prev n nw x : Bool) :
    (ruleAff lo prev n nw).val x = localMap lo prev n nw x :=
  val_fromPair (localMap lo prev n nw) x

-- Newest update first. Left padding by identities is outside the physical time domain.
def block (g : Int → Aff) (last : Int) : Nat → Aff
  | 0 => Aff.unit
  | m+1 => (g last).after (block g (last-1) m)

theorem block_add (g : Int → Aff) (last : Int) (m n : Nat) :
    block g last (m+n) = (block g last m).after (block g (last-(m : Int)) n) := by
  induction m generalizing last with
  | zero => simp [block, unit_after]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [block]
    rw [ih (last-1), after_assoc]
    rw [show last-1-(m:Int) = last-(Nat.succ m : Nat) by omega]

def doubling (g : Int → Aff) : Nat → Int → Aff
  | 0, last => g last
  | k+1, last => (doubling g k last).after (doubling g k (last-(2^k : Nat)))

theorem doubling_block (g : Int → Aff) (k : Nat) (last : Int) :
    doubling g k last = block g last (2^k) := by
  induction k generalizing last with
  | zero => simp [doubling, block, after_unit]
  | succ k ih =>
    simp only [doubling, ih]
    rw [Nat.pow_succ, Nat.mul_two, block_add]

def leftPad (g : Nat → Aff) (t : Int) : Aff :=
  if t < 0 then Aff.unit else g t.toNat

theorem block_neg (g : Nat → Aff) (t : Int) (h : t < 0) (m : Nat) :
    block (leftPad g) t m = Aff.unit := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    simp only [block, leftPad, if_pos h, unit_after]
    exact ih (t-1) (by omega)

def orbit (g : Nat → Aff) (initial : Bool) : Nat → Bool
  | 0 => initial
  | t+1 => (g t).val (orbit g initial t)

theorem padded_block_orbit (g : Nat → Aff) (initial : Bool) (t extra : Nat) :
    (block (leftPad g) ((t : Int)-1) (t+extra)).val initial = orbit g initial t := by
  induction t with
  | zero =>
    rw [show ((0 : Nat) : Int)-1 = -1 by decide,
      show 0+extra = extra by omega, block_neg g (-1) (by decide), val_unit, orbit]
  | succ t ih =>
    rw [show t+1+extra = (t+extra)+1 by omega]
    simp only [block, orbit, val_after]
    have e₀ : (↑(t+1) : Int)-1 = (t:Int) := by omega
    rw [e₀, ih]
    simp [leftPad, show ¬(t:Int)<0 by omega]

theorem doubled_trace (g : Nat → Aff) (initial : Bool) {t k : Nat}
    (H : t ≤ 2^k) :
    (doubling (leftPad g) k ((t : Int)-1)).val initial = orbit g initial t := by
  rw [doubling_block, show 2^k = t+(2^k-t) by omega, padded_block_orbit]

theorem deterministic_cycle {α : Type} (step : α → α) (s : Nat → α)
    (Hstep : ∀ t, s (t+1) = step (s t)) {first period : Nat}
    (H : s (first+period) = s first) : ∀ t ≥ first, s (t+period) = s t := by
  intro t ge
  have sum : t = first+(t-first) := by omega
  have advance (n : Nat) : s (first+n+period) = s (first+n) := by
    induction n with
    | zero => simpa using H
    | succ n ih =>
      rw [show first+(n+1)+period = ((first+n)+period)+1 by omega,
        show first+(n+1) = (first+n)+1 by omega, Hstep, Hstep, ih]
  exact sum ▸ advance (t-first)

#print axioms Wider86AffineTrace.val_after
#print axioms Wider86AffineTrace.val_ruleAff
#print axioms Wider86AffineTrace.exactlyOne_gate
#print axioms Wider86AffineTrace.block_add
#print axioms Wider86AffineTrace.doubling_block
#print axioms Wider86AffineTrace.padded_block_orbit
#print axioms Wider86AffineTrace.doubled_trace
#print axioms Wider86AffineTrace.deterministic_cycle

end Wider86AffineTrace

namespace Wider86CanonicalCore
open Wider86AffineTrace

-- Imported definitions modeled verbatim from OMA catalog blob 8762e025f13b8472e8f657191216d2a5b5617908,
-- except namespace and import. The statements below do not assume the open main theorem.
inductive Orientation where
  | up | down
  deriving DecidableEq

private def bit (b : Bool) : Nat := if b then 1 else 0

def rule210 (self a b c : Bool) : Bool :=
  if bit a + bit b + bit c = 1 then !self else self

def cell : Nat → Orientation → Int → Int → Bool
  | 0, .up, x, y => (x == 0) && (y == 0)
  | 0, .down, _, _ => false
  | t + 1, .up, x, y =>
    rule210 (cell t .up x y) (cell t .down x y)
      (cell t .down (x - 1) y) (cell t .down x (y - 1))
  | t + 1, .down, x, y =>
    rule210 (cell t .down x y) (cell t .up x y)
      (cell t .up (x + 1) y) (cell t .up x (y + 1))

def sliceBit (t i : Nat) : Bool :=
  cell t (if i % 2 = 0 then .up else .down) (Int.ofNat (i / 2)) 0

def incident (u : Int → Int → Bool) (x y : Int) : Bool :=
  exactlyOne (u x y) (u (x+1) y) (u x (y+1))

def upLayer : Nat → Int → Int → Bool
  | 0, x, y => (x==0) && (y==0)
  | n+1, x, y =>
    Bool.xor (upLayer n x y)
      (exactlyOne (incident (upLayer n) x y)
        (incident (upLayer n) (x-1) y) (incident (upLayer n) x (y-1)))

theorem rule_xor (s a b c : Bool) :
    rule210 s a b c = Bool.xor s (exactlyOne a b c) := by
  cases s <;> cases a <;> cases b <;> cases c <;> rfl

theorem even_to_odd (n : Nat)
    (H : ∀ x y, cell (2*n) .up x y = upLayer n x y)
    (Z : ∀ x y, cell (2*n) .down x y = false) :
    (∀ x y, cell (2*n+1) .up x y = upLayer n x y) ∧
    (∀ x y, cell (2*n+1) .down x y = incident (upLayer n) x y) := by
  constructor
  · intro x y
    rw [cell, H, Z, Z, Z, rule_xor]
    cases upLayer n x y <;> rfl
  · intro x y
    rw [cell, Z, H, H, H, rule_xor]
    change Bool.xor false (incident (upLayer n) x y) = incident (upLayer n) x y
    cases incident (upLayer n) x y <;> rfl

theorem even_exact (n : Nat) :
    (∀ x y, cell (2*n) .up x y = upLayer n x y) ∧
    (∀ x y, cell (2*n) .down x y = false) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have ho := even_to_odd n ih.1 ih.2
    rw [show 2*(n+1)=2*n+1+1 by omega]
    constructor
    · intro x y
      rw [cell, ho.1, ho.2, ho.2, ho.2, rule_xor]
      rfl
    · intro x y
      rw [cell, ho.2, ho.1, ho.1, ho.1, rule_xor]
      change Bool.xor (incident (upLayer n) x y) (incident (upLayer n) x y) = false
      cases incident (upLayer n) x y <;> rfl

theorem odd_exact (n : Nat) :
    (∀ x y, cell (2*n+1) .up x y = upLayer n x y) ∧
    (∀ x y, cell (2*n+1) .down x y = incident (upLayer n) x y) :=
  even_to_odd n (even_exact n).1 (even_exact n).2

theorem up_outside (n : Nat) (x y : Int)
    (h : (n:Int)<x ∨ (n:Int)<x+y) : upLayer n x y = false := by
  induction n generalizing x y with
  | zero =>
    simp only [upLayer]
    cases e : x==0
    · rfl
    · cases f : y==0
      · rfl
      · have ex : x=0 := eq_of_beq e
        have ey : y=0 := eq_of_beq f
        omega
  | succ n ih =>
    have h0 : upLayer n x y = false := ih x y (by omega)
    have h1 : upLayer n (x+1) y = false := ih (x+1) y (by omega)
    have h2 : upLayer n x (y+1) = false := ih x (y+1) (by omega)
    have h3 : upLayer n (x-1) y = false := ih (x-1) y (by omega)
    have h4 : upLayer n (x-1) (y+1) = false := ih (x-1) (y+1) (by omega)
    have h5 : upLayer n x (y-1) = false := ih x (y-1) (by omega)
    have h6 : upLayer n (x+1) (y-1) = false := ih (x+1) (y-1) (by omega)
    simp only [upLayer, incident, show x-1+1=x by omega, show y-1+1=y by omega,
      h0,h1,h2,h3,h4,h5,h6]
    rfl

def movA (n : Nat) (p q : Int) : Bool :=
  upLayer n ((n:Int)-p) (p-q)

def movB (n : Nat) (p q : Int) : Bool :=
  incident (upLayer n) ((n:Int)-p) (p-q)

theorem A_negative (n : Nat) (p q : Int) (H : p<0 ∨ q<0) :
    movA n p q = false := up_outside n _ _ (by omega)

theorem B_formula (n : Nat) (p q : Int) :
    movB n p q =
      exactlyOne (movA n p q) (movA n (p-1) (q-1)) (movA n p (q-1)) := by
  simp only [movB, incident, movA]
  rw [show ((n:Int)-(p-1)) = (n:Int)-p+1 by omega,
    show p-1-(q-1)=p-q by omega, show p-(q-1)=p-q+1 by omega]

theorem A_formula_B (n : Nat) (p q : Int) :
    movA (n+1) p q = Bool.xor (movA n (p-1) (q-1))
      (exactlyOne (movB n (p-1) (q-1)) (movB n p q) (movB n (p-1) q)) := by
  simp only [movA, upLayer, movB]
  rw [show (↑(n+1) : Int)-p=(n:Int)-(p-1) by omega,
    show (n:Int)-(p-1)-1=(n:Int)-p by omega,
    show p-1-(q-1)=p-q by omega,
    show p-q-1=p-1-q by omega]

theorem A_formula_affine (n : Nat) (p q : Int) :
    movA (n+1) p q =
      (ruleAff (movA n (p-1) (q-1)) (movA n p (q-1))
        (movB n (p-1) (q-1)) (movB n (p-1) q)).val (movA n p q) := by
  rw [A_formula_B, val_ruleAff, localMap, ←B_formula]

def ClipEq (P Q : Int) (m n : Nat) : Prop :=
  ∀ p q : Int, 0≤p → p≤P → 0≤q → q≤Q → movA m p q = movA n p q

theorem clip_next {P Q : Int} {m n : Nat} (H : ClipEq P Q m n) :
    ClipEq P Q (m+1) (n+1) := by
  have Ha (p q : Int) (hp : p≤P) (hq : q≤Q) : movA m p q = movA n p q := by
    by_cases h : p<0 ∨ q<0
    · rw [A_negative m _ _ h, A_negative n _ _ h]
    · exact H p q (by omega) hp (by omega) hq
  have Hb (p q : Int) (hp : p≤P) (hq : q≤Q) : movB m p q = movB n p q := by
    rw [B_formula, B_formula, Ha p q hp hq, Ha (p-1) (q-1) (by omega) (by omega),
      Ha p (q-1) hp (by omega)]
  intro p q _ hp _ hq
  rw [A_formula_B, A_formula_B, Ha (p-1) (q-1) (by omega) (by omega),
    Hb (p-1) (q-1) (by omega) (by omega), Hb p q hp hq,
    Hb (p-1) q (by omega) hq]

theorem clip_cycle {P Q : Int} {first period : Nat}
    (H : ClipEq P Q (first+period) first) :
    ∀ t ≥ first, ClipEq P Q (t+period) t := by
  intro t ge
  have more (d : Nat) : ClipEq P Q (first+d+period) (first+d) := by
    induction d with
    | zero => simpa using H
    | succ d ih =>
      rw [show first+(d+1)+period = (first+d+period)+1 by omega,
        show first+(d+1) = (first+d)+1 by omega]
      exact clip_next ih
  have sum : t=first+(t-first) := by omega
  exact sum ▸ more (t-first)

theorem diagonal_even (n p : Nat) (H : p≤n) :
    movA n p p = sliceBit (2*n) (2*(n-p)) := by
  unfold movA sliceBit
  rw [show (p:Int)-(p:Int)=0 by omega,
    show (2*(n-p))%2=0 by omega,
    show 2*(n-p)/2=n-p by omega,
    show (Int.ofNat (n-p))=(n:Int)-(p:Int) by rw [Int.ofNat_eq_natCast]; omega]
  exact ((even_exact n).1 _ _).symm

#print axioms Wider86CanonicalCore.even_exact
#print axioms Wider86CanonicalCore.odd_exact
#print axioms Wider86CanonicalCore.A_negative
#print axioms Wider86CanonicalCore.A_formula_affine
#print axioms Wider86CanonicalCore.clip_next
#print axioms Wider86CanonicalCore.clip_cycle
#print axioms Wider86CanonicalCore.diagonal_even

def stepsAt (p q : Int) (n : Nat) : Aff :=
  ruleAff (movA n (p-1) (q-1)) (movA n p (q-1))
    (movB n (p-1) (q-1)) (movB n (p-1) q)

theorem moving_orbit (p q : Int) (t : Nat) :
    movA t p q = orbit (stepsAt p q) (movA 0 p q) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [A_formula_affine, orbit, ih]
    rfl

theorem moving_doubling (p q : Int) {t k : Nat} (H : t ≤ 2^k) :
    (doubling (leftPad (stepsAt p q)) k ((t:Int)-1)).val (movA 0 p q) = movA t p q := by
  exact (doubled_trace _ _ H).trans (moving_orbit p q t).symm

theorem moving_suffix_even {P Q : Int} {first period : Nat}
    (H : ClipEq P Q (first+period) first) {n p : Nat}
    (hn : first≤n) (hp : p≤n) (hpP : (p:Int)≤P) (hpQ : (p:Int)≤Q) :
    sliceBit (2*(n+period)) (2*(n+period-p)) = sliceBit (2*n) (2*(n-p)) := by
  rw [←diagonal_even (n+period) p (by omega), ←diagonal_even n p hp]
  exact clip_cycle H n hn p p (by omega) hpP (by omega) hpQ

#print axioms Wider86CanonicalCore.moving_doubling
#print axioms Wider86CanonicalCore.moving_suffix_even

end Wider86CanonicalCore
