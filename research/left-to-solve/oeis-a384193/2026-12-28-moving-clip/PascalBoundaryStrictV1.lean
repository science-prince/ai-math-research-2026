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

namespace Wider86PascalBarrier

def row (lo hi : Nat → Bool) (d x : Nat) : Bool :=
  lo (x%d) && hi (x/d)

theorem adjacent_constant (f : Nat → Bool) (a b : Nat) (Hab : a≤b)
    (H : ∀ k, a≤k → k<b → f k=f (k+1)) : f a=f b := by
  have aux : ∀ d, a+d≤b → f a=f (a+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro h
      exact (ih (by omega)).trans (H (a+d) (by omega) (by omega))
  have e : a+(b-a)=b := by omega
  exact e ▸ aux (b-a) (by omega)

theorem odd_high_shift (lo hi : Nat → Bool) {start d r : Nat}
    (D : 0<d) (odd : r%2=1) (Lo₀ : lo 0=true)
    (High : (∀ b, b%2=1 → hi b=false) ∨ (∀ b, b%2=0 → hi b=hi (b+1)))
    (Twin : ∀ x, start≤x → x<start+d*r → row lo hi d x=row lo hi d (x+d*r))
    (One : ∃ x, start≤x ∧ x<start+d*r ∧ row lo hi d x=true) :
    ∀ i, i<d*r → row lo hi d (start+(i+d)%(d*r))=row lo hi d (start+i) := by
  let E (b : Nat) : Prop :=
    ∃ x, start≤x ∧ x<start+d*r ∧ x/d=b ∧ lo (x%d)=true
  have compare : ∀ b, E b → hi b=hi (b+r) := by
    intro b eb
    rcases eb with ⟨x,hx,hx',hb,enabled⟩
    have f := Twin x hx hx'
    simpa only [row, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ D,
      enabled, Bool.true_and, hb] using f
  have interval (a b : Nat) (ea : E a) (eb : E b) :
      ∀ u, a≤u → u≤b → E u := by
    intro u au ub
    by_cases u0 : u=a
    · rwa [u0]
    by_cases u1 : u=b
    · rwa [u1]
    rcases ea with ⟨x,hx,hx',ha,_⟩
    rcases eb with ⟨y,hy,hy',hb,_⟩
    have bound0 : x<u*d := (Nat.div_lt_iff_lt_mul D).mp (by omega)
    have bound1 : u*d≤y := (Nat.le_div_iff_mul_le D).mp (by omega)
    refine ⟨u*d,by omega,by omega,Nat.mul_div_left u D,?_⟩
    have dv : d∣u*d := ⟨u, Nat.mul_comm u d⟩
    simpa only [Nat.mod_eq_zero_of_dvd dv] using Lo₀
  rcases One with ⟨x,hx,hx',hOne⟩
  have hxL : lo (x%d)=true := (Bool.and_eq_true_iff.mp hOne).1
  have hxH : hi (x/d)=true := (Bool.and_eq_true_iff.mp hOne).2
  have ex : E (x/d) := ⟨x,hx,hx',rfl,hxL⟩
  have h1 : ∀ b, E b → hi b=true := by
    rcases High with Zero|Pair
    · intro b eb
      by_cases parity : x/d%2=1
      · exact False.elim (by rw [Zero _ parity] at hxH; contradiction)
      · exact False.elim (by
          rw [compare _ ex, Zero _ (by omega)] at hxH
          contradiction)
    · have eq (a b : Nat) (U : a≤b) (ea : E a) (eb : E b) : hi a=hi b := by
        apply adjacent_constant _ _ _ U
        intro j hj hj'
        by_cases par : j%2=0
        · exact Pair j par
        · rw [compare j (interval a b ea eb j hj (by omega)),
            compare (j+1) (interval a b ea eb (j+1) (by omega) (by omega))]
          rw [show j+1+r=(j+r)+1 by omega]
          exact Pair (j+r) (by omega)
      intro b eb
      by_cases order : b≤x/d
      · rw [eq _ _ order eb ex, hxH]
      · rw [←eq _ _ (by omega : x/d≤b) ex eb, hxH]
  have root (j : Nat) (hj : start≤j) (hj' : j<start+d*r) :
      row lo hi d j = lo (j%d) := by
    cases e : lo (j%d)
    · simp [row,e]
    · simp [row,e,h1 _ ⟨j,hj,hj',rfl,e⟩]
  intro i hi'
  have dvr : d∣d*r := ⟨r,rfl⟩
  have positive : 0<d*r := by omega
  have residues : (start+(i+d)%(d*r))%d=(start+i)%d := by
    rw [Nat.add_mod start, Nat.mod_mod_of_dvd _ dvr, Nat.add_mod_right, ←Nat.add_mod]
  rw [root _ (by omega) (by have := Nat.mod_lt (i+d) positive; omega),
    root _ (by omega) (by omega), residues]

def maskBit (n x : Nat) : Bool := decide ((x &&& n)=x)

theorem mask_div_pow (x n k : Nat) :
    (x &&& n)/2^k=(x/2^k)&&&(n/2^k) :=
  Nat.bitwise_div_two_pow

theorem mask_split (n x k : Nat) : maskBit n x =
    row (maskBit (n%2^k)) (maskBit (n/2^k)) (2^k) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [row, maskBit, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(Nat.and_mod_two_pow (a:=x) (b:=n) (n:=k)).symm.trans (congrArg (·%2^k) h),
      (mask_div_pow x n k).symm.trans (congrArg (·/2^k) h)⟩
  · rintro ⟨M,V⟩
    have t := Nat.div_add_mod (x&&&n) (2^k)
    rw [Nat.and_mod_two_pow, mask_div_pow, M,V] at t
    exact t.symm.trans (Nat.div_add_mod x (2^k))

theorem mask_zero (m : Nat) : maskBit m 0=true := by
  simp [maskBit]

theorem mask_odd_shape (m : Nat) :
    (∀ b, b%2=1 → maskBit m b=false) ∨
    (∀ b, b%2=0 → maskBit m b=maskBit m (b+1)) := by
  by_cases h : m%2=0
  · left
    intro b hb
    rw [mask_split m b 1]
    simp only [Nat.pow_one, row, h,hb]
    change (maskBit 0 1 && _) = false
    rfl
  · right
    intro b hb
    rw [mask_split m b 1, mask_split m (b+1) 1]
    have hm : m%2=1 := by omega
    have hm' : (b+1)%2=1 := by omega
    have div : (b+1)/2=b/2 := by omega
    simp only [Nat.pow_one, row, hm,hb,hm',div]
    rfl

theorem dyadic_split_nat (p : Nat) (P : 0<p) :
    ∃ k r : Nat, p=2^k*r ∧ r%2=1 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases h : p%2=1
    · exact ⟨0,p,by simp,h⟩
    · have even : p=2*(p/2) := by omega
      have positive : 0<p/2 := by omega
      obtain ⟨k,r,eq,o⟩ := ih (p/2) (by omega) positive
      refine ⟨k+1,r,?_,o⟩
      calc
        p=2*(p/2) := even
        _=2*(2^k*r) := by rw [eq]
        _=2^(k+1)*r := by rw [Nat.pow_succ]; simp [Nat.mul_comm,Nat.mul_left_comm]

theorem mask_primitive_square (n start P : Nat) (positive : 0<P)
    (Twin : ∀ x, start≤x → x<start+P → maskBit n x=maskBit n (x+P))
    (One : ∃ x, start≤x ∧ x<start+P ∧ maskBit n x=true)
    (Primitive : ∀ s, 0<s → s<P → ∃ i, i<P ∧
      maskBit n (start+(i+s)%P) ≠ maskBit n (start+i)) :
    ∃ k : Nat, P=2^k := by
  obtain ⟨k,r,eq,odd⟩ := dyadic_split_nat P positive
  have d : 0<(2:Nat)^k := Nat.pow_pos (by decide)
  by_cases S : r=1
  · exact ⟨k,by simpa [S] using eq⟩
  · have bigger : 1<r := by omega
    have lt : 2^k<P := by
      rw [eq]
      simpa using (Nat.mul_lt_mul_of_pos_left bigger d)
    obtain ⟨i,hi,hne⟩ := Primitive (2^k) d lt
    have tt : ∀ x, start≤x → x<start+2^k*r →
        row (maskBit (n%2^k)) (maskBit (n/2^k)) (2^k) x =
        row (maskBit (n%2^k)) (maskBit (n/2^k)) (2^k) (x+2^k*r) := by
      intro x x1 x2
      rw [←mask_split, ←mask_split, ←eq]
      exact Twin x x1 (eq ▸ x2)
    have nn : ∃ x, start≤x ∧ x<start+2^k*r ∧
        row (maskBit (n%2^k)) (maskBit (n/2^k)) (2^k) x=true := by
      simpa only [←mask_split, ←eq] using One
    have hm := odd_high_shift _ _ d odd (mask_zero _) (mask_odd_shape _) tt nn i (eq ▸ hi)
    rw [←mask_split, ←mask_split, ←eq] at hm
    exact (hne hm).elim

#print axioms Wider86PascalBarrier.odd_high_shift
#print axioms Wider86PascalBarrier.mask_split
#print axioms Wider86PascalBarrier.mask_odd_shape
#print axioms Wider86PascalBarrier.dyadic_split_nat
#print axioms Wider86PascalBarrier.mask_primitive_square
end Wider86PascalBarrier

namespace Wider86PascalOnBoundary
open Wider86AffineTrace Wider86CanonicalCore Wider86PascalBarrier

private theorem bx0 (a b : Bool) : exactlyOne a b false = Bool.xor a b := by
  cases a <;> cases b <;> rfl

private theorem bx1 (a b : Bool) : exactlyOne false a b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

private theorem bx2 (a b : Bool) : exactlyOne a false b = Bool.xor a b := by
  cases a <;> cases b <;> rfl

private theorem negP (n : Nat) (p q : Int) (H : p<0) : movB n p q=false := by
  rw [B_formula, A_negative n p q (Or.inl H),
    A_negative n (p-1) (q-1) (Or.inl (by omega)), A_negative n p (q-1) (Or.inl H)]
  rfl

private theorem negQ (n : Nat) (p q : Int) (H : q<0) : movB n p q=false := by
  rw [B_formula, A_negative n p q (Or.inr H),
    A_negative n (p-1) (q-1) (Or.inr (by omega)), A_negative n p (q-1) (Or.inr (by omega))]
  rfl

theorem left_pascal (n : Nat) (q : Int) :
    movA (n+1) 0 q = Bool.xor (movA n 0 q) (movA n 0 (q-1)) := by
  rw [A_formula_B, A_negative n (0-1) (q-1) (Or.inl (by omega)),
    negP n (0-1) (q-1) (by omega), negP n (0-1) q (by omega), B_formula,
    A_negative n (0-1) (q-1) (Or.inl (by omega)), bx2]
  cases movA n 0 q <;> cases movA n 0 (q-1) <;> rfl

theorem right_pascal (n : Nat) (p : Int) :
    movA (n+1) p 0 = Bool.xor (movA n p 0) (movA n (p-1) 0) := by
  rw [A_formula_B, A_negative n (p-1) (0-1) (Or.inr (by omega)),
    negQ n (p-1) (0-1) (by omega), B_formula n p 0, B_formula n (p-1) 0,
    A_negative n (p-1) (0-1) (Or.inr (by omega)),
    A_negative n p (0-1) (Or.inr (by omega)),
    A_negative n (p-1-1) (0-1) (Or.inr (by omega))]
  cases movA n p 0 <;> cases movA n (p-1) 0 <;> rfl

theorem boundaries_agree (n : Nat) (s : Int) :
    movA n s 0=movA n 0 s := by
  induction n generalizing s with
  | zero =>
    by_cases J : s=0
    · subst s; rfl
    · have K : -s ≠ 0 := by omega
      simp [movA, upLayer, J,K]
  | succ n ih => rw [right_pascal,left_pascal,ih,ih]

private theorem advance_two (n : Nat) (q : Int) :
    movA (n+2) 0 q = Bool.xor (movA n 0 q) (movA n 0 (q-2)) := by
  rw [left_pascal, left_pascal, left_pascal, show q-1-1=q-2 by omega]
  cases movA n 0 q <;> cases movA n 0 (q-1) <;> cases movA n 0 (q-2) <;> rfl

theorem boundary_even_halving (n : Nat) (q : Int) :
    movA (2*n) 0 (2*q) = movA n 0 q ∧ movA (2*n) 0 (2*q+1)=false := by
  induction n generalizing q with
  | zero =>
    have K' : -(2*q+1) ≠ 0 := by omega
    by_cases J : q=0
    · subst q
      decide
    · have L : -q≠0 := by omega
      have L' : -(2*q)≠0 := by omega
      simp [movA, upLayer,K']
      rw [beq_false_of_ne L, beq_false_of_ne L']
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    constructor
    · rw [advance_two, show 2*q-2=2*(q-1) by omega, (ih q).1,(ih (q-1)).1,left_pascal]
    · rw [advance_two, show 2*q+1-2=2*(q-1)+1 by omega,(ih q).2,(ih (q-1)).2]
      rfl

theorem boundary_odd_halving (n : Nat) (q : Int) :
    movA (2*n+1) 0 (2*q) = movA n 0 q ∧ movA (2*n+1) 0 (2*q+1)=movA n 0 q := by
  constructor
  · rw [left_pascal, show 2*q-1=2*(q-1)+1 by omega,
      (boundary_even_halving n q).1,(boundary_even_halving n (q-1)).2]
    cases movA n 0 q <;> rfl
  · rw [left_pascal, show 2*q+1-1=2*q by omega,
      (boundary_even_halving n q).2,(boundary_even_halving n q).1]
    cases movA n 0 q <;> rfl

theorem boundary_mask (n q : Nat) : movA n 0 (q:Int) = maskBit n q := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases Z : n=0
    · subst n
      by_cases T : q=0
      · subst q
        rfl
      · have ne : -(q:Int) ≠ 0 := by omega
        simp [movA,upLayer,maskBit,ne,Ne.symm T]
    · let m := n/2
      let x := q/2
      have G := ih m (by dsimp [m]; omega) x
      have split : maskBit n q = (maskBit (n%2) (q%2) && maskBit m x) := by
        rw [mask_split n q 1]
        rfl
      rw [split]
      by_cases en : n%2=0
      · have R : n=2*m := by dsimp [m]; omega
        by_cases Q : q%2=0
        · have C : (q:Int)=2*(x:Int) := by dsimp [x]; omega
          rw [en,Q,R,C,(boundary_even_halving m x).1,G]
          rfl
        · have Q' : q%2=1 := by omega
          have C : (q:Int)=2*(x:Int)+1 := by dsimp [x]; omega
          rw [en,Q',R,C,(boundary_even_halving m x).2]
          rfl
      · have en' : n%2=1 := by omega
        have R : n=2*m+1 := by dsimp [m]; omega
        by_cases Q : q%2=0
        · have C : (q:Int)=2*(x:Int) := by dsimp [x]; omega
          rw [en',Q,R,C,(boundary_odd_halving m x).1,G]
          rfl
        · have Q' : q%2=1 := by omega
          have C : (q:Int)=2*(x:Int)+1 := by dsimp [x]; omega
          rw [en',Q',R,C,(boundary_odd_halving m x).2,G]
          rfl

theorem left_boundary_primitive (n start P : Nat) (H : 0<P)
    (Twin : ∀ x, start≤x → x<start+P → movA n 0 (x:Int)=movA n 0 ((x+P:Nat):Int))
    (One : ∃ x : Nat, start≤x ∧ x<start+P ∧ movA n 0 (x:Int)=true)
    (Least : ∀ s, 0<s → s<P → ∃ i, i<P ∧
      movA n 0 ((start+(i+s)%P:Nat):Int) ≠ movA n 0 ((start+i:Nat):Int)) :
    ∃ k : Nat, P=2^k := by
  simp only [boundary_mask] at Twin One Least
  exact mask_primitive_square n start P H Twin One Least

#print axioms Wider86PascalOnBoundary.left_pascal
#print axioms Wider86PascalOnBoundary.boundaries_agree
#print axioms Wider86PascalOnBoundary.boundary_even_halving
#print axioms Wider86PascalOnBoundary.boundary_odd_halving
#print axioms Wider86PascalOnBoundary.boundary_mask
#print axioms Wider86PascalOnBoundary.left_boundary_primitive

/-- This also counts the constant-zero word, whose least period is one. -/
theorem left_boundary_dyadic (n start P : Nat) (H : 0<P)
    (Twin : ∀ x, start≤x → x<start+P → movA n 0 (x:Int)=movA n 0 ((x+P:Nat):Int))
    (Least : ∀ s, 0<s → s<P → ∃ i, i<P ∧
      movA n 0 ((start+(i+s)%P:Nat):Int) ≠ movA n 0 ((start+i:Nat):Int)) :
    ∃ k : Nat, P=2^k := by
  by_cases One : ∃ x : Nat, start≤x ∧ x<start+P ∧ movA n 0 (x:Int)=true
  · exact left_boundary_primitive n start P H Twin One Least
  · have zero (x : Nat) (lo : start≤x) (hi : x<start+P) : movA n 0 (x:Int)=false := by
      cases B : movA n 0 (x:Int)
      · rfl
      · exact (One ⟨x,lo,hi,B⟩).elim
    have S : P=1 := by
      by_cases W : P=1
      · exact W
      · obtain ⟨i, I, N⟩ := Least 1 (by decide) (by omega)
        have J : (i+1)%P < P := Nat.mod_lt _ H
        exact (N ((zero _ (by omega) (by omega)).trans (zero _ (by omega) (by omega)).symm)).elim
    exact ⟨0,S⟩

theorem right_boundary_dyadic (n start P : Nat) (H : 0<P)
    (Twin : ∀ x, start≤x → x<start+P → movA n (x:Int) 0=movA n ((x+P:Nat):Int) 0)
    (Least : ∀ s, 0<s → s<P → ∃ i, i<P ∧
      movA n ((start+(i+s)%P:Nat):Int) 0 ≠ movA n ((start+i:Nat):Int) 0) :
    ∃ k : Nat, P=2^k := by
  simp only [boundaries_agree] at Twin Least
  exact left_boundary_dyadic n start P H Twin Least

theorem dyadic_not_multiple_12288 (P : Nat) (D : ∃ k : Nat, P=2^k) : ¬12288 ∣ P := by
  have aux (k : Nat) : 2^k % 3 = 1 ∨ 2^k % 3 = 2 := by
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      rcases ih with h|h <;> rw [Nat.pow_succ, Nat.mul_mod, h] <;> decide
  rcases D with ⟨k,rfl⟩
  intro mul
  have rem : 2^k % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 3∣12288 by decide) mul)
  rcases aux k with h|h <;> omega

#print axioms Wider86PascalOnBoundary.left_boundary_dyadic
#print axioms Wider86PascalOnBoundary.right_boundary_dyadic
#print axioms Wider86PascalOnBoundary.dyadic_not_multiple_12288
end Wider86PascalOnBoundary
