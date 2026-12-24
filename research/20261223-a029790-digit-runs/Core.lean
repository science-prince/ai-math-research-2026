import Lean

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace DecimalPowerRuns

/-- Digits are indexed from zero, beginning at the units place. -/
def digit (n i : Nat) : Nat := n / 10^i % 10

def hasDigit (n d : Nat) : Prop :=
  ∃ i : Nat, 10^i ≤ n ∧ digit n i = d

def admissible (n : Nat) : Prop :=
  0 < n ∧ ∀ d : Nat, hasDigit n d → ¬hasDigit (n^2) d ∧ ¬hasDigit (n^3) d

def useSquare (d : Nat) : Bool :=
  d == 0 || d == 2 || d == 4 || d == 5 || d == 7 || d == 8

def exponent (d : Nat) : Nat := if useSquare d then 2 else 3

def width : Nat → Nat
  | 0 => 1 | 1 => 31 | 2 => 10 | 3 => 3 | 4 => 10
  | 5 => 10 | 6 => 3 | 7 => 10 | 8 => 10 | _ => 1

def modulus : Nat → Int
  | 0 => 81
  | 3 | 6 => 243
  | 9 => 729
  | _ => 9

def offset (d : Nat) : Int :=
  if useSquare d then -(d : Int)^2 else (d : Int)^3

def lowCarry (d : Nat) : Int :=
  if useSquare d then -81 else -(9 - (d : Int))^3

def highCarry (d : Nat) : Int :=
  if useSquare d then 81 else 729 + (d : Int)^3

def multiplier (d : Nat) : Int :=
  if useSquare d then ((10 : Int)^18 - 1) / 81 else ((10 : Int)^81 - 1) / 729

def block (d : Nat) (p : Int) : Nat :=
  ((p * multiplier d) % (10 : Int)^width d).toNat

def scan (d : Nat) (b : Nat) : Prop :=
  ∃ i : Fin (width d), digit b i.val = d

instance (d b : Nat) : Decidable (scan d b) := by
  unfold scan
  infer_instance

/-- The complete signed high-carry table. The finite range is deliberately
larger than any one alphabet case. The checks reduce in the kernel. -/
theorem carryTable :
  ∀ d : Fin 10, ∀ k : Fin 243,
    let p := offset d.val + modulus d.val*((k.val : Int) - 81)
    lowCarry d.val < p → p < highCarry d.val →
    (p - offset d.val) % modulus d.val = 0 →
    scan d.val (block d.val p) := by
  decide +kernel

theorem certifiedCarry (d : Nat) (p : Int) (hd : d < 10)
    (lo : lowCarry d < p) (hi : p < highCarry d)
    (modulo : modulus d ∣ p - offset d) :
    ∃ i < width d, digit (block d p) i = d := by
  have range : ∀ z : Fin 10, 0 < modulus z.val ∧
      offset z.val - modulus z.val*81 ≤ lowCarry z.val ∧
      highCarry z.val ≤ offset z.val + modulus z.val*162 := by decide
  have valid := range ⟨d, hd⟩
  change 0 < modulus d ∧ offset d - modulus d*81 ≤ lowCarry d ∧
      highCarry d ≤ offset d + modulus d*162 at valid
  obtain ⟨positive, left, right⟩ := valid
  have mc := Int.emod_eq_zero_of_dvd modulo
  obtain ⟨q, eqn⟩ := modulo
  have lo' : modulus d * (-81) < modulus d*q := by
    have id : modulus d*(-81) = -(modulus d*81) := by grind
    rw [id]
    omega
  have hi' : modulus d*q < modulus d*162 := by omega
  have q0 := Int.lt_of_mul_lt_mul_left lo' (Int.le_of_lt positive)
  have q1 := Int.lt_of_mul_lt_mul_left hi' (Int.le_of_lt positive)
  have a : 0 ≤ q + 81 := by omega
  have b : (q+81).toNat < 243 := by omega
  let z : Fin 243 := ⟨(q+81).toNat,b⟩
  have ze : offset d + modulus d*((z.val : Int)-81) = p := by
    dsimp [z]
    rw [Int.toNat_of_nonneg a,show q+81-81=q by omega]
    omega
  have h := carryTable ⟨d, hd⟩ z
  change lowCarry d < offset d + modulus d*((z.val : Int)-81) → _ at h
  dsimp only at h
  rw [ze] at h
  obtain ⟨i, t⟩ := h lo hi mc
  exact ⟨i.val,i.isLt,t⟩

theorem positiveWidth (d : Nat) (hd : d < 10) : 0 < width d :=
  (by decide : ∀ f : Fin 10, 0 < width f.val) ⟨d,hd⟩

theorem expRange (d : Nat) : exponent d = 2 ∨ exponent d = 3 := by
  unfold exponent
  split <;> simp

theorem mulInverse (d : Nat) (hd : d < 10) :
    (((10 : Int)^width d) ∣ (9 : Int)^exponent d * multiplier d + 1) :=
  (by decide : ∀ f : Fin 10, (10 : Int)^width f.val ∣ (9 : Int)^exponent f.val * multiplier f.val + 1)
    ⟨d,hd⟩

theorem modulusFacts (d : Nat) (hd : d < 10) :
    modulus d ∣ (729 : Int) ∧
    (if useSquare d then
        (d ≤ 8 ∧ modulus d ∣ (81 : Int) ∧ modulus d ∣ 18 * (d : Int))
     else
        (modulus d ∣ 243 * (d : Int) ∧ modulus d ∣ 27 * (d : Int)^2)) :=
  (by decide : ∀ f : Fin 10, modulus f.val ∣ (729 : Int) ∧
    (if useSquare f.val then
        (f.val ≤ 8 ∧ modulus f.val ∣ (81 : Int) ∧ modulus f.val ∣ 18 * (f.val : Int))
     else
        (modulus f.val ∣ 243 * (f.val : Int) ∧ modulus f.val ∣ 27 * (f.val : Int)^2)))
    ⟨d,hd⟩

theorem unitCancel (x : Int) (k : Nat) (m : Int) (hm : m ∣ 729)
    (hx : m ∣ (10 : Int)^k * x) : m ∣ x := by
  have aux : ∀ k : Nat, m ∣ (730 : Int)^k - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.pow_succ]
      have eqn : (730 : Int)^n * 730 - 1 = ((730 : Int)^n - 1)*730 + 729 := by grind
      rw [eqn]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) hm
  have hx' : m ∣ (730 : Int)^k * x := by
    have t := Int.dvd_mul_of_dvd_right (b := (73 : Int)^k) hx
    have e : (73 : Int)^k * ((10 : Int)^k*x) = (730 : Int)^k*x := by
      rw [← Int.mul_assoc, ← Int.mul_pow]
      rfl
    rwa [e] at t
  have u := Int.dvd_mul_of_dvd_left (c := x) (aux k)
  have ee : (730 : Int)^k*x - ((730 : Int)^k - 1)*x = x := by grind
  rw [← ee]
  exact Int.dvd_sub hx' u

theorem intSquareNonneg (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have q : 0 ≤ -a := by omega
    have z := Int.mul_nonneg q q
    have eqn : (-a)*(-a)=a*a := by grind
    rwa [eqn] at z

theorem strictCube {a b : Int} (h : a < b) : a^3 < b^3 := by
  have hpos : 0 < b-a := by omega
  have hp := Int.mul_pos hpos hpos
  have hn := intSquareNonneg (a+b)
  have br : 4*(a*a+a*b+b*b) = (b-a)*(b-a) + 3*((a+b)*(a+b)) := by grind
  have hh : 0 < a*a+a*b+b*b := by omega
  have z := Int.mul_pos hpos hh
  have e : (b-a)*(a*a+a*b+b*b) = b^3-a^3 := by grind
  rw [e] at z
  omega

theorem weakCube {a b : Int} (h : a ≤ b) : a^3 ≤ b^3 := by
  by_cases he : a=b
  · simp [he]
  · exact Int.le_of_lt (strictCube (by omega))

theorem absSquare {a b : Int} (h : -b < a) (u : a < b) : a^2 < b^2 := by
  have l : 0 < b-a := by omega
  have r : 0 < b+a := by omega
  have hs := Int.mul_pos l r
  have he : (b-a)*(b+a)=b^2-a^2 := by grind
  rw [he] at hs
  omega

/-- The low-power remainder constrains both the real size and arithmetic
progression of the signed carry. -/
theorem carryBounds (d r j : Nat) (H p : Int)
    (hd : d < 10) (hr : r < 10^j)
    (hH0 : 0 ≤ H) (hH1 : H < (10 : Int)^(j*exponent d))
    (eqn : (9 : Int)^exponent d * H =
         (9*(r : Int) - (d : Int)*(10 : Int)^j)^exponent d + (10 : Int)^(j*exponent d)*p) :
    lowCarry d < p ∧ p < highCarry d ∧ modulus d ∣ p - offset d := by
  let t : Int := (10 : Int)^j
  let A := 9*(r : Int) - (d : Int)*t
  have ht : 0<t := Int.pow_pos (by decide)
  have hr' : (r : Int) < t := by
    dsimp [t]
    exact Int.ofNat_lt.mpr hr
  have hr0 : 0 ≤ (r : Int) := by omega
  have ft := modulusFacts d hd
  have mdvd := ft.1
  cases hs : useSquare d with
  | false =>
    have fe : exponent d = 3 := by simp [exponent, hs]
    have hN : (10 : Int)^(j*3) = t^3 := by unfold t; rw [Int.pow_mul]
    rw [fe,hN] at hH1 eqn
    change 729*H = A^3+t^3*p at eqn
    have ht3 : 0<t^3 := Int.pow_pos ht
    have fl := ft.2
    rw [hs] at fl
    change modulus d ∣ 243*(d : Int) ∧ modulus d ∣ 27*(d : Int)^2 at fl
    have aLower : -(d : Int)*t ≤ A := by
      have ee : -(d : Int)*t = -((d : Int)*t) := by grind
      rw [ee]
      dsimp only [A]
      omega
    have aUpper : A < (9-(d : Int))*t := by
      dsimp only [A]
      have ee : (9-(d : Int))*t=9*t-(d : Int)*t := by grind
      omega
    have clower := weakCube aLower
    have cupper := strictCube aUpper
    have sl : (-(d : Int)*t)^3 = t^3*(-(d : Int)^3) := by grind
    have su : ((9-(d : Int))*t)^3 = t^3*(9-(d : Int))^3 := by grind
    rw [sl] at clower
    rw [su] at cupper
    have btw : t^3*(-(9-(d : Int))^3) < t^3*p ∧ t^3*p < t^3*(729+(d : Int)^3) := by
      have e1 : t^3*(-(9-(d : Int))^3) = -(t^3*(9-(d : Int))^3) := by grind
      have e2 : t^3*(729+(d : Int)^3) = 729*t^3-t^3*(-(d : Int)^3) := by grind
      rw [e1,e2]
      omega
    have coeffs : A^3 + t^3*(d : Int)^3 =
        729*(r : Int)^3 - (243*(d : Int))*((r : Int)^2*t) +
          (27*(d : Int)^2)*((r : Int)*t^2) := by dsimp only [A]; grind
    have s1 := Int.dvd_mul_of_dvd_left (c := (r : Int)^3) mdvd
    have s2 := Int.dvd_mul_of_dvd_left (c := (r : Int)^2*t) fl.1
    have s3 := Int.dvd_mul_of_dvd_left (c := (r : Int)*t^2) fl.2
    have ss := Int.dvd_add (Int.dvd_sub s1 s2) s3
    rw [← coeffs] at ss
    have uu := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := H) mdvd) ss
    have ue : 729*H-(A^3+t^3*(d : Int)^3)=t^3*(p-(d : Int)^3) := by rw [eqn]; grind
    rw [ue, ←hN] at uu
    have venc := unitCancel (p-(d : Int)^3) (j*3) (modulus d) mdvd uu
    unfold lowCarry highCarry offset
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Int.lt_of_mul_lt_mul_left btw.1 (Int.le_of_lt ht3),
      Int.lt_of_mul_lt_mul_left btw.2 (Int.le_of_lt ht3), venc⟩
  | true =>
    have fe : exponent d = 2 := by simp [exponent, hs]
    have hN : (10 : Int)^(j*2) = t^2 := by unfold t; rw [Int.pow_mul]
    rw [fe,hN] at hH1 eqn
    change 81*H = A^2+t^2*p at eqn
    have ht2 : 0<t^2 := Int.pow_pos ht
    have fl := ft.2
    rw [hs] at fl
    change d ≤ 8 ∧ modulus d ∣ (81 : Int) ∧ modulus d ∣ 18*(d : Int) at fl
    have hdn : (d : Int) ≤ 8 := by omega
    have lower : -(9*t) < A := by
      have hp := Int.mul_le_mul_of_nonneg_right hdn (Int.le_of_lt ht)
      dsimp only [A]
      omega
    have upper : A < 9*t := by
      have hm := Int.mul_nonneg (show 0≤(d : Int) by omega) (Int.le_of_lt ht)
      dsimp only [A]
      omega
    have low : 0 ≤ A^2 := by
      rw [Int.pow_succ,Int.pow_one]
      exact intSquareNonneg A
    have high := absSquare lower upper
    have h2 : (9*t)^2=81*t^2 := by grind
    rw [h2] at high
    have btw : t^2*(-81) < t^2*p ∧ t^2*p < t^2*81 := by
      have e1 : t^2*(-81) = -(81*t^2) := by grind
      have e2 : t^2*81 = 81*t^2 := by grind
      rw [e1,e2]
      omega
    have coeffs : A^2 - t^2*(d : Int)^2 =
        81*(r : Int)^2 - (18*(d : Int))*((r : Int)*t) := by dsimp only [A]; grind
    have s1 := Int.dvd_mul_of_dvd_left (c := (r : Int)^2) fl.2.1
    have s2 := Int.dvd_mul_of_dvd_left (c := (r : Int)*t) fl.2.2
    have ss := Int.dvd_sub s1 s2
    rw [← coeffs] at ss
    have uu := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := H) fl.2.1) ss
    have ue : 81*H-(A^2-t^2*(d : Int)^2)=t^2*(p+(d : Int)^2) := by rw [eqn]; grind
    rw [ue, ←hN] at uu
    have venc := unitCancel (p+(d : Int)^2) (j*2) (modulus d) mdvd uu
    unfold lowCarry highCarry offset
    simp only [hs, ↓reduceIte]
    exact ⟨Int.lt_of_mul_lt_mul_left btw.1 (Int.le_of_lt ht2),
      Int.lt_of_mul_lt_mul_left btw.2 (Int.le_of_lt ht2), by simpa using venc⟩

theorem repeatSuffix (n d j k : Nat) (h : ∀ i < k, digit n (j+i) = d) :
    9 * (↑(n % 10^(j+k)) : Int) =
    9 * (↑(n % 10^j) : Int) + (d : Int)*((10 : Int)^(j+k) - 10^j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := ih (fun i hi => h i (by omega))
    have hd := h k (by omega)
    have je : j+(k+1) = (j+k)+1 := by omega
    rw [je,Nat.pow_succ,Nat.mod_mul,show n / 10^(j+k) % 10 = d from hd]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [Int.pow_succ]
    have hten : ((10:Nat):Int)=10 := rfl
    rw [hten]
    grind

theorem shiftedDiv (n d j k : Nat) (h : ∀ i < k, digit n (j+i) = d) :
    ∃ q : Int, 9*(n : Int) =
      (9 * (↑(n % 10^j) : Int) - (d : Int)*10^j) + (10 : Int)^(j+k)*q := by
  refine ⟨(d : Int) + 9 * (↑(n / 10^(j+k)) : Int),?_⟩
  have hr := repeatSuffix n d j k h
  have hn := Nat.mod_add_div n (10^(j+k))
  have he := congrArg (fun a : Nat => (a : Int)) hn
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at he
  grind

theorem powShift (B a q : Int) (e : Nat) : B ∣ (a+B*q)^e-a^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have diff : (a+B*q)^(e+1)-a^(e+1) =
        ((a+B*q)^e-a^e)*a + B*((a+B*q)^e*q) := by
      rw [Int.pow_succ, Int.pow_succ]
      grind
    rw [diff]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) ⟨_,rfl⟩

theorem digit_mod (z w i : Nat) (hi : i < w) :
    digit (z%10^w) i = digit z i := by
  have he : w = (i+1)+(w-i-1) := by omega
  have dv : 10^(i+1) ∣ 10^w := by
    refine ⟨10^(w-i-1),?_⟩
    calc
      10^w = 10^((i+1)+(w-i-1)) := congrArg (fun p : Nat => 10^p) he
      _ = 10^(i+1)*10^(w-i-1) := Nat.pow_add _ _ _
  have m := Nat.mod_mod_of_dvd z dv
  rw [Nat.pow_succ] at m
  unfold digit
  rw [←Nat.mod_mul_right_div_self (z%10^w) (10^i) 10,
      ←Nat.mod_mul_right_div_self z (10^i) 10,m]

/-- A block of identical digits forces that same digit in one of the powers.
The lower bound makes the located digit an actual digit of the power,
not a zero read beyond its most significant digit. -/
theorem forcedPowerDigit (n d j : Nat) (hd : d<10)
    (hsize : 10^(j*exponent d + width d - 1) ≤ n)
    (run : ∀ i < j*exponent d + width d - j, digit n (j+i) = d) :
    ∃ i < width d, 10^(j*exponent d+i) ≤ n^exponent d ∧
        digit (n^exponent d) (j*exponent d+i) = d := by
  let e := exponent d
  let w := width d
  let t := j*e
  let A : Int := 9*(↑(n % 10^j) : Int) - (d : Int)*10^j
  let H : Int := ↑(n^e % 10^t)
  let V : Int := ↑(n^e / 10^t)
  let B : Int := (10 : Int)^w
  let M : Int := (10 : Int)^t
  let G : Int := (9 : Int)^e
  let J := multiplier d
  have ew := expRange d
  have hjt : j ≤ t := by
    unfold t e
    rcases ew with he | he <;> rw [he] <;> omega
  have hw : 0 < w := positiveWidth d hd
  have heq : j+(t+w-j)=t+w := by omega
  obtain ⟨q, hq⟩ := shiftedDiv n d j (t+w-j) run
  rw [heq, Int.pow_add] at hq
  change 9*(n : Int) = A+(M*B)*q at hq
  have he : G * (↑(n^e) : Int) = (A+(M*B)*q)^e := by
    unfold G
    rw [Int.natCast_pow,← Int.mul_pow,hq]
  have r := powShift (M*B) A q e
  rw [←he] at r
  obtain ⟨u,hu⟩ := r
  have decomp : H+M*V = (↑(n^e) : Int) := by
    dsimp only [H,M,V]
    have x := congrArg (fun a : Nat => (a : Int)) (Nat.mod_add_div (n^e) (10^t))
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at x
    exact x
  let p := B*u-G*V
  have eqp : G*H = A^e + M*p := by
    rw [← decomp] at hu
    dsimp only [p]
    grind
  have hr : n%10^j < 10^j := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hh : H<(10 : Int)^t := by
    have nz : 0<10^t := Nat.pow_pos (by decide)
    have x := Int.ofNat_lt.mpr (Nat.mod_lt (n^e) nz)
    change H < (↑((10:Nat)^t) : Int)
    exact x
  obtain ⟨lo,hi,cong⟩ :=
    carryBounds d (n%10^j) j H p hd hr (Int.natCast_nonneg _) hh eqp
  obtain ⟨i,hi',hdig⟩ := certifiedCarry d p hd lo hi cong
  have hb := mulInverse d hd
  change B ∣ G*J+1 at hb
  obtain ⟨v,hv⟩ := hb
  have dvd : B ∣ V-p*J := by
    refine ⟨v*V-u*J,?_⟩
    dsimp only [p]
    grind
  have raweq : V % B = (p*J) % B := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dvd)
  have reps : (n^e/10^t)%10^w = block d p := by
    change _ = ((p*J)%B).toNat
    rw [←raweq]
    change _ = ((↑(n^e/(10:Nat)^t) : Int) % ↑((10:Nat)^w)).toNat
    rw [← Int.natCast_emod, Int.toNat_natCast]
  have dd := digit_mod (n^e/10^t) w i hi'
  rw [reps,hdig] at dd
  have agreed : digit (n^e) (t+i) = d := by
    unfold digit at dd ⊢
    rw [Nat.div_div_eq_div_mul,←Nat.pow_add] at dd
    exact dd.symm
  refine ⟨i,hi',?_,agreed⟩
  have hti : t+i ≤ t+w-1 := by omega
  have last := Nat.pow_le_pow_right (by decide : 0<10) hti
  have en : 0 < e := by rcases ew with x|x <;> dsimp [e] <;> omega
  exact Nat.le_trans last (Nat.le_trans hsize (Nat.le_pow en))

theorem realRunBound {n d j k : Nat} (hn : admissible n) (hd : d<10) (hjk : j ≤ k)
    (hprefix : ∀ i<k, 10^i ≤ n)
    (h : ∀ i, j ≤ i → i < k → digit n i = d) :
    k < j*exponent d + width d := by
  by_cases good : k < j*exponent d + width d
  · exact good
  exfalso
  have hnot : j*exponent d + width d ≤ k := by omega
  let N := j*exponent d + width d
  have hj : j < N := by
    have ew := expRange d
    have hp := positiveWidth d hd
    dsimp [N]
    rcases ew with eq | eq <;> rw [eq] <;> omega
  have inside : ∀ i < N - j, digit n (j+i) = d := by
    intro i hi
    exact h _ (by omega) (by omega)
  obtain ⟨i,_,pi,hdi⟩ := forcedPowerDigit n d j hd (hprefix _ (by omega)) inside
  have hd' : hasDigit n d := ⟨j,hprefix j (by omega),h j (by omega) (by omega)⟩
  have hp := hn.2 d hd'
  rcases expRange d with he | he
  · rw [he] at pi hdi
    exact hp.1 ⟨_,pi,hdi⟩
  · rw [he] at pi hdi
    exact hp.2 ⟨_,pi,hdi⟩

/-- The case j=0 has no free carry: the literal repdigit suffices. -/
def unitWidth : Nat → Nat
  | 2 | 7 => 3
  | 3 => 2
  | 8 => 6
  | _ => 1

def unitExp (d : Nat) : Nat :=
  if d = 3 ∨ d = 4 ∨ d = 9 then 3 else 2

def unitRep (d : Nat) : Nat := d*((10^unitWidth d-1)/9)

theorem unitTable : ∀ d : Fin 10,
    9*(↑(unitRep d.val) : Int) = (d.val : Int)*((10 : Int)^unitWidth d.val - 1) ∧
    ∃ i : Fin (unitWidth d.val), digit ((unitRep d.val)^unitExp d.val) i.val = d.val := by
  decide +kernel

theorem initialRunBound {n d k : Nat} (hn : admissible n) (hd : d<10)
    (hprefix : ∀ i<k, 10^i ≤ n) (h : ∀ i<k, digit n i = d) :
    k < unitWidth d := by
  by_cases yes : k < unitWidth d
  · exact yes
  exfalso
  have woh : 0 < unitWidth d :=
    (by decide : ∀ f : Fin 10, 0 < unitWidth f.val) ⟨d,hd⟩
  have cut : ∀ i<unitWidth d, digit n (0+i) = d := by
    intro i hi
    simpa only [Nat.zero_add] using h i (by omega)
  have suffix := repeatSuffix n d 0 (unitWidth d) cut
  rw [Nat.zero_add] at suffix
  change 9*(↑(n % 10^unitWidth d) : Int) =
    9*(↑(n%1) : Int)+(d : Int)*((10 : Int)^unitWidth d-1) at suffix
  rw [Nat.mod_one, show ((0 : Nat) : Int) = 0 from rfl, Int.mul_zero, Int.zero_add] at suffix
  change 9*(↑(n % 10^unitWidth d) : Int) = (d : Int)*((10 : Int)^unitWidth d-1) at suffix
  obtain ⟨id, i, z⟩ := unitTable ⟨d,hd⟩
  change 9*(↑(unitRep d) : Int) = (d : Int)*((10 : Int)^unitWidth d - 1) at id
  have rr : n % 10^unitWidth d = unitRep d := by
    have eq := suffix.trans id.symm
    omega
  have eqn := Nat.pow_mod n (unitExp d) (10^unitWidth d)
  rw [rr] at eqn
  have di := digit_mod (n^unitExp d) (unitWidth d) i.val i.isLt
  have dt := digit_mod ((unitRep d)^unitExp d) (unitWidth d) i.val i.isLt
  change digit ((unitRep d)^unitExp d) i.val = d at z
  rw [eqn, dt, z] at di
  have iLe : 10^i.val ≤ n := hprefix _ (by have hi := i.isLt; change i.val < unitWidth d at hi; omega)
  have hd' : hasDigit n d := ⟨0,hprefix 0 (by omega),h 0 (by omega)⟩
  have avoid := hn.2 _ hd'
  unfold unitExp at di
  by_cases forCube : d=3 ∨ d=4 ∨ d=9
  · simp only [forCube, ↓reduceIte] at di
    exact avoid.2 ⟨_, Nat.le_trans iLe (Nat.le_pow (by decide : 0<3)), di.symm⟩
  · simp only [forCube, ↓reduceIte] at di
    exact avoid.1 ⟨_, Nat.le_trans iLe (Nat.le_pow (by decide : 0<2)), di.symm⟩

def nextLimit (d j : Nat) : Nat :=
  if j = 0 then unitWidth d else j*exponent d + width d

theorem anyRunBound {n d j k : Nat} (hn : admissible n) (hd : d<10) (hjk : j ≤ k)
    (hprefix : ∀ i<k, 10^i ≤ n)
    (h : ∀ i, j ≤ i → i < k → digit n i = d) :
    k < nextLimit d j := by
  unfold nextLimit
  by_cases yes : j=0
  · rw [if_pos yes]
    exact initialRunBound hn hd hprefix (fun i hi => h i (by omega) hi)
  · rw [if_neg yes]
    exact realRunBound hn hd hjk hprefix h

/-- Count places in an occupied low prefix whose digit is different from d. -/
def minority (n d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => minority n d k + (if digit n k = d then 0 else 1)

def cap (e w u : Nat) : Nat → Nat
  | 0 => u
  | m+1 => e*cap e w u m + w

theorem prefixState {n d : Nat} (hn : admissible n) (hd : d<10) (k : Nat)
    (hprefix : ∀ i<k, 10^i ≤ n) :
    ∃ j ≤ k, (∀ i, j ≤ i → i < k → digit n i = d) ∧
      nextLimit d j ≤ cap (exponent d) (width d) (unitWidth d) (minority n d k) := by
  induction k with
  | zero =>
    exact ⟨0, Nat.le_refl _, by omega, by simp [minority,cap,nextLimit]⟩
  | succ k ih =>
    obtain ⟨j,hjk,run,b⟩ := ih (fun i hi => hprefix i (by omega))
    by_cases v : digit n k = d
    · refine ⟨j, by omega, ?_, ?_⟩
      · intro i lo hi
        by_cases eq : i=k
        · rwa [eq]
        · exact run i lo (by omega)
      · simpa [minority,v] using b
    · refine ⟨k+1,Nat.le_refl _,by omega,?_⟩
      have hlt := anyRunBound hn hd hjk (fun i hi => hprefix i (by omega)) run
      have hj : k+1 ≤ cap (exponent d) (width d) (unitWidth d) (minority n d k) := by omega
      have large := Nat.mul_le_mul_right (exponent d) hj
      simp [minority,v,cap,nextLimit]
      rw [Nat.mul_comm (cap _ _ _ _) _] at large
      exact large

theorem minorityLength {n d : Nat} (hn : admissible n) (hd : d<10) (L : Nat)
    (hprefix : ∀ i<L, 10^i ≤ n) :
    L < cap (exponent d) (width d) (unitWidth d) (minority n d L) := by
  obtain ⟨j,hjk,run,b⟩ := prefixState hn hd L hprefix
  exact Nat.lt_of_lt_of_le (anyRunBound hn hd hjk hprefix run) b

theorem capGeometric (e w u m : Nat) (he : 1 ≤ e) :
    (e-1)*cap e w u m + w = ((e-1)*u+w)*e^m := by
  have hh : e-1+1=e := by omega
  induction m with
  | zero => simp [cap]
  | succ m ih =>
    rw [cap, Nat.pow_succ]
    calc
      (e-1)*(e*cap e w u m+w)+w = ((e-1)*cap e w u m+w)*e := by
        have hq : (e-1)*w+w=w*e := by
          calc
            (e-1)*w+w = ((e-1)+1)*w := by grind
            _ = w*e := by rw [hh,Nat.mul_comm]
        grind
      _ = (((e-1)*u+w)*e^m)*e := by rw [ih]
      _ = ((e-1)*u+w)*(e^m*e) := Nat.mul_assoc _ _ _

theorem minorityBound {n d : Nat} (hn : admissible n) (hd : d<10) (L : Nat)
    (hprefix : ∀ i<L, 10^i ≤ n) :
    (exponent d-1)*(L+1)+width d ≤
      ((exponent d-1)*unitWidth d+width d)*(exponent d)^(minority n d L) := by
  have h := minorityLength hn hd L hprefix
  have he : 1 ≤ exponent d := by rcases expRange d with e|e <;> rw [e] <;> decide
  rw [← capGeometric (exponent d) (width d) (unitWidth d) (minority n d L) he]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

theorem actualLengthBound {n d L : Nat} (hn : admissible n) (hd : d<10)
    (hL : 0<L) (hnL : 10^(L-1) ≤ n) :
    (exponent d-1)*(L+1)+width d ≤
      ((exponent d-1)*unitWidth d+width d)*(exponent d)^(minority n d L) := by
  apply minorityBound hn hd L
  intro i hi
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hnL

#print axioms carryTable
#print axioms certifiedCarry
#print axioms strictCube
#print axioms unitCancel
#print axioms carryBounds
#print axioms repeatSuffix
#print axioms digit_mod
#print axioms forcedPowerDigit
#print axioms realRunBound
#print axioms unitTable
#print axioms initialRunBound
#print axioms anyRunBound
#print axioms prefixState
#print axioms minorityLength
#print axioms capGeometric
#print axioms minorityBound
#print axioms actualLengthBound

end DecimalPowerRuns
