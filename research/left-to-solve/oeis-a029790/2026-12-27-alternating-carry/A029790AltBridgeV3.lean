import A029790AltCarryV3

namespace A029790AltCarry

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


def hasDigit (n d : Nat) : Prop :=
  ∃ i : Nat, 10^i ≤ n ∧ digit n i = d

def qualifies (n : Nat) : Prop :=
  0 < n ∧ ∀ d, hasDigit n d → ¬ hasDigit (n^2) d ∧ ¬ hasDigit (n^3) d

private theorem unitCancel (d : Int) (hd : d ∣ 99) (x : Int) (k : Nat)
    (hx : d ∣ (10 : Int)^k*x) : d ∣ x := by
  obtain ⟨v,hv⟩ := hd
  have e : (100:Int) = 1+d*v := by omega
  have h₁ : d ∣ (100:Int)^k-1 := by
    have hh := powShift d 1 v k
    simpa only [←e, Int.one_pow] using hh
  have h₂ : d ∣ (100:Int)^k*x := by
    have hh := Int.dvd_mul_of_dvd_right (b := (10:Int)^k) hx
    have he : (10:Int)^k*((10:Int)^k*x) = (100:Int)^k*x := by
      rw [←Int.mul_assoc, ←Int.mul_pow]
      rfl
    rwa [he] at hh
  have hh := Int.dvd_mul_of_dvd_left (c := x) h₁
  have ee : (100:Int)^k*x - ((100:Int)^k-1)*x = x := by grind
  rw [← ee]
  exact Int.dvd_sub h₂ hh

theorem carry_of_affine (i : Fin 28) (j r0 : Nat) (H c : Int)
    (hr0 : r0 < 10^j) (hH0 : 0 ≤ H) (hH1 : H < (10 : Int)^(2*j))
    (hcarry : top (row i)*H =
      ((row i).d*(r0 : Int) - (row i).q*(10 : Int)^j)^2 + (10 : Int)^(2*j)*c) :
    lower (row i) ≤ c ∧ c < top (row i) ∧ ((row i).d : Int) ∣ c + ((row i).q : Int)^2 := by
  let r := row i
  let d : Int := r.d
  let q : Int := r.q
  let T : Int := (10:Int)^j
  let A : Int := d*r0 - q*T
  let R := radius r
  have hz := parameters i
  have hd : 0 < d := Int.ofNat_lt.mpr hz.2.2.2.1
  have hd99 : d ∣ (99:Int) := by
    change ((row i).d : Int) ∣ (((99:Nat):Int))
    exact Int.ofNat_dvd.mpr hz.2.2.2.2.2.2.1
  have ht : 0 < T := Int.pow_pos (by decide)
  have rlt : (r0:Int) < T := Int.ofNat_lt.mpr hr0
  have hm : (10:Int)^(2*j) = T^2 := by
    unfold T
    rw [Nat.mul_comm 2, Int.pow_mul]
  rw [hm] at hH1 hcarry
  change d^2*H = A^2+T^2*c at hcarry
  have hqR : q ≤ R := Int.le_max_left _ _
  have hdiffR : d-q ≤ R := Int.le_max_right _ _
  have hrd₀ : 0 ≤ d*(r0:Int) := Int.mul_nonneg (Int.le_of_lt hd) (Int.natCast_nonneg _)
  have hrd₁ : d*(r0:Int) ≤ d*T := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt rlt) (Int.le_of_lt hd)
  have hqT := Int.mul_le_mul_of_nonneg_right hqR (Int.le_of_lt ht)
  have hdiffT := Int.mul_le_mul_of_nonneg_right hdiffR (Int.le_of_lt ht)
  have loA : -(R*T) ≤ A := by dsimp only [A]; omega
  have hiA : A ≤ R*T := by
    rw [Int.sub_mul] at hdiffT
    dsimp only [A]
    omega
  have sqmax : A^2 ≤ R^2*T^2 := by
    have h1 : 0 ≤ R*T-A := by omega
    have h2 : 0 ≤ R*T+A := by omega
    have hh := Int.mul_nonneg h1 h2
    have he : (R*T-A)*(R*T+A) = R^2*T^2-A^2 := by grind
    rw [he] at hh
    omega
  have A2 : 0 ≤ A^2 := Int.sq_nonneg _
  have gpos : 0 < d^2 := Int.pow_pos hd
  have Hlow := Int.mul_nonneg (Int.le_of_lt gpos) hH0
  have Hhigh := Int.mul_lt_mul_of_pos_left hH1 gpos
  have lowprod : T^2*(-R^2) ≤ T^2*c := by
    have he : T^2*(-R^2) = -(R^2*T^2) := by grind
    rw [he]
    omega
  have highprod : T^2*c < T^2*d^2 := by
    rw [Int.mul_comm (T^2) (d^2)]
    omega
  have T2 : 0 < T^2 := Int.pow_pos ht
  have lo := Int.le_of_mul_le_mul_left lowprod T2
  have hi := Int.lt_of_mul_lt_mul_left highprod (Int.le_of_lt T2)
  have dA : d ∣ A + q*T := ⟨(r0:Int), by dsimp only [A]; omega⟩
  have dsq : d ∣ A^2-q^2*T^2 := by
    have hh := Int.dvd_mul_of_dvd_left (c := A-q*T) dA
    have he : (A+q*T)*(A-q*T) = A^2-q^2*T^2 := by grind
    rwa [he] at hh
  have dH : d ∣ d^2*H := ⟨d*H, by grind⟩
  have used := Int.dvd_sub dH dsq
  have he : d^2*H - (A^2-q^2*T^2) = T^2*(c+q^2) := by
    rw [hcarry]
    grind
  rw [he, ← hm] at used
  have hc := unitCancel d hd99 (c+q^2) (2*j) used
  exact ⟨lo,hi,hc⟩

private theorem inverseWitness (B G V J u v : Int) (h : G*J+1 = B*v) :
    V-(B*u-G*V)*J = B*(v*V-u*J) := by
  calc
    V-(B*u-G*V)*J = (G*J+1)*V-B*(u*J) := by
      rw [Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_assoc B u J,
        Int.mul_assoc G V J, Int.mul_assoc G J V, Int.mul_comm V J]
      omega
    _ = B*(v*V-u*J) := by rw [h, Int.mul_assoc B v V, Int.mul_sub]

/-- A verified finite carry can be applied to any integer with the affine
residue that an alternating two-digit block generates. -/
theorem forcedSquareDigit (i : Fin 28) (n j : Nat)
    (hsize : 10^(2*j+26) ≤ n)
    (hperiod : ∃ k : Int, (row i).d*(n:Int) =
      ((row i).d*(↑(n % 10^j) : Int) - (row i).q*(10:Int)^j) +
      (10:Int)^(2*j+27)*k) :
    ∃ z < 27, 10^(2*j+z) ≤ n^2 ∧
      (digit (n^2) (2*j+z) = (row i).a ∨ digit (n^2) (2*j+z) = (row i).b) := by
  let r := row i
  let t := 2*j
  let A : Int := r.d*(↑(n%10^j):Int) - r.q*(10:Int)^j
  let H : Int := ((n^2 % 10^t : Nat) : Int)
  let V : Int := ((n^2 / 10^t : Nat) : Int)
  let B : Int := (10:Int)^27
  let M : Int := (10:Int)^t
  let G := top r
  let J := inv r
  obtain ⟨k,hk⟩ := hperiod
  rw [Int.pow_add] at hk
  change (r.d : Int)*(n:Int) = A+(M*B)*k at hk
  have he : G * (↑(n^2) : Int) = (A+(M*B)*k)^2 := by
    unfold G top
    rw [Int.natCast_pow, ← Int.mul_pow, hk]
  have hh := powShift (M*B) A k 2
  rw [← he] at hh
  obtain ⟨u,hu⟩ := hh
  have decomp : H+M*V = (↑(n^2) : Int) := by
    dsimp only [H,M,V]
    have x := congrArg (fun a : Nat => (a : Int)) (Nat.mod_add_div (n^2) (10^t))
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at x
    exact x
  let c := B*u-G*V
  have eqc : G*H = A^2+M*c := by
    rw [←decomp] at hu
    dsimp only [c]
    grind
  have hr : n%10^j < 10^j := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hh' : H<(10:Int)^t := by
    have nz : 0<10^t := Nat.pow_pos (by decide)
    have x := Int.ofNat_lt.mpr (Nat.mod_lt (n^2) nz)
    change H < (↑((10:Nat)^t) : Int)
    exact x
  obtain ⟨lo,hi,cong⟩ := carry_of_affine i j (n%10^j) H c hr (Int.natCast_nonneg (n^2 % 10^t)) hh' eqc
  obtain ⟨z,hz,hzd⟩ := certified i c lo hi cong
  have hb : B ∣ G*J+1 := (parameters i).2.2.2.2.2.2.2.2.2.2
  obtain ⟨v,hv⟩ := hb
  have dvd : B ∣ V-c*J := ⟨v*V-u*J, inverseWitness B G V J u v hv⟩
  have rem : V % B = (c*J) % B :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dvd)
  have rb : (n^2/10^t)%10^27 = block r c := by
    change _ = ((c*J)%B).toNat
    rw [←rem]
    change _ = ((↑(n^2/(10:Nat)^t) : Int) % ↑((10:Nat)^27)).toNat
    rw [← Int.natCast_emod, Int.toNat_natCast]
  have dd := digit_mod (n^2/10^t) 27 z hz
  rw [rb] at dd
  have ee : digit (n^2/10^t) z = digit (n^2) (t+z) := by
    unfold digit
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [ee] at dd
  rw [dd] at hzd
  have htz : t+z ≤ 2*j+26 := by dsimp [t]; omega
  have hbnd : (10:Nat)^(2*j+z) ≤ (10:Nat)^(2*j+26) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) htz
  exact ⟨z,hz,Nat.le_trans hbnd (Nat.le_trans hsize (Nat.le_pow (by decide))),hzd⟩

#print axioms carry_of_affine
#print axioms forcedSquareDigit

/-- Two consecutive decimal output positions form one base-100 block. -/
theorem pair_digit (n j : Nat) :
    n / 10^j % 100 = digit n j + 10 * digit n (j+1) := by
  change n / 10^j % (10*10) = _
  rw [Nat.mod_mul]
  unfold digit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- Exact repeated-block evaluation, with an arbitrary lower suffix. -/
theorem repeatBlocks (n w j m : Nat)
    (hm : ∀ f < m, n / 10^(j+2*f) % 100 = w) :
    99*(↑(n%10^(j+2*m)) : Int) =
      99*(↑(n%10^j) : Int)+(w:Int)*((10:Int)^(j+2*m)-10^j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun f hf => hm f (by omega))
    have hx := hm m (by omega)
    have ee : j+2*(m+1) = j+2*m+2 := by omega
    rw [ee, Nat.pow_add 10 (j+2*m) 2, show (10:Nat)^2 = 100 by decide, Nat.mod_mul, hx]
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [Int.pow_add (10:Int) (j+2*m) 2]
    have h100 : (10:Int)^2 = 100 := by decide
    have hten : ((10:Nat):Int) = (10:Int) := rfl
    simp only [hten,h100]
    grind

/-- Turn the alternating block into the affine residue used by the
finite carry certificate. -/
theorem normalizedAffine (i : Fin 28) (n j m : Nat)
    (hm : ∀ f < m, n / 10^(j+2*f) % 100 = (row i).a + 10*(row i).b) :
    ∃ k : Int, (row i).d * (n:Int) =
      ((row i).d*(↑(n % 10^j) : Int) - (row i).q*(10:Int)^j) +
      (10:Int)^(j+2*m)*k := by
  let r := row i
  let d : Int := r.d
  let q : Int := r.q
  let w : Nat := r.a+10*r.b
  let P := (10 : Int)^(j+2*m)
  let T := (10 : Int)^j
  let S : Int := ↑(n % 10^(j+2*m))
  let S0 : Int := ↑(n % 10^j)
  have hv : r.d * w = 99*r.q := (parameters i).2.2.2.2.2.2.2.1
  have he := congrArg (fun v : Nat => (v : Int)) hv
  simp only [Int.natCast_mul] at he
  change d*(w:Int) = 99*q at he
  have hr := repeatBlocks n w j m hm
  change 99*S = 99*S0+(w:Int)*(P-T) at hr
  have eq : 99*(d*S) = 99*(d*S0+q*(P-T)) := by
    calc
      99*(d*S) = d*(99*S) := by grind
      _ = d*(99*S0+(w:Int)*(P-T)) := by rw [hr]
      _ = d*(99*S0)+(d*(w:Int))*(P-T) := by grind
      _ = 99*(d*S0+q*(P-T)) := by rw [he]; grind
  have eq' : d*S = d*S0+q*(P-T) := by omega
  have hh := congrArg (fun v : Nat => (v : Int)) (Nat.mod_add_div n (10^(j+2*m)))
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hh
  change S + P*(↑(n / 10^(j+2*m)):Int) = (n:Int) at hh
  refine ⟨q + d*(↑(n / 10^(j+2*m)):Int), ?_⟩
  change d*(n:Int) = (d*S0-q*T) + P*(q+d*(↑(n / 10^(j+2*m)):Int))
  rw [←hh]
  grind

/-- A qualifying number in any oriented two-digit alphabet cannot contain
an occupied alternating block starting at position j and ending at or beyond
the exclusive index 2*j+28. This excludes padded leading zeros. -/
theorem realAlternatingBlockBound (i : Fin 28) (n j k : Nat)
    (hq : qualifies n) (hocc : ∀ z < k, 10^z ≤ n)
    (ha : ∀ z, j ≤ z → z < k →
      digit n z = if (z-j) % 2 = 0 then (row i).a else (row i).b) :
    k < 2*j+28 := by
  by_cases h : k < 2*j+28
  · exact h
  exfalso
  let m := (j+28)/2
  have hleft : 2*j+27 ≤ j+2*m := by dsimp [m]; omega
  have hright : j+2*m ≤ k := by dsimp [m]; omega
  have hb : ∀ f < m, n/10^(j+2*f)%100 = (row i).a+10*(row i).b := by
    intro f hf
    rw [pair_digit]
    have hx := ha (j+2*f) (by omega) (by omega)
    have hy := ha (j+2*f+1) (by omega) (by omega)
    have ep : (j+2*f-j)%2 = 0 := by omega
    have eo : (j+2*f+1-j)%2 ≠ 0 := by omega
    rw [ep,if_pos rfl] at hx
    rw [if_neg eo] at hy
    rw [hx,hy]
  obtain ⟨x,hx⟩ := normalizedAffine i n j m hb
  have he : j+2*m = (2*j+27)+(j+2*m-(2*j+27)) := by omega
  rw [he,Int.pow_add] at hx
  refine False.elim ?_
  have hres : ∃ x : Int, (row i).d*(n:Int) =
      ((row i).d*(↑(n % 10^j) : Int) - (row i).q*(10:Int)^j) +
      (10:Int)^(2*j+27)*x := by
    refine ⟨(10:Int)^(j+2*m-(2*j+27))*x,?_⟩
    rwa [← Int.mul_assoc]
  obtain ⟨c,_,hcs,hc⟩ := forcedSquareDigit i n j (hocc _ (by omega)) hres
  have half : digit n j = (row i).a := by
    have hh := ha j (by omega) (by omega)
    simpa using hh
  have hblf : digit n (j+1) = (row i).b := by
    have hh := ha (j+1) (by omega) (by omega)
    have odd : (j+1-j)%2 ≠ 0 := by omega
    simpa [odd] using hh
  rcases hc with hc|hc
  · exact (hq.2 _ ⟨j,hocc _ (by omega),half⟩).1 ⟨_,hcs,hc⟩
  · exact (hq.2 _ ⟨j+1,hocc _ (by omega),hblf⟩).1 ⟨_,hcs,hc⟩

#print axioms pair_digit
#print axioms repeatBlocks
#print axioms normalizedAffine
#print axioms realAlternatingBlockBound

end A029790AltCarry
