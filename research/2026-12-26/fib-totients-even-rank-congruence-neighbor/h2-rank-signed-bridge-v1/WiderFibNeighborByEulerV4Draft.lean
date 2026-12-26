import WiderH2AdaptiveDevCore

namespace WiderFibNeighborByEulerV4Draft

private abbrev QA (K : Type) [CommRing K] :=
  QuadraticAlgebra K (1 : K) (1 : K)

private def w0 (K : Type) [CommRing K] : QA K := ⟨0,1⟩

private instance qaZmodCharP (p : Nat) : CharP (QA (ZMod p)) p where
  cast_eq_zero_iff n := by
    change ((⟨↑n,0⟩ : QA (ZMod p)) = ⟨0,0⟩) ↔ p ∣ n
    simp [QuadraticAlgebra.ext_iff,ZMod.natCast_eq_zero_iff]

private theorem nat_frobenius (p : Nat) [Fact p.Prime] (n : Nat) :
    ((n : ZMod p)^p) = (n : ZMod p) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n ih => rw [Nat.cast_succ,add_pow_char (n:ZMod p) 1 p,ih,one_pow]

private theorem omega_fib_pair (K : Type) [CommRing K] (n : Nat) :
    (w0 K ^ (n + 1)) = ⟨(Nat.fib n : K), (Nat.fib (n+1) : K)⟩ := by
  induction n with
  | zero => simp [w0]
  | succ n ih =>
    change w0 K ^ ((n+1)+1) =
      ⟨(Nat.fib (n+1) : K), (Nat.fib (n+2) : K)⟩
    rw [pow_succ', ih]
    ext <;> simp [w0,Nat.fib_add_two,Nat.cast_add]

/-- Keep the Euler sign in the classical neighboring Fibonacci divisibility. -/
theorem neighborDataEuler (p : Nat) (hp : p.Prime) (hp5 : 5<p) :
    (((5 : ZMod p)^(p/2) = 1) → p∣Nat.fib (p-1) ∧ (Nat.fib p:ZMod p)=1) ∧
    (((5 : ZMod p)^(p/2) = -1) → p∣Nat.fib (p+1) ∧ (Nat.fib (p+2):ZMod p)= -1) := by
  have : Fact p.Prime := ⟨hp⟩
  let C : ZMod p →+* QA (ZMod p) := algebraMap _ _
  let w : QA (ZMod p) := w0 (ZMod p)
  let δ : QA (ZMod p) := 2*w-1
  let χ : ZMod p := 5^(p/2)
  have hpodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have e : p=2*(p/2)+1 := by omega
  have hpSub : p-1+1=p := by omega
  have h2 : (2:ZMod p)≠0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have hh := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hw2 : w^2=w+1 := by
    ext <;> simp [w,w0,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have hδsq : δ^2=C 5 := by
    calc
      δ^2 = 4*w^2-4*w+1 := by dsimp [δ];ring
      _ = C 5 := by rw [hw2];simp only [C,map_ofNat];ring
  have hδp : δ^p=C χ*δ := by
    calc
      δ^p = δ^(2*(p/2)+1) := congrArg (fun n=>δ^n) e
      _ = (δ^2)^(p/2)*δ := by rw [pow_succ,pow_mul]
      _ = C χ*δ := by dsimp [χ];rw [hδsq,map_pow]
  have h2p : ((2:QA (ZMod p))^p) = 2 := by
    have hh := congrArg C (nat_frobenius p 2)
    rw [map_pow,map_natCast] at hh
    simpa only [Nat.cast_ofNat] using hh
  have hpower : (2:QA (ZMod p))*w^p=1+C χ*δ := by
    calc
      (2:QA (ZMod p))*w^p = (2*w)^p := by rw [mul_pow,h2p]
      _ = (1+δ)^p := by congr 1; dsimp [δ]; ring
      _ = 1+C χ*δ := by rw [add_pow_char (1:QA (ZMod p)) δ p,one_pow,hδp]
  have hwp : w^p = ⟨(Nat.fib (p-1):ZMod p),(Nat.fib p:ZMod p)⟩ := by
    calc
      w^p = w^(p-1+1) := congrArg (fun n=>w^n) hpSub.symm
      _ = _ := by dsimp [w]; rw [omega_fib_pair,hpSub]
  rw [hwp] at hpower
  have hleft : ((2 : QA (ZMod p)) * ⟨↑(Nat.fib (p-1)), ↑(Nat.fib p)⟩) =
      ⟨2*(Nat.fib (p-1):ZMod p),2*(Nat.fib p:ZMod p)⟩ := by
    ext <;> simp [QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  have hright : (1 : QA (ZMod p)) + C χ*δ = ⟨1-χ,2*χ⟩ := by
    ext <;> simp [C,δ,w,w0,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring
  have hpair := hleft.symm.trans (hpower.trans hright)
  have hRe : (2:ZMod p)*(Nat.fib (p-1):ZMod p)=1-χ := congrArg QuadraticAlgebra.re hpair
  have hIm : (2:ZMod p)*(Nat.fib p:ZMod p)=2*χ := congrArg QuadraticAlgebra.im hpair
  have hScalar : (Nat.fib p:ZMod p)=χ := mul_left_cancel₀ h2 hIm
  constructor
  · intro hchi
    change χ=1 at hchi
    refine ⟨?_,hScalar.trans hchi⟩
    apply (ZMod.natCast_eq_zero_iff (Nat.fib (p-1)) p).mp
    have he : (2:ZMod p)*(Nat.fib (p-1):ZMod p)=0 := by rw [hRe,hchi,sub_self]
    exact (mul_eq_zero.mp he).resolve_left h2
  · intro hchi
    change χ=-1 at hchi
    have hF : Nat.fib (p+1)=Nat.fib (p-1)+Nat.fib p := by
      have hh := @Nat.fib_add_two (p-1)
      simpa only [show p-1+2=p+1 by omega,hpSub] using hh
    have he : (2:ZMod p)*(Nat.fib (p+1):ZMod p)=0 := by
      rw [hF,Nat.cast_add,mul_add,hRe,hIm,hchi]
      ring
    have hf0 : (Nat.fib (p+1):ZMod p)=0 := (mul_eq_zero.mp he).resolve_left h2
    refine ⟨(ZMod.natCast_eq_zero_iff (Nat.fib (p+1)) p).mp hf0,?_⟩
    rw [Nat.fib_add_two,Nat.cast_add,hScalar,hchi,hf0,add_zero]

theorem neighborsEuler (p : Nat) (hp : p.Prime) (hp5 : 5<p) :
    (((5 : ZMod p)^(p/2) = 1) → p∣Nat.fib (p-1)) ∧
    (((5 : ZMod p)^(p/2) = -1) → p∣Nat.fib (p+1)) :=
  ⟨fun h => ((neighborDataEuler p hp hp5).1 h).1,
    fun h => ((neighborDataEuler p hp hp5).2 h).1⟩

#print axioms neighborDataEuler

#print axioms neighborsEuler

theorem large_prime_fib_mod4 (m p : Nat) (hp : p.Prime)
    (hdiv : p ∣ Nat.fib m) (hp5 : 5 < p) (hm : m % 2 = 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let X := Nat.fib (m/2+1)
  let Y := Nat.fib (m/2)
  let A := (X : ZMod p)
  let B := (Y : ZMod p)
  have hF : Nat.fib m = X^2 + Y^2 := by
    conv_lhs => rw [show m = 2*(m/2)+1 by omega,Nat.fib_two_mul_add_one]
  have h0 := (ZMod.natCast_eq_zero_iff (Nat.fib m) p).mpr hdiv
  have hSum : A^2+B^2 = 0 := by
    have hh := (congrArg (fun n:Nat => (n:ZMod p)) hF).symm.trans h0
    simpa only [A,B,Nat.cast_add,Nat.cast_pow] using hh
  have hN : ¬ (A=0 ∧ B=0) := by
    intro h
    have hdX := (ZMod.natCast_eq_zero_iff X p).mp h.1
    have hdY := (ZMod.natCast_eq_zero_iff Y p).mp h.2
    have hXY : X.Coprime Y := (Nat.fib_coprime_fib_succ (m/2)).symm
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hXY hdX hdY)
  have ha : A ≠ 0 := by
    intro h
    have z : B*B=0 := by simpa only [h,pow_two,zero_mul,zero_add] using hSum
    exact hN ⟨h,(mul_eq_zero.mp z).elim id id⟩
  have hb : B ≠ 0 := by
    intro h
    have z : A*A=0 := by simpa only [h,pow_two,zero_mul,add_zero] using hSum
    exact hN ⟨(mul_eq_zero.mp z).elim id id,h⟩
  by_contra h4
  have h3 : p % 4 = 3 := by omega
  let k := p/2
  have e : 2*k+1 = p := by dsimp [k]; omega
  have hk : k = 2*(k/2)+1 := by dsimp [k]; omega
  have powPre (q : Nat) (hq : (q:ZMod p) ≠ 0) : ((q:ZMod p)^2)^k = 1 := by
    apply mul_right_cancel₀ hq
    calc
      ((q:ZMod p)^2)^k*(q:ZMod p) = (q:ZMod p)^(2*k)*(q:ZMod p) :=
        congrArg (fun t : ZMod p => t*(q:ZMod p)) (pow_mul (q:ZMod p) 2 k).symm
      _ = (q:ZMod p)^(2*k+1) := (pow_succ (q:ZMod p) (2*k)).symm
      _ = (q:ZMod p)^p := congrArg (fun i => (q:ZMod p)^i) e
      _ = (q:ZMod p) := nat_frobenius p q
      _ = 1*(q:ZMod p) := (one_mul _).symm
  have hA : (A^2)^k=1 := powPre X ha
  have hB : (B^2)^k=1 := powPre Y hb
  have hsq : A^2= -(B^2) := eq_neg_iff_add_eq_zero.mpr hSum
  have sign : (-1:ZMod p)^k= -1 := by
    calc
      (-1:ZMod p)^k = (-1:ZMod p)^(2*(k/2)+1) := congrArg (fun i => (-1:ZMod p)^i) hk
      _ = (-1:ZMod p)^(2*(k/2))*(-1) := pow_succ _ _
      _ = (((-1:ZMod p)^2)^(k/2))*(-1) :=
        congrArg (fun t : ZMod p => t*(-1)) (pow_mul (-1:ZMod p) 2 (k/2))
      _ = -1 := by simp only [neg_one_sq,one_pow,one_mul]
  have impossible : (1:ZMod p)= -1 := by
    calc
      (1:ZMod p) = (A^2)^k := hA.symm
      _ = (((-1:ZMod p))*(B^2))^k := by rw [neg_one_mul,hsq]
      _ = (-1:ZMod p)^k*(B^2)^k := mul_pow _ _ _
      _ = -1 := by rw [sign,hB,mul_one]
  have two0 : (2:ZMod p) = 0 := by
    calc
      (2:ZMod p) = 1+1 := (one_add_one_eq_two).symm
      _ = (-1)+1 := congrArg (fun q:ZMod p => q+1) impossible
      _ = 0 := neg_add_cancel 1
  have hD := (ZMod.natCast_eq_zero_iff 2 p).mp two0
  have hLe := Nat.le_of_dvd (by decide : 0 < 2) hD
  omega

#print axioms large_prime_fib_mod4

end WiderFibNeighborByEulerV4Draft
