import Lean

/-!
Exact arithmetic for sharpening the large cofactor step in MSE 3779447.
The paper supplies the geometric sum facts and the earlier coprime repunit lemma.
These declarations avoid assuming true sigma extraction in this file.
-/
namespace OddSigmaTopExpV1

theorem radix_unique (Q a b c d : Nat) (hc : c < Q) (hd : d < Q)
    (h : Q*a+c = Q*b+d) : a=b ∧ c=d := by
  have hh : a=b := by
    rcases Nat.lt_trichotomy a b with hlt | he | hgt
    · have hv := Nat.mul_le_mul_left Q (show a+1 ≤ b by omega)
      have hq : Q*(a+1)=Q*a+Q := by grind
      rw [hq] at hv
      omega
    · exact he
    · have hv := Nat.mul_le_mul_left Q (show b+1 ≤ a by omega)
      have hq : Q*(b+1)=Q*b+Q := by grind
      rw [hq] at hv
      omega
  exact ⟨hh, by rw [hh] at h; omega⟩

/-- In the extremal shared exponent e=2b+1, Q=c*s and the geometry is inconsistent. -/
theorem top_exponent_forbidden (r s Q c d u p W B G : Nat)
    (hr : 3 ≤ r) (hrs : r ≤ s) (hQ : Q=c*s) (hC : c=r*s)
    (hd : 2 ≤ d) (hu : 0 < u) (hcap : d*u < c) (hp : p=d*Q+u-1)
    (_hW : 0 < W) (hSum : p*W=Q*B+G) (hHigh : p*W<2*s*Q)
    (hGLo : s*s ≤ G) (hGUp : G < Q) (hGcd : Nat.gcd B G=1) : False := by
  have hs : 0 < s := by omega
  have hp' : p=d*Q+(u-1) := by omega
  have hpQ : d*Q ≤ p := by omega
  have hWs : W < s := by
    by_cases hw : W < s
    · exact hw
    · have h0 := Nat.mul_le_mul_right Q hd
      have h1 := Nat.mul_le_mul h0 (show s ≤ W by omega)
      have h2 := Nat.mul_le_mul_right W hpQ
      have he : 2*Q*s=2*s*Q := by grind
      rw [he] at h1
      omega
  have huc : u < c := by
    have hx := Nat.mul_le_mul_right u (show 1≤d by omega)
    rw [Nat.one_mul] at hx
    omega
  have huW : (u-1)*W < Q := calc
    (u-1)*W ≤ (u-1)*s := Nat.mul_le_mul_left _ (by omega)
    _ < c*s := Nat.mul_lt_mul_of_pos_right (by omega) hs
    _ = Q := hQ.symm
  have hEq : Q*B+G = Q*(d*W)+(u-1)*W := calc
    Q*B+G = p*W := hSum.symm
    _ = Q*(d*W)+(u-1)*W := by rw [hp']; grind
  obtain ⟨hB,hG⟩ := radix_unique Q B (d*W) G ((u-1)*W) hGUp huW hEq
  have hWB : W ∣ B := ⟨d,hB.trans (Nat.mul_comm d W)⟩
  have hWG : W ∣ G := ⟨u-1,hG.trans (Nat.mul_comm (u-1) W)⟩
  have hD := Nat.dvd_gcd hWB hWG
  rw [hGcd] at hD
  have hW1 := Nat.eq_one_of_dvd_one hD
  rw [hW1,Nat.mul_one] at hG
  have hh : c ≤ s*s := by rw [hC]; exact Nat.mul_le_mul_right s hrs
  omega

theorem prime_cofactor_e1_forbidden (A p : Nat) (hA : 5 ≤ A) (hp : A*A<p)
    (hd : p ∣ A*A+A+1) (hshare : A ∣ p*p+p+1) : False := by
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := by
    by_cases h0 : k=0
    · simp [h0] at hk
    · omega
  have hAA : 5*A ≤ A*A := Nat.mul_le_mul_right A hA
  have hCap : A*A+A+1 < 2*p := by omega
  have hk1 : k=1 := by
    by_cases h1 : k=1
    · exact h1
    · have hv := Nat.mul_le_mul_left p (show 2≤k by omega)
      have hP : p*2=2*p := by grind
      rw [hP,←hk] at hv
      omega
  rw [hk1,Nat.mul_one] at hk
  have hPoly : p*p+p+1 = A*(A*A*A+2*A*A+4*A+3)+3 := by rw [←hk]; grind
  rw [hPoly] at hshare
  have hA3 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right A (A*A*A+2*A*A+4*A+3))).mpr hshare
  have hz := Nat.le_of_dvd (show 0 < (3:Nat) by decide) hA3
  omega

theorem prime_cofactor_e2_forbidden (A p : Nat) (hA : 3 ≤ A) (hp : A*A<p)
    (haO : A%2=1) (hpO : p%2=1)
    (hPrime : ∀ m n : Nat, p ∣ m*n → p ∣ m ∨ p ∣ n)
    (hd : p ∣ 1+A+A*A+A*A*A) : False := by
  have he : 1+A+A*A+A*A*A = (A+1)*(A*A+1) := by grind
  rw [he] at hd
  have hA2O : (A*A)%2=1 := by rw [Nat.mul_mod,haO]
  have hA2 : 3*A ≤ A*A := Nat.mul_le_mul_right A hA
  rcases hPrime _ _ hd with h | h
  · have hl := Nat.le_of_dvd (show 0 < A+1 by omega) h
    omega
  · have hl := Nat.le_of_dvd (show 0 < A*A+1 by omega) h
    omega

end OddSigmaTopExpV1

#print axioms OddSigmaTopExpV1.radix_unique
#print axioms OddSigmaTopExpV1.top_exponent_forbidden
#print axioms OddSigmaTopExpV1.prime_cofactor_e1_forbidden
#print axioms OddSigmaTopExpV1.prime_cofactor_e2_forbidden
