import A029790AltCarryV3

namespace A029790AltLead
open A029790AltCarry

/-- The positive twelve-digit word abababababab, in leading orientation. -/
def head (r : Row) : Nat := (10*r.a+r.b)*10101010101
def witnesses : List (Nat×Nat) := [(2,0),(2,14),(2,0),(2,13),(2,13),(3,25),(2,15),(2,13),(2,15),(2,16),(3,25),(2,14),(2,13),(2,20),(2,14),(2,19),(2,19),(2,19),(2,13),(2,17),(2,17),(2,22),(2,16),(2,14),(2,18),(2,14),(2,13),(2,18)]
def witness (i : Fin 28) : Nat×Nat := witnesses.getD i.val (2,0)
def occupied (n d : Nat) : Prop := ∃ k : Nat, 10^k ≤ n ∧ digit n k = d
def qualifies (n : Nat) : Prop :=
  0 < n ∧ ∀ d, occupied n d → ¬occupied (n^2) d ∧ ¬occupied (n^3) d

theorem leadingTable :
    ∀ i : Fin 28, let r := row i
      let p := head r
      let e := (witness i).1
      let z := (witness i).2
      0 < r.a →
      10^11 ≤ p ∧ digit p 11 = r.a ∧ digit p 10 = r.b ∧
      (e = 2 ∨ e = 3) ∧ 0 < p^e/10^z ∧
      ((p+1)^e-1)/10^z = p^e/10^z ∧
      (digit (p^e) z = r.a ∨ digit (p^e) z = r.b) := by decide +kernel

theorem trimmedPowerInterval {n j p e : Nat} (hd : n/10^j=p) (he : e ≠ 0) :
    p^e ≤ n^e/10^(j*e) ∧ n^e/10^(j*e) < (p+1)^e := by
  have hpos : 0 < (10:Nat)^j := Nat.pow_pos (by decide)
  have hlo : p*10^j ≤ n := (Nat.le_div_iff_mul_le hpos).mp (by rw [hd]; exact Nat.le_refl p)
  have hhi : n < (p+1)*10^j := (Nat.div_lt_iff_lt_mul hpos).mp (by rw [hd]; omega)
  have hlow := Nat.pow_le_pow_left hlo e
  have hhigh := Nat.pow_lt_pow_left hhi he
  rw [Nat.mul_pow, ← Nat.pow_mul] at hlow hhigh
  have ht : 0 < (10:Nat)^(j*e) := Nat.pow_pos (by decide)
  exact ⟨(Nat.le_div_iff_mul_le ht).mpr hlow, (Nat.div_lt_iff_lt_mul ht).mpr hhigh⟩

theorem liftDigit {n j p k : Nat} (h : n/10^j=p) (hs : 10^k ≤ p) :
    occupied n (digit p k) := by
  refine ⟨j+k,?_,?_⟩
  · have hh : (10:Nat)^k*10^j ≤ n := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp (by simpa only [h] using hs)
    rw [Nat.pow_add, Nat.mul_comm]
    exact hh
  · rw [← h]
    unfold digit
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Independently of the remaining lower digits or the total length, leading
twelve-digit alternation in any of the 26 positive orientations is impossible. -/
theorem noLeadingTwelve (i : Fin 28) (n j : Nat) (ha : 0 < (row i).a)
    (hp : n/10^j = head (row i)) : ¬ qualifies n := by
  intro hq
  let r := row i
  let p := head r
  let e := (witness i).1
  let z := (witness i).2
  let U := n^e/10^(j*e)
  obtain ⟨h11, hd1, hd2, hexp, hquot, hf, hbad⟩ := leadingTable i ha
  change 10^11 ≤ p at h11
  change digit p 11 = r.a at hd1
  change digit p 10 = r.b at hd2
  change e=2 ∨ e=3 at hexp
  change 0 < p^e/10^z at hquot
  change ((p+1)^e-1)/10^z = p^e/10^z at hf
  change digit (p^e) z = r.a ∨ digit (p^e) z = r.b at hbad
  have he : e ≠ 0 := by omega
  have hi := trimmedPowerInterval hp he
  change p^e ≤ U ∧ U < (p+1)^e at hi
  have hx : U ≤ (p+1)^e-1 := by omega
  have hL := Nat.div_le_div_right (c := 10^z) hi.1
  have hR := Nat.div_le_div_right (c := 10^z) hx
  rw [hf] at hR
  have hU : U/10^z = p^e/10^z := Nat.le_antisymm hR hL
  have hpos : 0 < U/10^z := hU.symm ▸ hquot
  have hsize : 10^z ≤ U := by
    have hh := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < (10:Nat)))).mp
      (show 1 ≤ U/10^z by omega)
    simpa only [Nat.one_mul] using hh
  have hocc := liftDigit (n := n^e) (j := j*e) (p := U) (k := z) rfl hsize
  have hdoc : digit U z = digit (p^e) z := by unfold digit; rw [hU]
  rw [hdoc] at hocc
  have haa : occupied n r.a := hd1 ▸ liftDigit hp h11
  have hbsize : 10^10 ≤ p := Nat.le_trans (by decide : (10:Nat)^10 ≤ 10^11) h11
  have hbb : occupied n r.b := hd2 ▸ liftDigit hp hbsize
  rcases hbad with h|h
  · rw [h] at hocc
    rcases hexp with he|he
    · rw [he] at hocc; exact (hq.2 _ haa).1 hocc
    · rw [he] at hocc; exact (hq.2 _ haa).2 hocc
  · rw [h] at hocc
    rcases hexp with he|he
    · rw [he] at hocc; exact (hq.2 _ hbb).1 hocc
    · rw [he] at hocc; exact (hq.2 _ hbb).2 hocc

#print axioms leadingTable
#print axioms trimmedPowerInterval
#print axioms liftDigit
#print axioms noLeadingTwelve
end A029790AltLead
