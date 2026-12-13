import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_oeis_a365367
def f (x : ℚ) : ℚ := 5 / 3 * round x
end OMA.S_oeis_a365367

namespace OMA.R_oeis_a365367_R1
open OMA.S_oeis_a365367

lemma f_natCast (n : ℕ) : f (n : ℚ) = 5 / 3 * (n : ℚ) := by
  unfold f
  rw [round_natCast, Int.cast_natCast]

lemma f_floor (c : ℤ) (q : ℚ) (h1 : (c : ℚ) ≤ q + 1 / 2) (h2 : q + 1 / 2 < (c : ℚ) + 1) :
    f q = 5 / 3 * (c : ℚ) := by
  unfold f
  rw [round_eq, Int.floor_eq_iff.mpr ⟨h1, h2⟩]

lemma fin_int (n : ℕ) (x : ℚ) (m : ℤ) (hx : x = (m : ℚ)) (hm : (n : ℤ) < m) :
    x.den = 1 ∧ (n : ℚ) < x := by
  subst hx
  refine ⟨Rat.den_intCast m, ?_⟩
  exact_mod_cast hm

lemma chain1 (n : ℕ) : (f^[1]) (n : ℚ) = 5 / 3 * (n : ℚ) := by
  rw [show (f^[1]) (n : ℚ) = f (n : ℚ) from rfl, f_natCast]
end OMA.R_oeis_a365367_R1

namespace OMA.R_oeis_a365367_R1_H2_R2
open OMA.S_oeis_a365367 OMA.R_oeis_a365367_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∃ j < 12, 3 ∣ (fun n : ℕ => (5*n+1)/3)^[j] (n % (3^12))) →
  ∃ m : ℕ, (f^[m] n).den = 1 ∧ (n : ℚ) < f^[m] n

lemma translate (j r t : ℕ) :
    (fun n : ℕ => (5*n+1)/3)^[j] (r+3^j*t) = (fun n : ℕ => (5*n+1)/3)^[j] r + 5^j*t := by
  induction j generalizing r t with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (3:ℕ), mul_assoc]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [show 5*((fun n : ℕ => (5*n+1)/3)^[j] r+5^j*(3*t))+1 =
                (5*(fun n : ℕ => (5*n+1)/3)^[j] r+1) + 3*(5^(j+1)*t) by ring]
    omega

lemma orbit (j n : ℕ) : f^[j+1] (n : ℚ) = 5/3 * ((fun n : ℕ => (5*n+1)/3)^[j] n : ℕ) := by
  induction j with
  | zero => exact chain1 n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    let a := (fun n : ℕ => (5*n+1)/3)^[j] n
    apply f_floor ((fun n : ℕ => (5*n+1)/3) a : ℤ)
    · have h : 3*(fun n : ℕ => (5*n+1)/3) a ≤ 5*a+1 := by dsimp only; omega
      push_cast
      exact_mod_cast (by linarith [show (3:ℚ)*((fun n : ℕ => (5*n+1)/3) a : ℚ) ≤ 5*(a:ℚ)+1 by exact_mod_cast h] :
        ((fun n : ℕ => (5*n+1)/3) a : ℚ) ≤ 5/3*(a:ℚ)+1/2)
    · have h : 5*a+1 < 3*((fun n : ℕ => (5*n+1)/3) a +1) := by dsimp only; omega
      push_cast
      change 5/3*(a:ℚ)+1/2 < ((fun n : ℕ => (5*n+1)/3) a:ℚ)+1
      have hh : 5*(a:ℚ)+1 ≤ 3*(((fun n : ℕ => (5*n+1)/3) a:ℚ)+1)-1 := by
        have hz : 5*a+1+1 ≤ 3*((fun n : ℕ => (5*n+1)/3) a+1) := by omega
        exact (by have : 5*(a:ℚ)+1+1 ≤ 3*(((fun n : ℕ => (5*n+1)/3) a:ℚ)+1) := by exact_mod_cast hz
                  linarith)
      linarith

theorem bounded_hits : H1 := by
  rintro n hn ⟨j,hj,hit⟩
  have decomp : n = n%(3^12) + 3^j*(3*(3^(12-(j+1))*(n/3^12))) := by
    have he : 3^12 = 3^j*3*3^(12-(j+1)) := by
      rw [←pow_succ, ←pow_add]; congr 1; omega
    calc n = n%(3^12) + 3^12*(n/3^12) := (Nat.mod_add_div ..).symm
         _ = _ := by nth_rw 2 [he]; ring
  have hd : 3 ∣ (fun n : ℕ => (5*n+1)/3)^[j] n := by
    nth_rw 1 [decomp]
    rw [translate]
    exact dvd_add hit (by use 5^j*(3^(12-(j+1))*(n/3^12)); ring)
  obtain ⟨b,hb⟩ := hd
  have hg : n ≤ (fun n : ℕ => (5*n+1)/3)^[j] n := by
    clear hj hit hb decomp
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (by omega)
  refine ⟨j+1,fin_int _ _ (5*b) ?_ ?_⟩
  · rw [orbit, hb]; push_cast; ring
  · push_cast; omega
end OMA.R_oeis_a365367_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a365367_R1_H2_R2.H1 :=
  OMA.R_oeis_a365367_R1_H2_R2.bounded_hits

#print axioms OMA.solution
