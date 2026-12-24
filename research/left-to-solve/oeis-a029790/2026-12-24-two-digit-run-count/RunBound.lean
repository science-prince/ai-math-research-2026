import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace TwoDigitRuns

def known : List ℕ :=
  [2,3,7,8,22,47,53,77,92,157,187,188,192,552,558,577,707,
   772,922,2522,8338,17177,66888,575757,929522,1717177,8888588]

def alphabets : List (List ℕ) :=
  [[0,7],[0,8],[1,2],[1,7],[1,8],[2,5],[2,6],[2,7],
   [3,8],[4,7],[5,7],[5,8],[6,8],[7,8]]

def bump (prev d : ℕ) : ℕ := if prev = d then 0 else 1
def runs (prev : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => bump prev d + runs d ds

def highBad (A : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, x => if x = 0 then false else A.contains (x%10) || highBad A f (x/10)
def digit (u k : ℕ) : ℕ := u / 10^k % 10
def lowOK (A : List ℕ) (p v : ℕ) : Bool :=
  !(A.contains ((v^2)/p%10)) && !(A.contains ((v^3)/p%10))
def endOK (A : List ℕ) (v d p : ℕ) : Bool :=
  (d == 0) || highBad A 64 ((v^2)/(p*10)) || highBad A 64 ((v^3)/(p*10)) || known.contains v

/-- Reject surviving paths when the depth limit runs out. -/
def walk (A : List ℕ) (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f+1, u, p, prev, r => A.all fun d =>
      let v := u + p*d
      let t := r + bump prev d
      if t ≤ cap then
        if lowOK A p v then endOK A v d p && walk A cap f v (p*10) d t else true
      else true

private theorem digit_mem (n k : ℕ) (h : 10^k ≤ n) :
    digit n k ∈ Nat.digits 10 n := by
  have i : k < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 h
  rw [digit, ← Nat.getD_digits n k (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem i]
  exact List.getElem_mem i

private theorem highBad_eq_false (A : List ℕ) (x : ℕ)
    (ha : ∀ a ∈ A, a ∉ Nat.digits 10 x) (i k : ℕ) :
    highBad A i (x/10^k) = false := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    by_cases hz : x/10^k = 0
    · simp [highBad,hz]
    have hs : 10^k ≤ x := by
      by_contra! h
      exact hz (Nat.div_eq_of_lt h)
    have hd : (x/10^k)%10 ∉ A := fun h => ha _ h (digit_mem x k hs)
    have hh : A.contains ((x/10^k)%10) = false := by simpa using hd
    simp only [highBad,hz,if_false,hh,Bool.false_or]
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
    exact ih _

private theorem digit_congr {u v k : ℕ} (h : u ≡ v [MOD 10^(k+1)]) :
    digit u k = digit v k := by
  unfold Nat.ModEq at h
  rw [pow_succ] at h
  simpa only [digit, Nat.mod_mul_right_div_self] using
    congrArg (fun x : ℕ => x / 10^k) h

private theorem pow_digit_mem {n v k y e : ℕ}
    (he : 1 ≤ e) (hn : 10^k ≤ n) (hex : n = v + 10^(k+1)*y) :
    digit (v^e) k ∈ Nat.digits 10 (n^e) := by
  have h : n ≡ v [MOD 10^(k+1)] := by
    unfold Nat.ModEq
    rw [hex, Nat.add_mul_mod_self_left]
  rw [← digit_congr (h.pow e)]
  exact digit_mem _ _ (hn.trans (by simpa using (Nat.pow_le_pow_right ((by positivity : 0 < 10^k).trans_le hn) he)))

theorem walk_sound (A : List ℕ) (cap n : ℕ)
    (ha : ∀ a ∈ A, a ∉ Nat.digits 10 (n^2) ∧ a ∉ Nat.digits 10 (n^3)) :
    ∀ (ds : List ℕ) (f u k prev r : ℕ),
      ds ≠ [] →
      (∀ d ∈ ds, d ∈ A) →
      ds.getLast? ≠ some 0 →
      k + ds.length ≤ (Nat.digits 10 n).length →
      n = u + 10^k * Nat.ofDigits 10 ds →
      r + runs prev ds ≤ cap →
      walk A cap f u (10^k) prev r = true →
      n ∈ known := by
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro f u k prev r _ hall hlast hlen hex hr hw
    cases f with
    | zero => simp [walk] at hw
    | succ f =>
      unfold walk at hw
      have hw := List.all_eq_true.mp hw d (hall d (by simp))
      let v := u + 10^k*d
      let t := r + bump prev d
      have htlen : t + runs d ds ≤ cap := by
        simpa only [t, runs, Nat.add_assoc] using hr
      have ht : t ≤ cap := by omega
      have hrepr : n = v + 10^(k+1)*Nat.ofDigits 10 ds := by
        rw [hex, Nat.ofDigits, pow_succ]
        dsimp [v]
        ring
      have hscale : 10^k ≤ n :=
        (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 (by simp only [List.length_cons] at hlen; omega)
      have h2 : digit (v^2) k ∉ A := fun h => (ha _ h).1 (pow_digit_mem (by decide) hscale hrepr)
      have h3 : digit (v^3) k ∉ A := fun h => (ha _ h).2 (pow_digit_mem (by decide) hscale hrepr)
      have hlo : lowOK A (10^k) v = true := by
        have hh2 : (v^2)/10^k%10 ∉ A := h2
        have hh3 : (v^3)/10^k%10 ∉ A := h3
        simp [lowOK,hh2,hh3]
      change (if t ≤ cap then (if lowOK A (10^k) v then endOK A v d (10^k) && walk A cap f v (10^k*10) d t else true) else true) = true at hw
      rw [if_pos ht, if_pos hlo, Bool.and_eq_true] at hw
      cases ds with
      | nil =>
        have dv : d ≠ 0 := by simpa using hlast
        have hv : n = v := by simpa [Nat.ofDigits] using hrepr
        have hv2 : highBad A 64 ((v^2)/(10^k*10)) = false := by
          rw [← hv, ← pow_succ]
          exact highBad_eq_false A (n^2) (fun a h => (ha a h).1) 64 (k+1)
        have hv3 : highBad A 64 ((v^3)/(10^k*10)) = false := by
          rw [← hv, ← pow_succ]
          exact highBad_eq_false A (n^3) (fun a h => (ha a h).2) 64 (k+1)
        have hm : v ∈ known := by simpa [endOK,dv,hv2,hv3] using hw.1
        simpa [← hv] using hm
      | cons e es =>
        apply ih f v (k+1) d t (by simp)
          (fun a ah => hall a (List.mem_cons_of_mem _ ah)) (by simpa using hlast)
          (by simpa [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlen)
          hrepr htlen (by simpa only [pow_succ] using hw.2)

theorem run_cert (A : List ℕ) (cap fuel n : ℕ)
    (h0 : n ≠ 0) (hall : ∀ d ∈ Nat.digits 10 n, d ∈ A)
    (ha : ∀ d ∈ A, d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3))
    (hr : runs 10 (Nat.digits 10 n) ≤ cap) (hw : walk A cap fuel 0 1 10 0 = true) :
    n ∈ known := by
  have hd : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h0
  have hl : (Nat.digits 10 n).getLast? ≠ some 0 := by
    rw [List.getLast?_eq_some_getLast hd, ne_eq, Option.some.injEq]
    exact Nat.getLast_digit_ne_zero 10 h0
  exact walk_sound A cap n ha _ fuel 0 0 10 0 hd hall hl (by simp)
    (by simp [Nat.ofDigits_digits]) (by simpa using hr) hw

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert07 : walk [0,7] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert08 : walk [0,8] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert12 : walk [1,2] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert17 : walk [1,7] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert18 : walk [1,8] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert25 : walk [2,5] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert26 : walk [2,6] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert27 : walk [2,7] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert38 : walk [3,8] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert47 : walk [4,7] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert57 : walk [5,7] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert58 : walk [5,8] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert68 : walk [6,8] 10 57 0 1 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cert78 : walk [7,8] 10 57 0 1 10 0 = true := by decide +kernel
theorem all_cert10 (A : List ℕ) (hA : A ∈ alphabets) : walk A 10 57 0 1 10 0 = true := by
  simp [alphabets] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert07
  · exact cert08
  · exact cert12
  · exact cert17
  · exact cert18
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert38
  · exact cert47
  · exact cert57
  · exact cert58
  · exact cert68
  · exact cert78

theorem exact_alphabet_scope_up_to_ten (n : ℕ)
    (hq : 0 < n ∧ ∀ d ∈ Nat.digits 10 n,
      d ∉ Nat.digits 10 (n^2) ∧ d ∉ Nat.digits 10 (n^3))
    (hA : (List.range 10).filter (fun d => (Nat.digits 10 n).contains d) ∈ alphabets)
    (hr : runs 10 (Nat.digits 10 n) ≤ 10) : n ∈ known := by
  let A := (List.range 10).filter (fun d => (Nat.digits 10 n).contains d)
  have himp (d : ℕ) : d ∈ Nat.digits 10 n ↔ d ∈ A := by
    simp only [A, List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun h => ⟨Nat.digits_lt_base (by decide) h, h⟩, And.right⟩
  exact run_cert A 10 57 n hq.1.ne' (fun d h => (himp d).mp h)
    (fun d h => hq.2 d ((himp d).mpr h)) hr (all_cert10 A hA)

#print axioms walk_sound
#print axioms run_cert
#print axioms cert07
#print axioms cert08
#print axioms cert12
#print axioms cert17
#print axioms cert18
#print axioms cert25
#print axioms cert26
#print axioms cert27
#print axioms cert38
#print axioms cert47
#print axioms cert57
#print axioms cert58
#print axioms cert68
#print axioms cert78
#print axioms exact_alphabet_scope_up_to_ten


end TwoDigitRuns
