import Lean

namespace A029790AltCarry

/-! Finite signed carry certificate for both orientations of each registered
two-digit alphabet. This is a necessary condition on alternating blocks;
it does not assert that the unrestricted official theorem is solved. -/

structure Row where
  a : Nat
  b : Nat
  d : Nat
  q : Nat

def rows : List Row := [
  ⟨0, 7, 99, 70⟩,
  ⟨7, 0, 99, 7⟩,
  ⟨0, 8, 99, 80⟩,
  ⟨8, 0, 99, 8⟩,
  ⟨1, 2, 33, 7⟩,
  ⟨2, 1, 33, 4⟩,
  ⟨1, 7, 99, 71⟩,
  ⟨7, 1, 99, 17⟩,
  ⟨1, 8, 11, 9⟩,
  ⟨8, 1, 11, 2⟩,
  ⟨2, 5, 99, 52⟩,
  ⟨5, 2, 99, 25⟩,
  ⟨2, 6, 99, 62⟩,
  ⟨6, 2, 99, 26⟩,
  ⟨2, 7, 11, 8⟩,
  ⟨7, 2, 11, 3⟩,
  ⟨3, 8, 99, 83⟩,
  ⟨8, 3, 99, 38⟩,
  ⟨4, 7, 99, 74⟩,
  ⟨7, 4, 99, 47⟩,
  ⟨5, 7, 33, 25⟩,
  ⟨7, 5, 33, 19⟩,
  ⟨5, 8, 99, 85⟩,
  ⟨8, 5, 99, 58⟩,
  ⟨6, 8, 99, 86⟩,
  ⟨8, 6, 99, 68⟩,
  ⟨7, 8, 33, 29⟩,
  ⟨8, 7, 33, 26⟩
]

def row (i : Fin 28) : Row := rows.getD i.val ⟨0, 7, 99, 70⟩
def digit (n i : Nat) : Nat := n / 10^i % 10
def off (r : Row) : Int := (-((r.q : Int)^2)) % (r.d : Int)
def radius (r : Row) : Int := max (r.q : Int) ((r.d : Int) - r.q)
def lower (r : Row) : Int := -(radius r)^2
def top (r : Row) : Int := (r.d : Int)^2
def inv (r : Row) : Int := if r.d = 11 then 537190082644628099173553719 else if r.d = 33 then 281910009182736455463728191 else 586878889909192939495969799
def block (r : Row) (s : Int) : Nat := ((s * inv r) % (10 : Int)^27).toNat
def carry (r : Row) (k : Nat) : Int := off r + (r.d : Int) * ((k : Int) - 99)


def scanB (a b : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, x => (x%10 == a || x%10 == b) || scanB a b f (x/10)

private theorem scanB_sound (a b : Nat) :
    ∀ f x : Nat, scanB a b f x = true →
      ∃ j < f, digit x j = a ∨ digit x j = b := by
  intro f
  induction f with
  | zero => simp [scanB]
  | succ f ih =>
    intro x h
    change (_ || _) = true at h
    rcases Bool.or_eq_true_iff.mp h with here | later
    · have hw : x % 10 = a ∨ x % 10 = b := by simpa using here
      exact ⟨0, Nat.zero_lt_succ _, by simpa [digit] using hw⟩
    · obtain ⟨j,hj,hd⟩ := ih (x/10) later
      have he : digit (x/10) j = digit x (j+1) := by
        unfold digit
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 10]
      rw [he] at hd
      exact ⟨j+1, Nat.succ_lt_succ hj, hd⟩

def certRow (r : Row) : Bool := (List.range 199).all fun k =>
  let s := carry r k
  if lower r ≤ s ∧ s < top r then scanB r.a r.b 27 (block r s) else true

def certChunk (a : Nat) : Bool :=
  (List.range 7).all fun k => certRow (rows.getD (7*a+k) ⟨0,7,99,70⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem certChunk0 : certChunk 0 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem certChunk1 : certChunk 1 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem certChunk2 : certChunk 2 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem certChunk3 : certChunk 3 = true := by decide +kernel

private theorem certRow_all (i : Fin 28) : certRow (row i) = true := by
  let q := i.val / 7
  let r := i.val % 7
  have hlt := i.isLt
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by dsimp [q]; omega
  have hc : certChunk q = true := by
    rcases hq with h|h|h|h
    · rw [h]; exact certChunk0
    · rw [h]; exact certChunk1
    · rw [h]; exact certChunk2
    · rw [h]; exact certChunk3
  have h := List.all_eq_true.mp hc r (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 7*q+r = i.val := by
    dsimp [q,r]
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _
  change certRow (rows.getD (7*q+r) ⟨0,7,99,70⟩) = true at h
  simpa only [eq,row] using h

theorem table (i : Fin 28) (k : Fin 199) (hlo : lower (row i) ≤ carry (row i) k.val)
    (hhi : carry (row i) k.val < top (row i)) :
    ∃ z < 27, digit (block (row i) (carry (row i) k.val)) z = (row i).a ∨
              digit (block (row i) (carry (row i) k.val)) z = (row i).b := by
  have h := List.all_eq_true.mp (certRow_all i) k.val (List.mem_range.mpr k.isLt)
  change (if lower (row i) ≤ carry (row i) k.val ∧ carry (row i) k.val < top (row i) then _ else true) = true at h
  rw [if_pos ⟨hlo,hhi⟩] at h
  exact scanB_sound _ _ _ _ h

theorem parameters :
    ∀ i : Fin 28, let r := row i
      r.a < 10 ∧ r.b < 10 ∧ r.a ≠ r.b ∧ 0 < r.d ∧ 0 < r.q ∧ r.q < r.d ∧
      r.d ∣ 99 ∧ r.d * (r.a + 10*r.b) = 99*r.q ∧
      off r - (r.d : Int)*99 ≤ lower r ∧ top r ≤ off r + (r.d : Int)*99 ∧
      (10 : Int)^27 ∣ top r * inv r + 1 := by decide

theorem certified (i : Fin 28) (s : Int)
    (hlo : lower (row i) ≤ s) (hhi : s < top (row i))
    (hc : ((row i).d : Int) ∣ s + ((row i).q : Int)^2) :
    ∃ j < 27, digit (block (row i) s) j = (row i).a ∨
              digit (block (row i) s) j = (row i).b := by
  let r := row i
  have facts := parameters i
  change lower r ≤ s at hlo
  change s < top r at hhi
  change (r.d : Int) ∣ s + (r.q : Int)^2 at hc
  have hd : (0 : Int) < r.d := Int.ofNat_lt.mpr facts.2.2.2.1
  have hf : s % (r.d : Int) = off r := by
    unfold off
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    exact Int.emod_eq_zero_of_dvd (by simpa using hc)
  let t := s / (r.d : Int)
  have hrep : s = off r + (r.d : Int)*t := by
    have hh := Int.emod_add_mul_ediv s (r.d : Int)
    rw [hf] at hh
    exact hh.symm
  have ll : off r - (r.d : Int)*99 ≤ lower r := facts.2.2.2.2.2.2.2.2.1
  have uu : top r ≤ off r + (r.d : Int)*99 := facts.2.2.2.2.2.2.2.2.2.1
  have ml : (r.d : Int)*(-99) ≤ (r.d : Int)*t := by
    have nn : (r.d : Int)*(-99) = -((r.d : Int)*99) := by grind
    rw [nn]
    omega
  have mu : (r.d : Int)*t < (r.d : Int)*99 := by omega
  have tl := Int.le_of_mul_le_mul_left ml hd
  have tu := Int.lt_of_mul_lt_mul_left mu (Int.le_of_lt hd)
  have hpos : 0 ≤ t + 99 := by omega
  have hfin : (t+99).toNat < 199 := by omega
  let k : Fin 199 := ⟨(t+99).toNat, hfin⟩
  have eqs : carry r k.val = s := by
    unfold carry
    dsimp only [k]
    rw [Int.toNat_of_nonneg hpos, show t+99-99=t by omega, ← hrep]
  have ll' : lower r ≤ carry r k.val := by rw [eqs]; exact hlo
  have uu' : carry r k.val < top r := by rw [eqs]; exact hhi
  have h := table i k ll' uu'
  change ∃ z < 27, digit (block r (carry r k.val)) z = r.a ∨
                  digit (block r (carry r k.val)) z = r.b at h
  rw [eqs] at h
  exact h

#print axioms certChunk0
#print axioms certChunk1
#print axioms certChunk2
#print axioms certChunk3
#print axioms table
#print axioms parameters
#print axioms certified

end A029790AltCarry
