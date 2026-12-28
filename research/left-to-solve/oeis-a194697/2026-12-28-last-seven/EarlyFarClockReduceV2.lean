import Lean

namespace Wider70EarlyFarClockReduce

def origin (U V w : Nat) : Nat := U+V+w
def northAge (n U V w : Nat) : Nat := n-(2*origin U V w-2)
def slantAge (n U V w : Nat) : Nat := n-2*(origin U V w+1)
def northCap (Q U V w : Nat) (e : Int) : Int := (Q:Int)-3*U-V-w+e+3
def slantCap (Q U V w : Nat) (e : Int) : Int := (Q:Int)-3*((U:Int)+V)-2*w+e-2

theorem top_north_closes {Q U V w : Nat} (sameWidth : w=Q)
    (fits : origin U V w+w≤2*Q) (wmin : 2≤w) (e : Int) (large : e≤4)
    (room : e≤3 ∨ 4≤w) : U=V ∧ northCap Q U V w e≤2*(w:Int)+2 := by
  simp only [origin,northCap] at *
  omega

theorem old_north_general_clock {Q U V w n : Nat}
    (fits : origin U V w+w≤2*Q) (wmin : 2≤w) (strict : w<Q) (clock : 10*Q≤n+7) :
    12≤northAge n U V w ∧ 2*w≤northAge n U V w := by
  simp only [origin,northAge] at *
  omega

theorem north_base_partition {Q U V w n : Nat} {i : Int} (small : 2≤w)
    (grid : (Q:Int)-3*U-V=2*(w:Int)*i) (clock : 2*Q≤n+8) :
    northCap Q U V w 1≤4 ∨
      (northCap Q U V w 1=(w:Int)+4 ∧ northCap Q U V w 1≤2*(w:Int)+2 ∧
      (V+2*w≤U → 10*w≤northAge n U V w+6)) ∨
      (3*(w:Int)<northCap Q U V w 1 ∧ 2*w≤northAge n U V w) := by
  unfold northCap northAge origin
  by_cases a : i≤0
  · have p:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤2*(w:Int)) a
    exact .inl (by omega)
  by_cases b : i=1
  · right;left
    rw [b,Int.mul_one] at grid
    exact ⟨by omega,by omega,fun _=>by omega⟩
  · right;right
    have p:=Int.mul_le_mul_of_nonneg_left (by omega : (2:Int)≤i) (by omega : 0≤2*(w:Int))
    exact ⟨by omega,by omega⟩

theorem north_offset_partition {Q U V w n : Nat} {i : Int} (large : 8≤w)
    (grid : (Q:Int)-3*U-V=2*(w:Int)*i) (clock : 10*Q≤n+7)
    (fits : origin U V w+w≤2*Q) :
    northCap Q U V w 4≤4 ∨
      (northCap Q U V w 4=(w:Int)+7 ∧ northCap Q U V w 4≤2*(w:Int)+2 ∧
      (V+2*w≤U → 73*w-4≤northAge n U V w)) ∨
      (3*(w:Int)<northCap Q U V w 4 ∧ 2*w≤northAge n U V w) := by
  simp only [origin] at fits
  unfold northCap northAge origin
  by_cases a : i≤0
  · have p:=Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤2*(w:Int)) a
    exact .inl (by omega)
  by_cases b : i=1
  · right;left
    rw [b,Int.mul_one] at grid
    exact ⟨by omega,by omega,fun _=>by omega⟩
  · right;right
    have p:=Int.mul_le_mul_of_nonneg_left (by omega : (2:Int)≤i) (by omega : 0≤2*(w:Int))
    exact ⟨by omega,by omega⟩

theorem pow_two_avoids_three (k : Nat) : ¬3∣(2:Nat)^k := by
  have P : (2:Nat)^k%3=1 ∨ (2:Nat)^k%3=2 := by
    induction k with
    | zero => decide
    | succ k IH =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases IH with A|A <;> rw [A] <;> decide
  intro D
  have z := Nat.mod_eq_zero_of_dvd D
  omega

theorem top_slant_closes {Q U V w : Nat} (sameWidth : w=Q)
    (fits : origin U V w+w≤2*Q) (wmin : 2≤w) (e : Int) (large : e≤4) :
    slantCap Q U V w e≤(w:Int)+3 := by
  simp only [origin,slantCap] at *
  omega

theorem slant_late_full {Q U V w n : Nat} {i : Int} {e : Int}
    (pow : ∃k,Q=2^k) (small : 2≤w) (phase : 2<i) (offset : 1≤e)
    (grid : (Q:Int)-3*((U:Int)+V)=2*(w:Int)*i) (clock : 2*Q≤n+8) :
    4*(w:Int)≤slantCap Q U V w e ∧ 2*w≤slantAge n U V w := by
  have noThree : i ≠ 3 := by
    rintro rfl
    obtain ⟨k,Z⟩:=pow
    have x : 3∣Q := ⟨U+V+2*w,by omega⟩
    rw [Z] at x
    exact pow_two_avoids_three k x
  have cap:=Int.mul_le_mul_of_nonneg_left (by omega : (4:Int)≤i) (by omega : 0≤2*(w:Int))
  unfold slantCap slantAge origin
  exact ⟨by omega,by omega⟩

theorem slant_base_partition {Q U V w n : Nat} {i : Int}
    (pow : ∃k,Q=2^k) (small : 2≤w)
    (grid : (Q:Int)-3*((U:Int)+V)=2*(w:Int)*i) (clock : 2*Q≤n+8) :
    slantCap Q U V w 1≤(w:Int)+3 ∨
      (slantCap Q U V w 1=2*(w:Int)-1 ∧ 6*w≤slantAge n U V w+10) ∨
      (4*(w:Int)≤slantCap Q U V w 1 ∧ 2*w≤slantAge n U V w) := by
  rcases Int.lt_trichotomy i 2 with lo|mid|hi
  · have cap:=Int.mul_le_mul_of_nonneg_left (by omega : i≤1) (by omega : 0≤2*(w:Int))
    unfold slantCap
    exact .inl (by omega)
  · subst i
    unfold slantCap slantAge origin
    exact .inr (.inl ⟨by omega,by omega⟩)
  · exact .inr (.inr (slant_late_full pow small hi (by decide) grid clock))

theorem slant_offset_partition {Q U V w n : Nat} {i : Int}
    (pow : ∃k,Q=2^k) (small : 2≤w)
    (grid : (Q:Int)-3*((U:Int)+V)=2*(w:Int)*i) (clock : 10*Q≤n+7) :
    slantCap Q U V w 4≤(w:Int)+3 ∨
      (slantCap Q U V w 4=2*(w:Int)+2 ∧
        (38*w-7≤slantAge n U V w ∨ (U=0 ∧ V=0 ∧ 38*w≤slantAge n U V w+9))) ∨
      (4*(w:Int)≤slantCap Q U V w 4 ∧ 2*w≤slantAge n U V w) := by
  rcases Int.lt_trichotomy i 2 with lo|mid|hi
  · have cap:=Int.mul_le_mul_of_nonneg_left (by omega : i≤1) (by omega : 0≤2*(w:Int))
    unfold slantCap
    exact .inl (by omega)
  · subst i
    unfold slantCap slantAge origin
    right;left
    refine ⟨by omega,?_⟩
    by_cases central : U=0 ∧ V=0
    · exact .inr ⟨central.1,central.2,by omega⟩
    · exact .inl (by omega)
  · exact .inr (.inr (slant_late_full pow small hi (by decide) grid (by omega)))

end Wider70EarlyFarClockReduce

#print axioms Wider70EarlyFarClockReduce.top_north_closes
#print axioms Wider70EarlyFarClockReduce.old_north_general_clock
#print axioms Wider70EarlyFarClockReduce.north_base_partition
#print axioms Wider70EarlyFarClockReduce.north_offset_partition
#print axioms Wider70EarlyFarClockReduce.pow_two_avoids_three
#print axioms Wider70EarlyFarClockReduce.top_slant_closes
#print axioms Wider70EarlyFarClockReduce.slant_base_partition
#print axioms Wider70EarlyFarClockReduce.slant_offset_partition
