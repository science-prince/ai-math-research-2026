import Init
namespace Upper
inductive Carry where | a | b | c
open Carry
def inp (p : Nat → Nat) (j : Nat) : List Bool → Nat
  | [] => 1
  | false::l => inp p (j+1) l
  | true::l => p j * inp p j l

def out (p : Nat → Nat) (k : Nat) (s : Carry) : List Bool → Nat
  | [] => match s with | a => 1 | b => p k | c => p (k+1)
  | false::l => match s with
    | a => out p (k+1) a l
    | b => p k * out p k a l
    | c => out p (k+1) b l
  | true::l => match s with
    | a => p k * out p k b l
    | b => out p (k+1) c l
    | c => p k * out p k c l

def pot (p : Nat → Nat) (j k : Nat) (s : Carry) :=
  match s with
  | a => 9^(k-j)
  | b => p k * 9^(k-j-1)
  | c => p (k+1) * 9^(k-j-1)
def good (j k : Nat) (s : Carry) :=
  1 ≤ j ∧ 1 ≤ k ∧ match s with | c => k+1 ≤ 2*j | _ => k+2 ≤ 2*j

structure Hyp (p : Nat → Nat) : Prop where
  mono : ∀ i j, 1 ≤ i → i ≤ j → p i ≤ p j
  double : ∀ i, 1 ≤ i → p (2*i) ≤ 3*p i
  one : p 1 = 2
  two : p 2 = 3
  three : p 3 = 5
  four : p 4 = 7
  six : p 6 = 13

variable {p : Nat → Nat} (h : Hyp p)
include h
theorem aa (j k : Nat) (g : good j k a) :
    p k * pot p j k b ≤ pot p j k a * (p j)^2 := by
  simp only [good,pot] at *
  by_cases d : k ≤ j
  · have u := h.mono k j g.2.1 d
    simp only [Nat.sub_eq_zero_of_le d, Nat.zero_sub, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.pow_two]
    exact Nat.mul_le_mul u u
  · have u := Nat.le_trans (h.mono k (2*j) g.2.1 (by omega)) (h.double j g.1)
    rw [show k-j = (k-j-1)+1 by omega] -- avoid rewriting the smaller exponent
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    have m := Nat.mul_le_mul_right (9^(k-j-1)) (Nat.mul_le_mul u u)
    rw [← Nat.mul_assoc]
    refine Nat.le_trans m ?_
    simp only [Nat.pow_zero, Nat.one_mul]
    change _ ≤ 9^(k-j-1) * (3*3) * (p j*p j)
    exact Nat.le_of_eq (by ac_rfl)

theorem bb (j k : Nat) (g : good j k b) :
    pot p j (k+1) c ≤ pot p j k b * (p j)^2 := by
  simp only [good,pot] at *
  rw [show k+1-j-1=k-j by omega]
  have sm : p (k+1+1) ≤ 3*p k := by
    by_cases q : k=1
    · rw [q]; change p 3 ≤ 3*p 1; rw [h.three,h.one]; decide
    exact Nat.le_trans (h.mono _ (2*k) (by omega) (by omega)) (h.double k g.2.1)
  by_cases d : k ≤ j
  · have u := h.mono 2 j (by decide) (by omega)
    rw [h.two] at u
    have w : 3 ≤ p j ^ 2 := by rw [Nat.pow_two]; exact Nat.le_trans (by decide : 3≤3*3) (Nat.mul_le_mul u u)
    simp only [Nat.sub_eq_zero_of_le d,Nat.zero_sub,Nat.pow_zero,Nat.mul_one]
    rw [Nat.mul_comm]
    exact Nat.le_trans sm (Nat.mul_le_mul_right _ w)
  · have w : p (k+1+1)*9 ≤ p k * p j ^ 2 := by
      by_cases q : j=3
      · have b : k=4 := by omega
        rw [q,b]; change p 6*9 ≤ p 4*p 3^2; rw [h.six,h.four,h.three]; decide
      have u := h.mono 4 j (by decide) (by omega)
      rw [h.four] at u
      have lo : 3*9 ≤ p j ^ 2 := by rw [Nat.pow_two]; exact Nat.le_trans (by decide : 3*9≤7*7) (Nat.mul_le_mul u u)
      rw [Nat.mul_comm _ (p j ^ 2)]
      have t := Nat.mul_le_mul_right (p k) lo
      exact Nat.le_trans (Nat.mul_le_mul_right 9 sm) (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) t)
    rw [show k-j=(k-j-1)+1 by omega]
    simp only [Nat.add_sub_cancel,Nat.pow_succ]
    rw [Nat.mul_comm (9^(k-j-1)), ← Nat.mul_assoc, Nat.mul_right_comm (p k)]
    exact Nat.mul_le_mul_right _ w

theorem cc (j k : Nat) (g : good j k c) : p k ≤ p j ^ 2 := by
  simp only [good] at g
  by_cases u : j=1
  · rw [show k=1 by omega,u,h.one]; decide
  have m := h.mono 2 j (by decide) (by omega)
  rw [h.two] at m
  rw [Nat.pow_two]
  exact Nat.le_trans (h.mono _ (2*j) g.2.1 (by omega))
    (Nat.le_trans (h.double j g.1) (Nat.mul_le_mul_right _ m))

theorem bound (l : List Bool) (j k : Nat) (s : Carry) (g : good j k s) :
    out p k s l ≤ pot p j k s * (inp p j l)^2 := by
  induction l generalizing j k s with
  | nil =>
    cases s <;> simp only [out,inp,pot,Nat.one_pow,Nat.mul_one]
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by decide))
    · exact Nat.le_mul_of_pos_right _ (by exact Nat.pow_pos (by decide))
  | cons t l ih =>
    have mm (k' j' : Nat) (s' : Carry) (g' : good j' k' s') (a b d : Nat)
        (m : a * pot p j' k' s' ≤ b * d^2) :
        a*out p k' s' l ≤ b*(d*inp p j' l)^2 := by
      refine Nat.le_trans (Nat.mul_le_mul_left a (ih j' k' s' g')) ?_
      rw [← Nat.mul_assoc,Nat.mul_pow,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ m
    cases t <;> cases s <;> simp only [out,inp,good] at *
    · have q := ih (j+1) (k+1) a (by omega)
      simpa only [pot,Nat.add_sub_add_right] using q
    · have q := Nat.mul_le_mul_left (p k) (ih (j+1) k a (by omega))
      simpa only [pot,←Nat.sub_sub,← Nat.mul_assoc] using q
    · have q := ih (j+1) (k+1) b (by omega)
      simpa only [pot,Nat.add_sub_add_right] using q
    · exact mm k j b (by omega) _ _ _ (aa h j k g)
    · simpa only [Nat.one_mul] using mm (k+1) j c (by omega) 1 (pot p j k b) (p j)
        (by rw [Nat.one_mul]; exact bb h j k g)
    · exact mm k j c g _ _ _ (by rw [Nat.mul_comm (p k)]; exact Nat.mul_le_mul_left _ (cc h j k g))

theorem upper (l : List Bool) :
    4 * out p 1 c l ≤ 3 * (inp p 1 (true::l))^2 := by
  have v := bound h l 1 1 c (by unfold good; simp)
  simp only [pot,inp, h.one,show 1+1=2 from rfl,h.two] at *
  rw [Nat.mul_pow,←Nat.mul_assoc,Nat.mul_comm 3, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ v

omit h
def val : List Bool → Nat
 | [] => 0
 | false::l => 2*val l
 | true::l => 2*val l+1
def num : Carry → Nat | a => 0 | b => 1 | c => 2
def bits (s : Carry) : List Bool → List Bool
 | [] => match s with | a => [] | b => [true] | c => [false,true]
 | false::l => match s with
   | a => false::bits a l
   | b => true::bits a l
   | c => false::bits b l
 | true::l => match s with
   | a => true::bits b l
   | b => false::bits c l
   | c => true::bits c l
theorem bitsVal (s : Carry) (l : List Bool) : val (bits s l) = 3*val l + num s := by
  induction l generalizing s with
  | nil => cases s <;> rfl
  | cons t l ih => cases t <;> cases s <;> simp only [bits,val,ih,num] <;> omega
theorem bitsWeight (s : Carry) (l : List Bool) (k : Nat) :
    inp p k (bits s l) = out p k s l := by
  induction l generalizing s k with
  | nil => cases s <;> simp [inp,out,bits]
  | cons t l ih => cases t <;> cases s <;> simp only [bits,inp,out,ih]

def move : List Bool → List Bool
 | [] => []
 | false::l => l
 | true::l => bits c l
theorem value (l : List Bool) :
    val (move l) = if val l % 2 = 0 then val l / 2 else (3*val l+1)/2 := by
  match l with
  | [] => rfl
  | false::s => split <;> simp only [move,val] at * <;> omega
  | true::s => split <;> simp only [move,val,bitsVal,num] at * <;> omega

include h
theorem shift (j : Nat) (hj : 1 ≤ j) (l : List Bool) : inp p j l ≤ inp p (j+1) l := by
  induction l generalizing j with
  | nil => exact Nat.le_refl _
  | cons t l ih =>
    cases t <;> simp only [inp]
    · exact ih _ (by omega)
    · exact Nat.mul_le_mul (h.mono _ _ hj (by omega)) (ih _ hj)
theorem global (l : List Bool) (hn : 2 ≤ inp p 1 l) :
    4 * inp p 1 (move l) ≤ 3 * (inp p 1 l)^2 := by
  match l with
  | [] => simp [inp] at hn
  | false::s =>
    simp only [inp,move] at *
    have w := Nat.mul_le_mul_right (inp p 2 s) hn
    have v := shift h 1 (by decide) s
    rw [Nat.pow_two]; simp only [show 1+1=2 from rfl] at *; omega
  | true::s => rw [move,bitsWeight]; exact upper h s

omit h
theorem zeros (j m : Nat) (l : List Bool) :
    inp p j (List.replicate m false ++ l) = inp p (j+m) l := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,inp,ih]
    rw [show j+1+m=j+(m+1) by omega]

def witness (m : Nat) := true::false::false::(List.replicate m false ++ [true])
include h
theorem sharp (m : Nat) :
    inp p 1 (witness m) = 2*p (3+m) ∧
    inp p 1 (move (witness m)) = 3*p (2+m)^2 := by
  have za (l : List Bool) : bits a (List.replicate m false ++ l) =
      List.replicate m false ++ bits a l := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ,bits,ih]
  simp only [witness,move,bits,za,inp,zeros,h.one,h.two,Nat.mul_one,Nat.pow_two]
  try simp
end Upper
#print axioms Upper.value
#print axioms Upper.global
#print axioms Upper.sharp
