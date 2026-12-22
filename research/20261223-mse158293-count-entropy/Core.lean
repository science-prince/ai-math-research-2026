import Lean

namespace Count158293

def corr (x : Int) : Int :=
  if x % 2 = 1 then 1 else if x % 4 = 0 then 2 else 0

def step (x : Int) : Int := (3*x+corr x)/2
def odd (x : Int) : Int := x%2
def tag (x : Int) : Int := if x%4=3 then 1 else if x%4=1 then -1 else 0
def centered (x : Int) : Int := 3 * odd x - 2

theorem step_affine (x : Int) : 2*step x = 3*x+corr x := by
  unfold step corr
  split <;> (try split) <;> omega

theorem step_parity (x : Int) : odd (step x) = if x%4=1 then 0 else 1 := by
  unfold step corr odd
  by_cases h : x % 4 = 1 <;> simp only [h, if_true, if_false] <;>
    split <;> (try split) <;> omega

theorem edge_transfer (x : Int) : 2*odd (step x)+odd x = 2+tag x := by
  rw [step_parity]
  unfold odd tag
  split <;> split <;> (try split) <;> omega

theorem centered_edge_transfer (x : Int) : 2*centered (step x)+centered x = 3*tag x := by
  unfold centered
  have h := edge_transfer x
  omega

def block (g : Int → Int) : Nat → Int → Int
  | 0, _ => 0
  | n+1, x => g x + block g n (step x)

def iter : Nat → Int → Int
  | 0, x => x
  | n+1, x => iter n (step x)

theorem block_centered (x : Int) (L : Nat) :
    block centered L x + 2*(odd (iter L x)-odd x) = block tag L x := by
  induction L generalizing x with
  | zero => simp [block, iter]
  | succ L ih =>
    have h := ih (step x)
    have he := edge_transfer x
    simp only [block, iter, centered]
    omega

def valid : List Bool → Prop
  | [] => True
  | [_] => True
  | b :: c :: w => (b = true ∨ c = true) ∧ valid (c :: w)

def enc : List Bool → List Bool
  | [] => []
  | [false] => []
  | [true] => [false]
  | false :: b :: w => true :: enc (b :: w)
  | true :: b :: w => false :: true :: enc (b :: w)

def dec : List Bool → Option (List Bool)
  | [] => some [false]
  | true :: w => (dec w).map (false :: ·)
  | [false] => some [true]
  | false :: true :: w => (dec w).map (true :: ·)
  | false :: false :: _ => none

theorem enc_dec_inverse (w : List Bool) (hw : w ≠ []) : dec (enc w) = some w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => cases a <;> decide
    | cons b w =>
      have h := ih (by simp)
      cases a <;> simp [enc, dec, h]

theorem enc_inj {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) (h : enc u = enc v) :
    u = v := by
  have hd := congrArg dec h
  rw [enc_dec_inverse u hu, enc_dec_inverse v hv] at hd
  exact Option.some.inj hd

def trues : List Bool → Nat
  | [] => 0
  | a :: w => (if a then 1 else 0) + trues w

def falses : List Bool → Nat
  | [] => 0
  | a :: w => (if a then 0 else 1) + falses w

theorem bits_total (w : List Bool) : trues w + falses w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [trues, falses] <;> omega

theorem gap_counts (w : List Bool) (h : w ≠ []) :
    trues (enc w) + 1 = w.length ∧ falses (enc w) = trues w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => cases a <;> decide
    | cons b w =>
      have hi := ih (by simp)
      cases a <;> simp [enc, trues, falses] at hi ⊢ <;> omega

theorem gap_valid (w : List Bool) (h : w ≠ []) : valid (enc w) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => cases a <;> simp [enc,valid]
    | cons b w =>
      have ht := ih (by simp)
      cases a <;> cases z : enc (b :: w) <;> simp [enc, z, valid] at * <;> assumption

theorem gap_surj (w : List Bool) (h : valid w) :
    ∃ b : List Bool, b ≠ [] ∧ enc b = w := by
  induction w using dec.induct with
  | case1 => exact ⟨[false], by decide, rfl⟩
  | case2 w ih =>
    have ht : valid w := by cases w <;> simp_all [valid]
    obtain ⟨b,hb,he⟩ := ih ht
    cases b with
    | nil => contradiction
    | cons a b => exact ⟨false :: a :: b, by simp, by simp [enc,he]⟩
  | case3 => exact ⟨[true], by decide, rfl⟩
  | case4 w ih =>
    have ht : valid w := by
      cases w with
      | nil => trivial
      | cons a w =>
        cases w <;> simp_all [valid]
    obtain ⟨b,hb,he⟩ := ih ht
    cases b with
    | nil => contradiction
    | cons a b => exact ⟨true :: a :: b, by simp, by simp [enc,he]⟩
  | case5 w => simp [valid] at h

def endsOdd : List Bool → Bool
  | [] => false
  | [a] => a
  | _ :: a :: w => endsOdd (a :: w)

def lastGap : List Bool → Bool
  | [] => false
  | [a] => a
  | _ :: a :: w => lastGap (a :: w)

theorem gap_last (w : List Bool) (h : w ≠ []) (hn : enc w ≠ []) :
    endsOdd (enc w) = !(lastGap w) := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil =>
      cases a <;> simp_all [enc, endsOdd, lastGap]
    | cons b w =>
      have ht : b :: w ≠ [] := by simp
      have he := ih ht
      cases hz : enc (b :: w) with
      | nil =>
        have h' : b :: w = [false] := enc_inj ht (by simp) (by simp [hz,enc])
        cases h'
        cases a <;> decide
      | cons c v =>
        have hv : c :: v ≠ [] := by simp
        have hq := he (by simp [hz])
        cases a <;> simpa [enc,hz,endsOdd,lastGap] using hq

theorem cycle_eqs :
    3*(-28 : Int)+2*19=2*(-23) ∧
    3*(-23 : Int)+19=2*(-25) ∧
    3*(-25 : Int)+19=2*(-28) ∧ 19%2=1 := by decide

theorem cycle_mod_four :
    (-28 : Int)%4=(19*0)%4 ∧ (-23 : Int)%4=(19*3)%4 ∧ (-25 : Int)%4=(19*1)%4 := by decide

def B : Nat → Nat → Nat
  | 0,k => if k=0 then 1 else 0
  | _m+1,0 => 1
  | m+1,k+1 => B m k + B m (k+1)

theorem type_pascal (k e : Nat) : B (k+1) (e+1) = B k e + B k (e+1) := rfl
theorem end_odd_subset (k e : Nat) : B k e ≤ B (k+1) e := by
  cases e with
  | zero => simp [B]; cases k <;> simp [B]
  | succ e => rw [type_pascal]; omega

def typeNumerator (k e : Nat) : Nat := B (k+1) e + B k e

theorem type_numerator_bounds (k e : Nat) :
    B (k+1) e ≤ typeNumerator k e ∧ typeNumerator k e ≤ 2*B (k+1) e := by
  have h := end_odd_subset k e
  unfold typeNumerator
  omega


def bwords : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bwords n).map (false::·) ++ (bwords n).map (true::·)

def countBits (n k : Nat) : Nat :=
  (bwords n).countP (fun w => trues w == k)

theorem countBits_zero (n : Nat) : countBits n 0 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simpa [countBits,bwords,List.countP_append,List.countP_map,Function.comp_def,trues,Nat.add_comm 1] using ih

theorem countBits_succ (n k : Nat) :
    countBits (n+1) (k+1) = countBits n k + countBits n (k+1) := by
  simp [countBits,bwords,List.countP_append,List.countP_map,Function.comp_def,trues,
    Nat.add_comm 1]
  exact Nat.add_comm _ _

theorem countBits_binomial (n k : Nat) : countBits n k = B n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [countBits,bwords,B,trues]
  | succ n ih =>
    cases k with
    | zero => simpa [B] using countBits_zero (n+1)
    | succ k => rw [countBits_succ, ih, ih, type_pascal]

theorem type_eligibility (w : List Bool) (h : valid w) : falses w ≤ trues w + 1 := by
  obtain ⟨b, hb, he⟩ := gap_surj w h
  have hcount := gap_counts b hb
  rw [he] at hcount
  have ht := bits_total b
  omega

end Count158293

#print axioms Count158293.step_affine
#print axioms Count158293.step_parity
#print axioms Count158293.edge_transfer
#print axioms Count158293.centered_edge_transfer
#print axioms Count158293.block_centered
#print axioms Count158293.enc_dec_inverse
#print axioms Count158293.enc_inj
#print axioms Count158293.bits_total
#print axioms Count158293.gap_counts
#print axioms Count158293.gap_valid
#print axioms Count158293.gap_surj
#print axioms Count158293.gap_last
#print axioms Count158293.cycle_eqs
#print axioms Count158293.cycle_mod_four
#print axioms Count158293.type_pascal
#print axioms Count158293.end_odd_subset
#print axioms Count158293.type_numerator_bounds
#print axioms Count158293.countBits_zero
#print axioms Count158293.countBits_succ
#print axioms Count158293.countBits_binomial
#print axioms Count158293.type_eligibility
