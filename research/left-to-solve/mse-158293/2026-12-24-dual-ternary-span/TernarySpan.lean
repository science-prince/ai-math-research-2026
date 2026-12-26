import Init
namespace Ternary158293
def step (x : Nat) : Nat := (3*x + if x % 4 = 1 then 1 else 0) / 2
def inv (y : Nat) : Nat := (2*y + if y % 3 = 1 then 1 else 0) / 3
def good (y : Nat) : Prop := y % 2 = 0 ∨ y % 3 = 0
def it : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => step (it k x)

theorem inverse_on_step (x : Nat) : inv (step x) = x := by
  unfold inv step
  split <;> rename_i h <;> split <;> omega

theorem step_good (x : Nat) : good (step x) := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  unfold good step
  rcases h with h | h | h | h <;> split <;> omega

theorem step_on_inverse (y : Nat) (h : good y) : step (inv y) = y := by
  unfold good at h
  unfold step inv
  split <;> rename_i h' <;> split <;> omega

theorem one_scale (x t : Nat) : step (x + 4*t) = step x + 6*t := by
  unfold step
  split <;> rename_i h <;> split <;> omega

theorem step_strict (x y : Nat) (h : x < y) : step x < step y := by
  unfold step
  split <;> rename_i hx <;> split <;> omega

theorem from_one (x : Nat) (h : 0 < x) : x < step x := by
  by_cases h1 : x = 1
  · subst x; decide
  · unfold step; split <;> omega

theorem it_strict (k x y : Nat) (h : x < y) : it k x < it k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact step_strict _ _ ih

theorem it_zero (k : Nat) : it k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [it, ih, step]; decide

theorem scale (k x t : Nat) :
    it k (x + (2^(k+1))*t) = it k x + (2*3^k)*t := by
  induction k generalizing x t with
  | zero => simp [it]
  | succ k ih =>
    change step (it k (x + 2^(k+1+1)*t)) = step (it k x) + (2*3^(k+1))*t
    rw [Nat.pow_succ, Nat.mul_assoc, ih]
    rw [show 2*3^k*(2*t)=4*(3^k*t) by
      change 2*3^k*(2*t)=(2*2)*(3^k*t); ac_rfl]
    rw [one_scale]
    rw [Nat.pow_succ]
    change step (it k x) + (2*3)*(3^k*t) = step (it k x) + (2*(3^k*3))*t
    ac_rfl


theorem representative_bound (k r : Nat) (hr : r < 2^(k+1)) :
    it k r < 2*3^k := by
  have hs := scale k 0 1
  simp only [Nat.mul_one, Nat.zero_add, it_zero] at hs
  simpa only [hs] using it_strict k r (2^(k+1)) hr

theorem residue_range (k y : Nat) :
    (∃ x, it k x = y) ↔
      ∃ r, r < 2^(k+1) ∧ it k r = y % (2*3^k) := by
  let p := 2^(k+1)
  let m := 2*3^k
  have hp : 0 < p := Nat.pow_pos (by decide)
  change (∃ x, it k x = y) ↔ ∃ r, r < p ∧ it k r = y % m
  constructor
  · rintro ⟨x,rfl⟩
    let r := x % p
    let q := x / p
    have hs : it k x = it k r + m*q := by
      calc
        it k x = it k (r + p*q) := congrArg (it k) (Nat.mod_add_div x p).symm
        _ = _ := scale k r q
    refine ⟨r,Nat.mod_lt x hp,?_⟩
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (representative_bound k r (Nat.mod_lt x hp))]
  · rintro ⟨r,_,hr⟩
    refine ⟨r+p*(y/m),?_⟩
    change it k (r+2^(k+1)*(y/m)) = y
    rw [scale, hr]
    exact Nat.mod_add_div y m

theorem iter_start_step (k x : Nat) : it (k+1) x = it k (step x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem fixed_is_first_deep_record (k : Nat) :
    it k 3 = it (k+2) 1 ∧
    ∀ x : Nat, 0 < x → it k 3 ≤ it (k+2) x := by
  have same : it (k+2) 1 = it k 3 := by
    rw [show k+2=(k+1)+1 by rfl, iter_start_step,iter_start_step]
    rfl
  refine ⟨same.symm, ?_⟩
  intro x hx
  rw [←same]
  by_cases e : x = 1
  · simp only [e, Nat.le_refl]
  · exact Nat.le_of_lt (it_strict (k+2) 1 x (by omega))

def bsign (v : Nat) : Int := if v%4=1 ∨ v%4=2 then 1 else -1
def e (v : Nat) : Int := if v%4=1 then 1 else if v%4=3 then -1 else 0
theorem exact_error (v : Nat) : 2*(step v : Int)=3*(v:Int)+e v := by
  by_cases h : v%4=1
  · simp only [step,e,if_pos h]; omega
  · by_cases h' : v%4=3
    · simp only [step,e,if_neg h,if_pos h']; omega
    · simp only [step,e,if_neg h,if_neg h']; omega
def charge27 (r : Nat) : Int :=
  if r = 0 ∨ r = 4 ∨ r = 9 ∨ r = 21 ∨ r = 5 then 1
  else if r = 6 ∨ r = 14 ∨ r = 18 ∨ r = 22 ∨ r = 13 ∨ r = 23 then -1 else 0

theorem lag_one_exact (x : Nat) :
    bsign x * bsign (step x) = charge27 (it 3 x % 27) := by
  let r := x % 16
  let q := x / 16
  have hux : x = r+16*q := (Nat.mod_add_div x 16).symm
  have hl : bsign x = bsign r := by
    unfold bsign
    have em : x%4=r%4 := by omega
    rw [em]
  have stam : step x = step r + 6*(4*q) := by
    calc
      step x = step (r + 4*(4*q)) := congrArg step (by omega)
      _ = _ := one_scale r (4*q)
  have hr : bsign (step x) = bsign (step r) := by
    unfold bsign
    have em : step x % 4 = step r % 4 := by omega
    rw [em]
  have st3 : it 3 x = it 3 r + 54*q := by
    calc
      it 3 x = it 3 (r + 16*q) := congrArg (it 3) hux
      _ = _ := scale 3 r q
  have pr : it 3 x %27 = it 3 r %27 := by omega
  rw [hl,hr,pr]
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

#print axioms inverse_on_step
#print axioms step_good
#print axioms step_on_inverse
#print axioms scale
#print axioms residue_range
#print axioms fixed_is_first_deep_record
#print axioms exact_error
#print axioms lag_one_exact

def raw (x : Nat) : Nat := 5*x + if x%2=0 then 2 else 3

def keep : Nat → Nat → Prop
  | 0, _ => True
  | k+1, x => step (x+1) = step x+1 ∧ keep k (step x)

theorem raw_even (x : Nat) : 2 ∣ raw x := by
  unfold raw
  split <;> omega

theorem step_gap_one_iff (x : Nat) :
    step (x+1)=step x+1 ↔ 4 ∣ raw x := by
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  unfold step raw
  rcases h with h | h | h | h <;> (repeat' split) <;> omega

theorem raw_gap_transfer (x : Nat) (h : step (x+1)=step x+1) :
    2*raw (step x)=3*raw x := by
  have hx : x % 4 = 1 ∨ x % 4 = 2 := by
    have hd := (step_gap_one_iff x).1 h
    unfold raw at hd
    split at hd <;> omega
  unfold step raw
  rcases hx with hx | hx <;> (repeat' split) <;> omega

theorem cancel_odd_factor_three (k a : Nat) (h : 2^k ∣ 3*a) : 2^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := h
    have fac : 2^(k+1)*c=2*(2^k*c) := by rw [Nat.pow_succ]; ac_rfl
    rw [fac] at hc
    have ha : 2 ∣ a := by omega
    obtain ⟨u,hu⟩ := ha
    have hc' : 3*u=2^k*c := by
      have ee : 2*(3*u)=2*(2^k*c) := by
        calc
          2*(3*u) = 3*(2*u) := by ac_rfl
          _ = 3*a := by rw [hu]
          _ = _ := hc
      omega
    obtain ⟨v,hv⟩ := ih u ⟨c,hc'⟩
    exact ⟨v, by rw [hu,hv,Nat.pow_succ]; ac_rfl⟩

theorem keep_exact (k x : Nat) : keep k x ↔ 2^(k+1) ∣ raw x := by
  induction k generalizing x with
  | zero => exact iff_of_true trivial (raw_even x)
  | succ k ih =>
    change (step (x+1)=step x+1 ∧ keep k (step x)) ↔ 2^(k+1+1) ∣ raw x
    constructor
    · rintro ⟨h,hk⟩
      have he := raw_gap_transfer x h
      obtain ⟨c,hc⟩ := (ih (step x)).1 hk
      apply cancel_odd_factor_three
      refine ⟨c,?_⟩
      rw [←he,hc]
      rw [show 2^(k+1+1)=2^(k+1)*2 from Nat.pow_succ ..]
      ac_rfl
    · rintro ⟨c,hc⟩
      have e4 : 4 ∣ raw x := by
        refine ⟨2^k*c,?_⟩
        rw [hc,Nat.pow_succ,Nat.pow_succ]
        change (2^k*2)*2*c=(2*2)*(2^k*c)
        ac_rfl
      have h := (step_gap_one_iff x).2 e4
      refine ⟨h,(ih (step x)).2 ⟨3*c,?_⟩⟩
      have fac : 2^(k+1+1)*c=2*(2^(k+1)*c) := by rw [Nat.pow_succ]; ac_rfl
      have ee : 2*raw (step x)=2*(2^(k+1)*(3*c)) := by
        calc
          2*raw (step x)=3*raw x := raw_gap_transfer x h
          _ = _ := by rw [hc,fac]; ac_rfl
      omega

#print axioms raw_gap_transfer
#print axioms cancel_odd_factor_three
#print axioms keep_exact


def original (u : Nat) : Nat := 6*(u/4) +
  (if u%4=0 then 1 else if u%4=1 then 2 else if u%4=2 then 3 else 5)

theorem original_link (u : Nat) : step (u+1)=original u+1 := by
  have h : u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 := by omega
  unfold original step
  rcases h with h | h | h | h <;> (repeat' split) <;> omega

def charge (x : Nat) : Nat := raw x/2
def debt (x : Nat) : Nat := if x%4=0 then 1 else if x%4=3 then 5 else 0

theorem charged_step (x : Nat) : 2*charge (step x) + debt x = 3*charge x := by
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  unfold charge raw debt step
  rcases h with h | h | h | h <;> (repeat' split) <;> omega

theorem charge_class (x : Nat) :
    charge x %5 = if x%2=0 then 1 else 4 := by
  unfold charge raw
  (repeat' split) <;> omega

theorem charge_shift (x t : Nat) : charge (x+2*t)=charge x+5*t := by
  unfold charge raw
  (repeat' split) <;> omega

theorem run_exit (x : Nat) : (bsign x=1 ∧ bsign (step x)=-1) ↔ x %8=2 ∨ x%8=5 := by
  have h : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  unfold bsign step
  rcases h with h | h | h | h | h | h | h | h <;> (repeat' split) <;> omega

def lag9 (r : Nat) : Int := if r=0 ∨ r=1 ∨ r=5 ∨ r=7 ∨ r=8 then 1 else -1

theorem lag9_exact (x : Nat) :
    bsign x * bsign (step x) = lag9 (charge (it 2 x) % 9) := by
  let r := x%8
  let q := x/8
  have decomp : x=r+8*q := (Nat.mod_add_div x 8).symm
  have e0 : bsign x=bsign r := by unfold bsign; rw [show x%4=r%4 by omega]
  have es : step x=step r+6*(2*q) := by
    calc
      step x = step (r+4*(2*q)) := congrArg step (by omega)
      _ = _ := one_scale r (2*q)
  have e1 : bsign (step x)=bsign (step r) := by
    unfold bsign
    rw [show step x %4= step r %4 by omega]
  have s2 : it 2 x=it 2 r+18*q := by
    calc
      it 2 x = it 2 (r+8*q) := congrArg (it 2) decomp
      _ = _ := scale 2 r q
  have es2 : charge (it 2 x) = charge (it 2 r)+5*(9*q) := by
    calc
      charge (it 2 x)=charge (it 2 r+2*(9*q)) := congrArg charge (by omega)
      _ = _ := charge_shift _ _
  have e2 : charge (it 2 x)%9=charge (it 2 r)%9 := by omega
  rw [e0,e1,e2]
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

#print axioms original_link
#print axioms charged_step
#print axioms charge_class
#print axioms run_exit
#print axioms lag9_exact


def evenV (x : Nat) : Int := if x%2=0 then 1 else 0
def debtOne (x : Nat) : Int := if debt x=1 then 1 else 0
def isPlus (x : Nat) : Int := if bsign x=1 then 1 else 0
def exit83 (x : Nat) : Int := if x%8=2 ∨ x%8=5 then 1 else 0
def lag (x : Nat) : Int := bsign x * bsign (step x)

theorem debt_one_mod3 (x : Nat) : debt x=1 ↔ charge (step x)%3=1 := by
  have he := charged_step x
  unfold debt at he ⊢
  (repeat' split at *) <;> omega

theorem debt_indicator_bridge (x : Nat) : evenV x + evenV (step x) = 1 + debtOne x := by
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  unfold evenV debtOne debt step
  rcases h with h | h | h | h <;> (repeat' split) <;> omega

theorem lag_change_bridge (x : Nat) :
    lag x = 1 - 4*exit83 x - 2*(isPlus (step x)-isPlus x) := by
  have hr := run_exit x
  unfold lag exit83 isPlus
  have h : (bsign x = 1 ∨ bsign x = -1) := by unfold bsign; split <;> simp
  have h' : (bsign (step x) = 1 ∨ bsign (step x) = -1) := by unfold bsign; split <;> simp
  rcases h with h | h <;> rcases h' with h' | h' <;>
    (by_cases q : x%8=2 ∨ x%8=5) <;> simp [h,h',q] at *

def collect (a : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | k+1, x => a x + collect a k (step x)

theorem debt_parity_count (k x : Nat) :
    2*collect evenV k x - (k:Int) = collect debtOne k x + evenV x - evenV (it k x) := by
  induction k generalizing x with
  | zero => simp [collect,it]
  | succ k ih =>
    simp only [collect, iter_start_step]
    have h := ih (step x)
    have he := debt_indicator_bridge x
    omega

theorem lag_run_exit_count (k x : Nat) :
    collect lag k x = (k:Int) - 4*collect exit83 k x - 2*(isPlus (it k x) - isPlus x) := by
  induction k generalizing x with
  | zero => simp [collect,it]
  | succ k ih =>
    simp only [collect, iter_start_step]
    have h := ih (step x)
    have he := lag_change_bridge x
    omega

theorem escape_gap_two (x : Nat) (h : x%4=0 ∨ x%4=3) :
    it 2 (x+1)=it 2 x+3 := by
  change step (step (x+1))=step (step x)+3
  unfold step
  rcases h with h | h <;> (repeat' split) <;> omega

#print axioms debt_one_mod3
#print axioms debt_parity_count
#print axioms lag_run_exit_count
#print axioms escape_gap_two

end Ternary158293
