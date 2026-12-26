
import Lean
set_option warningAsError true
set_option maxHeartbeats 300000

namespace TripodProduct

abbrev Row := Nat → Bool

def Blank (r : Nat) (a : Row) : Prop := ∀ i, r ≤ i → a i = false

def Shift (a : Row) : Row := fun i => a (i + 1)

def Insert (a : Row) (j : Nat) : Row := fun i => if i = j then true else Shift a i

def Available (cut : Nat) (used : List Nat) (a : Row) (i : Nat) : Prop :=
  cut ≤ i ∧ i ∉ used ∧ Shift a i = false

def Best (cut : Nat) (used : List Nat) (a : Row) (j : Nat) : Prop :=
  Available cut used a j ∧ ∀ i < j, ¬ Available cut used a i

def Tick (cut : Nat) (used : List Nat) (a : Row) (used' : List Nat) (a' : Row) : Prop :=
  (a 0 = true ∧ used' = used ∧ a' = Shift a) ∨
    (a 0 = false ∧ ∃ j, Best cut used a j ∧ used' = j :: used ∧ a' = Insert a j)

def Step3 (cut : Nat) (a b c a' b' c' : Row) : Prop :=
  ∃ u v w : List Nat, Tick cut [] a u a' ∧ Tick cut u b v b' ∧ Tick cut v c w c'

def Twist (r : Nat) (a : Row) : Row :=
  fun i => if i + 1 < r then a (i + 1) else if i + 1 = r then !(a 0) else false

theorem best_unique {cut : Nat} {u : List Nat} {a : Row} {j k : Nat}
    (h : Best cut u a j) (g : Best cut u a k) : j = k := by
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact False.elim (g.2 _ lt h.1)
  · exact eq
  · exact False.elim (h.2 _ gt g.1)

theorem tick_unique {cut : Nat} {u : List Nat} {a : Row}
    {v w : List Nat} {b c : Row} (h : Tick cut u a v b) (g : Tick cut u a w c) :
    v = w ∧ b = c := by
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,i,h2,h3,h4⟩ <;>
    rcases g with ⟨g1,g2,g3⟩ | ⟨g1,j,g2,g3,g4⟩
  · exact ⟨h2.trans g2.symm, h3.trans g3.symm⟩
  · rw [h1] at g1; contradiction
  · rw [h1] at g1; contradiction
  · have e := best_unique h2 g2
    subst j
    exact ⟨h3.trans g3.symm,h4.trans g4.symm⟩

theorem step3_unique {cut : Nat} {a b c a' b' c' A B C : Row}
    (h : Step3 cut a b c a' b' c') (g : Step3 cut a b c A B C) :
    a' = A ∧ b' = B ∧ c' = C := by
  obtain ⟨u,v,w,ha,hb,hc⟩ := h
  obtain ⟨U,V,W,ga,gb,gc⟩ := g
  obtain ⟨hu,hqa⟩ := tick_unique ha ga
  subst U
  obtain ⟨hv,hqb⟩ := tick_unique hb gb
  subst V
  exact ⟨hqa,hqb,(tick_unique hc gc).2⟩

theorem twist_shift {r : Nat} {a : Row} (ha : Blank r a) (h : a 0 = true) :
    Twist r a = Shift a := by
  funext i
  unfold Twist Shift
  split
  · rfl
  · rename_i hi
    have e : a (i+1) = false := ha _ (by omega)
    split <;> simp_all

theorem twist_insert {r : Nat} {a : Row} (hr : 0 < r) (ha : Blank r a) (h : a 0 = false) :
    Twist r a = Insert a (r-1) := by
  funext i
  unfold Twist Insert Shift
  by_cases eq : i + 1 = r
  · have eq' : i = r-1 := by omega
    have hl : ¬ i+1 < r := by omega
    rw [if_neg hl,if_pos eq,if_pos eq']
    simp [h]
  · have ne' : i ≠ r-1 := by omega
    simp only [eq, ne', if_false]
    split
    · rfl
    · rename_i hi
      rw [ha _ (by omega)]

theorem best_left {r : Nat} {a : Row} (hr : 0 < r) (ha : Blank r a) :
    Best (r-1) [] a (r-1) := by
  refine ⟨⟨Nat.le_refl _, by simp, ha _ (by omega)⟩,?_⟩
  exact fun _ hi h => (Nat.not_le_of_gt hi) h.1

theorem best_right {r : Nat} {a : Row} (hr : 0 < r) (ha : Blank (r+1) a) :
    Best (r-1) [r-1] a r := by
  refine ⟨⟨by omega, ?_, ha _ (by omega)⟩,?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · intro i hi h
    have h' : i = r-1 := by have := h.1; omega
    apply h.2.1
    simp [h']

theorem paired_step {r : Nat} {a b c : Row} (hr : 0 < r)
    (ha : Blank r a) (hb : Blank r b) (hc : Blank (r+1) c)
    (h : b 0 = !(a 0)) :
    Step3 (r-1) a b c (Twist r a) (Twist r b) (Twist (r+1) c) := by
  have tail : ∃ w, Tick (r-1) [r-1] c w (Twist (r+1) c) := by
    cases h0 : c 0
    · have hin := twist_insert (r:=r+1) (by omega) hc h0
      simp only [Nat.add_sub_cancel] at hin
      exact ⟨[r,r-1], Or.inr ⟨h0,r,best_right hr hc,rfl,hin⟩⟩
    · exact ⟨[r-1], Or.inl ⟨h0,rfl,twist_shift hc h0⟩⟩
  obtain ⟨w, hw⟩ := tail
  cases h0 : a 0
  · have h1 : b 0 = true := by simpa [h0] using h
    exact ⟨[r-1],[r-1],w,
      Or.inr ⟨h0,r-1,best_left hr ha,rfl,twist_insert hr ha h0⟩,
      Or.inl ⟨h1,rfl,twist_shift hb h1⟩,hw⟩
  · have h1 : b 0 = false := by simpa [h0] using h
    exact ⟨[],[r-1],w,
      Or.inl ⟨h0,rfl,twist_shift ha h0⟩,
      Or.inr ⟨h1,r-1,best_left hr hb,rfl,twist_insert hr hb h1⟩,hw⟩

def Block (r t : Nat) : Bool := decide (r ≤ t % (2*r))

theorem block_flip {r : Nat} (hr : 0 < r) (t : Nat) :
    Block r (t+r) = !(Block r t) := by
  unfold Block
  have hz : t % (2*r) < 2*r := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod t r (2*r), Nat.mod_eq_of_lt (show r < 2*r by omega)]
  by_cases h : t % (2*r) < r
  · rw [Nat.mod_eq_of_lt (show t % (2*r) + r < 2*r by omega)]
    simp [show r ≤ t % (2*r) + r by omega, Nat.not_le_of_gt h]
  · rw [Nat.mod_eq_sub_mod (show 2*r ≤ t % (2*r) + r by omega),
        Nat.mod_eq_of_lt (show t % (2*r) + r - 2*r < 2*r by omega)]
    simp [show ¬ r ≤ t % (2*r) + r - 2*r by omega, show r ≤ t % (2*r) by omega]

def Slot (r t : Nat) : Row := fun i => if i < r then Block r (t+i) else false

def Mate (r t : Nat) : Row := fun i => if i < r then !(Block r (t+i)) else false

theorem slot_blank (r t : Nat) : Blank r (Slot r t) := by
  intro i hi
  simp [Slot, Nat.not_lt_of_ge hi]

theorem mate_blank (r t : Nat) : Blank r (Mate r t) := by
  intro i hi
  simp [Mate, Nat.not_lt_of_ge hi]

theorem slot_advance {r : Nat} (hr : 0 < r) (t : Nat) : Slot r (t+1) = Twist r (Slot r t) := by
  funext i
  unfold Slot Twist
  by_cases h : i+1 < r
  · simp [h, show i < r by omega, show t+1+i = t+(i+1) by omega]
  · by_cases e : i+1 = r
    · simp [e,show i < r by omega, hr, show t+1+i=t+r by omega, block_flip hr]
    · simp [h,e,show ¬ i < r by omega]

theorem mate_as_slot {r : Nat} (hr : 0 < r) (t : Nat) : Mate r t = Slot r (t+r) := by
  funext i
  simp [Mate,Slot, show t+r+i = t+i+r by omega, block_flip hr]

theorem mate_advance {r : Nat} (hr : 0 < r) (t : Nat) : Mate r (t+1) = Twist r (Mate r t) := by
  rw [mate_as_slot hr, mate_as_slot hr, show t+1+r=t+r+1 by omega, slot_advance hr]

theorem product_orbit {r : Nat} (hr : 0 < r) (t : Nat) :
    Step3 (r-1) (Slot r t) (Mate r t) (Slot (r+1) t)
      (Slot r (t+1)) (Mate r (t+1)) (Slot (r+1) (t+1)) := by
  rw [slot_advance hr, mate_advance hr, slot_advance (r:=r+1) (by omega)]
  exact paired_step hr (slot_blank r t) (mate_blank r t) (slot_blank (r+1) t) (by simp [Slot,Mate,hr])

theorem slot_return {r : Nat} (hr : 0 < r) (t : Nat) :
    Slot r t = Slot r 0 ↔ (2*r) ∣ t := by
  have hb : ∀ i, i < r → Slot r 0 i = false := by
    intro i hi
    simp [Slot, Block, hi, Nat.mod_eq_of_lt (show i < 2*r by omega), Nat.not_le_of_gt hi]
  constructor
  · intro h
    have hz : t % (2*r) < 2*r := Nat.mod_lt _ (by omega)
    apply Nat.dvd_of_mod_eq_zero
    by_cases n0 : t % (2*r) = 0
    · exact n0
    · have hh : ¬ r ≤ t % (2*r) := by
        intro ht
        have q : Slot r t 0 = true := by simp [Slot, Block, hr,ht]
        rw [h,hb 0 hr] at q
        contradiction
      let j := r - t % (2*r)
      have hj : j < r := by unfold j; omega
      have hm : (t+j) % (2*r) = r := by
        rw [Nat.add_mod t j (2*r), Nat.mod_eq_of_lt (show j < 2*r by omega)]
        have hh' : t % (2*r) + j = r := by unfold j; omega
        rw [hh',Nat.mod_eq_of_lt (show r < 2*r by omega)]
      have q : Slot r t j = true := by simp [Slot, Block, hj,hm]
      rw [h,hb j hj] at q
      contradiction
  · intro h
    funext i
    have eq : (t+i)%(2*r) = i%(2*r) := by
      rw [Nat.add_mod t i (2*r), Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
    simp [Slot,Block,eq]

theorem mate_return {r : Nat} (t : Nat) (h : (2*r) ∣ t) :
    Mate r t = Mate r 0 := by
  funext i
  have eq : (t+i)%(2*r) = i%(2*r) := by
    rw [Nat.add_mod t i (2*r), Nat.mod_eq_zero_of_dvd h, Nat.zero_add, Nat.mod_mod]
  simp [Mate,Block,eq]

def Return3 (r t : Nat) : Prop :=
  Slot r t = Slot r 0 ∧ Mate r t = Mate r 0 ∧ Slot (r+1) t = Slot (r+1) 0

theorem joint_return {r : Nat} (hr : 0 < r) (p : Nat) :
    Return3 r p ↔ (2*r*(r+1)) ∣ p := by
  have hs : 0 < r+1 := by omega
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (slot_return hr p).mp h.1
    have hb : 2*(r+1) ∣ 2*(r*a) := by
      exact (show p=2*(r*a) by rw [ha,Nat.mul_assoc]) ▸ ((slot_return hs p).mp h.2.2)
    have hb' : r+1 ∣ r*a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hb
    have hc : r ∣ r*a := ⟨a,rfl⟩
    have cop : Nat.Coprime r (r+1) := by
      apply Nat.eq_one_of_dvd_one
      have g := Nat.dvd_sub (Nat.gcd_dvd_right r (r+1)) (Nat.gcd_dvd_left r (r+1))
      rw [show r+1-r=1 by omega] at g
      exact g
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd hc hb'
    exact ⟨k,by rw [ha,Nat.mul_assoc,hk, ←Nat.mul_assoc 2 (r*(r+1)) k, ←Nat.mul_assoc 2 r (r+1)]⟩
  · intro h
    have ha0 : 2*r ∣ 2*r*(r+1) := ⟨r+1,rfl⟩
    have hb0 : 2*(r+1) ∣ 2*r*(r+1) := ⟨r,by
      calc
        2*r*(r+1) = 2*(r*(r+1)) := Nat.mul_assoc _ _ _
        _ = 2*((r+1)*r) := congrArg (fun x => 2*x) (Nat.mul_comm _ _)
        _ = 2*(r+1)*r := (Nat.mul_assoc _ _ _).symm⟩
    have ha := Nat.dvd_trans ha0 h
    have hb := Nat.dvd_trans hb0 h
    exact ⟨(slot_return hr p).mpr ha,mate_return p ha,(slot_return hs p).mpr hb⟩

theorem least_orbit_period {r : Nat} (hr : 0 < r) :
    Return3 r (2*r*(r+1)) ∧ ∀ p, 0 < p → Return3 r p → 2*r*(r+1) ≤ p := by
  exact ⟨(joint_return hr _).mpr (Nat.dvd_refl _), fun _ hp h =>
    Nat.le_of_dvd hp ((joint_return hr _).mp h)⟩

theorem block_shift_of_dvd {r p : Nat} (h : 2*r ∣ p) (t : Nat) :
    Block r (t+p) = Block r t := by
  unfold Block
  rw [Nat.add_mod t p (2*r), Nat.mod_eq_zero_of_dvd h, Nat.add_zero,Nat.mod_mod]

theorem orbit_period {r p : Nat} (hr : 0 < r) (hp : 2*r*(r+1) ∣ p) (t : Nat) :
    Slot r (t+p) = Slot r t ∧ Mate r (t+p) = Mate r t ∧
      Slot (r+1) (t+p) = Slot (r+1) t := by
  have a : 2*r ∣ p := (slot_return hr p).mp ((joint_return hr p).mpr hp).1
  have b : 2*(r+1) ∣ p :=
    (slot_return (r:=r+1) (by omega) p).mp ((joint_return hr p).mpr hp).2.2
  refine ⟨?_,?_,?_⟩ <;> funext i
  · simp [Slot,show t+p+i=t+i+p by omega,block_shift_of_dvd a]
  · simp [Mate,show t+p+i=t+i+p by omega,block_shift_of_dvd a]
  · simp [Slot,show t+p+i=t+i+p by omega,block_shift_of_dvd b]

theorem infinite_literal_counterfamily (n : Nat) (hn : n % 3 = 1) :
    ¬ (2*(n+1)*(n+2)) ∣ 8*n*(4*n+1) := by
  intro h
  have ha : 3 ∣ n+2 := Nat.dvd_of_mod_eq_zero (by omega)
  have hb : 3 ∣ 2*(n+1)*(n+2) := Nat.dvd_mul_left_of_dvd ha _
  have hc : (8*n*(4*n+1)) % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hb h)
  have hd : (4*n+1) % 3 = 2 := by
    rw [Nat.add_mod (4*n) 1 3,Nat.mul_mod 4 n 3,hn]
  have he : (8*n*(4*n+1)) % 3 = 1 := by
    rw [Nat.mul_mod (8*n) (4*n+1) 3,Nat.mul_mod 8 n 3,hd,hn]
  omega

theorem orbit_fits_literal (n t : Nat) :
    Blank (2*n+3) (Slot (n+1) t) ∧
      Blank (2*n+3) (Mate (n+1) t) ∧ Blank (2*n+3) (Slot (n+2) t) := by
  exact ⟨fun i h => slot_blank (n+1) t i (by omega),
    fun i h => mate_blank (n+1) t i (by omega),
    fun i h => slot_blank (n+2) t i (by omega)⟩

theorem literal_spec (n t : Nat) :
    Step3 n (Slot (n+1) t) (Mate (n+1) t) (Slot (n+2) t)
      (Slot (n+1) (t+1)) (Mate (n+1) (t+1)) (Slot (n+2) (t+1)) :=
  product_orbit (r:=n+1) (by omega) t

theorem literal_n10 : Return3 11 264 ∧ (∀ p, 0 < p → Return3 11 p → 264 ≤ p) ∧
    ¬ (264 : Nat) ∣ 8*10*(4*10+1) := by
  exact ⟨(least_orbit_period (r:=11) (by decide)).1,
    (least_orbit_period (r:=11) (by decide)).2, by decide⟩

theorem geometry_n10 : Return3 10 220 ∧ (∀ p, 0 < p → Return3 10 p → 220 ≤ p) ∧
    ¬ (220 : Nat) ∣ 8*10*(4*10+1) := by
  exact ⟨(least_orbit_period (r:=10) (by decide)).1,
    (least_orbit_period (r:=10) (by decide)).2, by decide⟩

theorem literal_stability_cannot_persist {n q : Nat} (hn : 0 < n) (hq : 0 < q)
    (old next : Nat → Nat)
    (old_boundary : old n = q-1)
    (shift_protected : ∀ j < n, next j = old (j+1))
    (next_boundary : next (n-1) = q) : False := by
  have h := shift_protected (n-1) (by omega)
  rw [show n-1+1=n by omega,old_boundary,next_boundary] at h
  omega

#print axioms best_unique
#print axioms step3_unique
#print axioms paired_step
#print axioms product_orbit
#print axioms joint_return
#print axioms least_orbit_period
#print axioms orbit_period
#print axioms infinite_literal_counterfamily
#print axioms orbit_fits_literal
#print axioms literal_spec
#print axioms literal_n10
#print axioms geometry_n10
#print axioms literal_stability_cannot_persist

end TripodProduct
