import Lean

namespace W18TwoSided

inductive Branch | short | low | high deriving DecidableEq, Repr

def cost : Branch → Nat | .short => 1 | .low | .high => 2
def bits : Branch → Nat | .short => 0 | .low => 1 | .high => 3
def trits : Branch → Nat | .short => 0 | .low => 2 | .high => 7
def q2 (b : Branch) : Nat := 2^cost b
def q3 (b : Branch) : Nat := 3^cost b
def inp (b : Branch) (t : Nat) : Nat := bits b+q2 b*t
def out (b : Branch) (t : Nat) : Nat := trits b+q3 b*t
def ret (x : Nat) : Nat :=
  if x%2=0 then 3*(x/2) else if x%4=1 then 9*(x/4)+2 else 9*(x/4)+7

theorem bit_lt (b : Branch) : bits b < q2 b := by cases b <;> decide
theorem trit_lt (b : Branch) : trits b < q3 b := by cases b <;> decide
theorem inp_inj (b : Branch) {t a : Nat} (h : inp b t=inp b a) : t=a := by
  unfold inp at h
  have hh : q2 b*t=q2 b*a := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hh

theorem local_affine (b : Branch) (t : Nat) : ret (inp b t) = out b t := by
  cases b <;> simp [ret,inp,out,bits,trits,q2,q3,cost] <;> (try split) <;> omega

theorem inp_rem (b : Branch) (t : Nat) : inp b t % q2 b = bits b := by
  unfold inp
  rw [Nat.mul_comm (q2 b) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (bit_lt b)]

theorem out_residue_mod_three (b : Branch) (t : Nat) :
    out b t %3 = trits b%3 := by
  cases b <;> simp [out,trits,q3,cost] <;> omega

theorem out_label_inj {b c : Branch} {x y : Nat} (h : out b x=out c y) : b=c := by
  have hm := congrArg (fun n => n%3) h
  rw [out_residue_mod_three,out_residue_mod_three] at hm
  cases b <;> cases c <;> simp [trits] at hm ⊢

def path : List Branch → Nat → Nat → Prop
  | [], x, y => x=y
  | b::w, x, y => ∃ t, x=inp b t ∧ path w (out b t) y

theorem append_branch (w : List Branch) (b : Branch) (x y : Nat) :
    path (w++[b]) x y ↔ ∃ z t, path w x z ∧ z=inp b t ∧ y=out b t := by
  induction w generalizing x with
  | nil =>
    simp only [List.nil_append,path]
    constructor
    · rintro ⟨t,hx,hy⟩
      exact ⟨x,t,rfl,hx,hy.symm⟩
    · rintro ⟨z,t,rfl,hz,hy⟩
      exact ⟨t,hz,hy.symm⟩
  | cons a w ih =>
    simp only [List.cons_append,path]
    constructor
    · rintro ⟨t,hx,hp⟩
      obtain ⟨z,k,hz,hz',hy⟩ := (ih (out a t)).mp hp
      exact ⟨z,k,⟨t,hx,hz⟩,hz',hy⟩
    · rintro ⟨z,k,⟨t,hx,hp⟩,hz,hy⟩
      exact ⟨t,hx,(ih (out a t)).mpr ⟨z,k,hp,hz,hy⟩⟩

theorem odd_pow_mod_two (p : Nat) : 3^p%2=1 := by
  rw [Nat.pow_mod]
  simp

theorem odd_pow_mod_four (p : Nat) : 3^p%4=1 ∨ 3^p%4=3 := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> simp [h]

theorem small_congruence (m k s r : Nat) (hm : m=2 ∨ m=4) (hk : k=1 ∨ k=3)
    (hs : s<m) (hr : r<m) :
    ∃ z<m, ∀ x<m, ((s+k*x)%m=r ↔ x=z) := by
  rcases hm with rfl|rfl <;> rcases hk with rfl|rfl
  · refine ⟨(r+2-s)%2,by omega,?_⟩
    intro x hx
    omega
  · refine ⟨(r+2-s)%2,by omega,?_⟩
    intro x hx
    omega
  · refine ⟨(r+4-s)%4,by omega,?_⟩
    intro x hx
    omega
  · refine ⟨(3*(r+4-s))%4,by omega,?_⟩
    intro x hx
    omega

theorem radix_case (b : Branch) : q2 b=2 ∨ q2 b=4 := by cases b <;> decide

theorem lift_for_branch (p s : Nat) (b : Branch) :
    ∃ z<q2 b, ∀ t, (s+3^p*t)%q2 b=bits b ↔ t%q2 b=z := by
  have hm := radix_case b
  have hk : 3^p%q2 b=1 ∨ 3^p%q2 b=3 := by
    rcases hm with h|h
    · rw [h,odd_pow_mod_two]
      exact Or.inl rfl
    · rw [h]
      exact odd_pow_mod_four p
  obtain ⟨z,hz,hu⟩ := small_congruence (q2 b) (3^p%q2 b) (s%q2 b) (bits b)
    hm hk (Nat.mod_lt _ (Nat.pow_pos (by decide))) (bit_lt b)
  refine ⟨z,hz,fun t => ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod_mod]
  exact hu _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))

def pay (w : List Branch) : Nat := (w.map cost).sum
theorem pay_snoc (w : List Branch) (b : Branch) : pay (w++[b])=pay w+cost b := by
  simp [pay]

structure Addr (w : List Branch) where
  r : Nat
  s : Nat
  hr : r<2^pay w
  hs : s<3^pay w
  spec : ∀ x y, path w x y ↔ ∃ t, x=r+2^pay w*t ∧ y=s+3^pay w*t

def emptyAddr : Addr [] where
  r := 0
  s := 0
  hr := by decide
  hs := by decide
  spec := by
    intro x y
    simp only [path,pay,List.map_nil,List.sum_nil,Nat.pow_zero,Nat.one_mul,Nat.zero_add]
    constructor
    · rintro rfl
      exact ⟨x,rfl,rfl⟩
    · rintro ⟨t,rfl,rfl⟩
      rfl

theorem anchor_lt (a p z q : Nat) (ha : a<p) (hz : z<q) :
    a+p*z<p*q := by
  have h := Nat.mul_le_mul_left p (show z+1≤q by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem inp_add_stride (b : Branch) (k g t : Nat) :
    inp b (k+g*t)=inp b k+g*q2 b*t := by
  unfold inp
  rw [Nat.mul_add]
  ac_rfl

theorem out_add_stride (b : Branch) (k g t : Nat) :
    out b (k+g*t)=out b k+g*q3 b*t := by
  unfold out
  rw [Nat.mul_add]
  ac_rfl

theorem extend_addr {w : List Branch} (A : Addr w) (b : Branch) :
    Nonempty (Addr (w++[b])) := by
  obtain ⟨z,hz,hl⟩ := lift_for_branch (pay w) A.s b
  let k := (A.s+3^pay w*z)/q2 b
  have hr := anchor_lt _ _ _ _ A.hr hz
  have hZ := anchor_lt _ _ _ _ A.hs hz
  have hk : k<3^pay w := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hZ
  have ho := anchor_lt _ _ _ _ (trit_lt b) hk
  have hz0 : z%q2 b=z := Nat.mod_eq_of_lt hz
  have hrem := (hl z).mpr hz0
  have hi : inp b k = A.s+3^pay w*z := by
    unfold inp k
    rw [← hrem]
    exact Nat.mod_add_div _ _
  have h2 : 2^pay (w++[b])=2^pay w*q2 b := by rw [pay_snoc,Nat.pow_add]; rfl
  have h3 : 3^pay (w++[b])=3^pay w*q3 b := by rw [pay_snoc,Nat.pow_add]; rfl
  refine ⟨⟨A.r+2^pay w*z,out b k,by rwa [h2],?_ ,?_⟩⟩
  · rw [h3, Nat.mul_comm]
    exact ho
  · intro x y
    rw [append_branch,h2,h3]
    constructor
    · rintro ⟨z',k',hw,hk',hy⟩
      obtain ⟨t,ht,ht'⟩ := (A.spec x z').mp hw
      have hzz : t%q2 b=z := by
        apply (hl t).mp
        rw [← ht',hk',inp_rem]
      let d := t/q2 b
      have decomp : t=z+q2 b*d := by
        have hh := Nat.mod_add_div t (q2 b)
        rw [hzz] at hh
        exact hh.symm
      have kform : k'=k+3^pay w*d := by
        apply inp_inj b
        rw [inp_add_stride,hi,← hk',ht',decomp,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      refine ⟨d,?_,?_⟩
      · rw [ht,decomp,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      · rw [hy,kform,out_add_stride]
    · rintro ⟨d,hx,hy⟩
      let t := z+q2 b*d
      refine ⟨inp b (k+3^pay w*d),k+3^pay w*d,?_,rfl,?_⟩
      · apply (A.spec _ _).mpr
        refine ⟨t,?_,?_⟩
        · rw [hx]
          unfold t
          rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
        · rw [inp_add_stride,hi]
          unfold t
          rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      · rw [hy,out_add_stride]

theorem cylinders_rev (w : List Branch) : Nonempty (Addr w.reverse) := by
  induction w with
  | nil => exact ⟨emptyAddr⟩
  | cons b w ih =>
    obtain ⟨A⟩ := ih
    rw [List.reverse_cons]
    exact extend_addr A b

theorem cylinders (w : List Branch) : Nonempty (Addr w) := by
  simpa using cylinders_rev w.reverse


theorem inp_label_inj {b c : Branch} {x y : Nat} (h : inp b x=inp c y) : b=c := by
  cases b <;> cases c <;> simp [inp,bits,q2,cost] at h ⊢ <;> omega

theorem input_cover (x : Nat) : ∃ b t, x=inp b t := by
  by_cases h : x%2=0
  · refine ⟨.short,x/2,?_⟩
    simp [inp,bits,q2,cost]
    omega
  · by_cases hr : x%4=1
    · refine ⟨.low,x/4,?_⟩
      simp [inp,bits,q2,cost]
      omega
    · refine ⟨.high,x/4,?_⟩
      simp [inp,bits,q2,cost]
      omega

theorem out_inj (b : Branch) {k m : Nat} (h : out b k = out b m) : k=m := by
  unfold out at h
  have hp : 0<q3 b := Nat.pow_pos (by decide)
  exact Nat.eq_of_mul_eq_mul_left hp (by omega)

theorem ret_inj {x y : Nat} (hr : ret x=ret y) : x=y := by
  obtain ⟨b,k,rfl⟩ := input_cover x
  obtain ⟨c,m,rfl⟩ := input_cover y
  rw [local_affine,local_affine] at hr
  have hr' := out_label_inj hr
  subst c
  rw [out_inj b hr]

def iter : Nat→Nat→Nat
  | 0, x => x
  | n+1,x => iter n (ret x)

theorem iter_ret_inj (n : Nat) {x y : Nat} (h : iter n x=iter n y) : x=y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ret_inj (ih h)

theorem path_eval {w : List Branch} {x y : Nat} (h : path w x y) : y=iter w.length x := by
  induction w generalizing x y with
  | nil => exact h.symm
  | cons b w ih =>
    obtain ⟨k,rfl,ht⟩ := h
    change y = iter w.length (ret (inp b k))
    rw [local_affine]
    exact ih ht

theorem path_equal_word {w v : List Branch} {x y z : Nat}
    (h : path w x y) (h' : path v x z) (hlen : w.length=v.length) : w=v := by
  induction w generalizing v x y z with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at hlen
  | cons b w ih =>
    cases v with
    | nil => simp at hlen
    | cons c v =>
      obtain ⟨k,hx,hp⟩ := h
      obtain ⟨m,hx',hp'⟩ := h'
      have he := inp_label_inj (hx.symm.trans hx')
      subst c
      have ht := inp_inj b (hx.symm.trans hx')
      subst m
      have hl : w.length=v.length := by simpa using hlen
      congr
      exact ih hp hp' hl

theorem output_word_unique {w v : List Branch} {x x' y : Nat}
    (h : path w x y) (h' : path v x' y) (hl : w.length=v.length) : w=v := by
  have h0 := (path_eval h).symm.trans (path_eval h')
  rw [← hl] at h0
  have hx := iter_ret_inj w.length h0
  subst x'
  exact path_equal_word h h' hl


theorem two_pow_mod_three (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> simp [h]

def inv3 (q : Nat) : Nat :=
  let m:=2^q
  if m%3=1 then (2*m+1)/3 else (m+1)/3

theorem three_inv_mod_two_power (q : Nat) : (3*inv3 q)%2^q=1%2^q := by
  unfold inv3
  dsimp
  split
  · rename_i h
    have he : 3*((2*2^q+1)/3)=2*2^q+1 := by omega
    rw [he,Nat.add_comm, Nat.add_mul_mod_self_right]
  · rename_i h
    have hh : 2^q%3=2 := (two_pow_mod_three q).resolve_left h
    have he : 3*((2^q+1)/3)=2^q+1 := by omega
    rw [he,Nat.add_comm,Nat.add_mod_right]

theorem odd_power_inv_mod_two_power (p q : Nat) : (3^p*inv3 q^p)%2^q=1%2^q := by
  rw [← Nat.mul_pow, Nat.pow_mod,three_inv_mod_two_power, ← Nat.pow_mod]
  simp

theorem mixed_residue_exists (p q s r : Nat) (hs : s<3^p) (hr : r<2^q) :
    ∃ z<3^p*2^q, z%3^p=s ∧ z%2^q=r := by
  let m := 2^q
  let u := (r+m - s%m)%m
  let t := (inv3 q^p*u)%m
  have hm : 0<m := Nat.pow_pos (by decide)
  have ht : t<m := Nat.mod_lt _ hm
  refine ⟨s+3^p*t, anchor_lt _ _ _ _ hs ht,?_,?_⟩
  · rw [Nat.mul_comm (3^p) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  · change (s+3^p*t)%m=r
    have he : (3^p*t)%m=u := by
      have hu : u%m=u := Nat.mod_mod _ _
      unfold t
      calc
        (3^p*(inv3 q^p*u%m))%m = (3^p*(inv3 q^p*u))%m := by
          rw [Nat.mul_mod (3^p) (inv3 q^p*u%m),Nat.mod_mod, ← Nat.mul_mod]
        _ = ((3^p*inv3 q^p)*u)%m := by rw [Nat.mul_assoc]
        _ = (1*u)%m := by
          rw [Nat.mul_mod (3^p*inv3 q^p), show (3^p*inv3 q^p)%m=1%m by
            unfold m
            exact odd_power_inv_mod_two_power p q, ← Nat.mul_mod 1 u]
        _ = u := by simpa only [Nat.one_mul] using hu
    rw [Nat.add_mod,he]
    unfold u
    rw [Nat.add_mod_mod,show s%m+(r+m-s%m)=r+m by
      have hx : s%m<m := Nat.mod_lt _ hm
      omega, Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem dvd_difference_of_remainders (x y m : Nat) (h : x%m=y%m) :
    m ∣ x-y := by
  refine ⟨x/m-y/m,?_⟩
  calc
    x-y = (m*(x/m)+x%m)-(m*(y/m)+y%m) := by
      rw [Nat.div_add_mod, Nat.div_add_mod]
    _ = m*(x/m-y/m) := by rw [h, Nat.add_sub_add_right,Nat.mul_sub_left_distrib]

theorem mixed_residue_unique (p q x y : Nat) (hx : x < 3^p*2^q) (hy : y<3^p*2^q)
    (h3 : x%3^p=y%3^p) (h2 : x%2^q=y%2^q) : x=y := by
  have cp : Nat.Coprime (3^p) (2^q) :=
    Nat.Coprime.pow_right q (Nat.Coprime.pow_left p (by decide : Nat.Coprime 3 2))
  have hd := cp.mul_dvd_of_dvd_of_dvd
    (dvd_difference_of_remainders _ _ _ h3) (dvd_difference_of_remainders _ _ _ h2)
  have hd' := cp.mul_dvd_of_dvd_of_dvd
    (dvd_difference_of_remainders _ _ _ h3.symm) (dvd_difference_of_remainders _ _ _ h2.symm)
  by_cases hxy : x=y
  · exact hxy
  · by_cases hlt : x<y
    · have hle := Nat.le_of_dvd (show 0<y-x by omega) hd'
      omega
    · have hle := Nat.le_of_dvd (show 0<x-y by omega) hd
      omega

theorem mixed_residue_cell (p q s r : Nat) (hs : s<3^p) (hr : r<2^q) :
    ∃ z<3^p*2^q, ∀ x, (x%3^p=s ∧ x%2^q=r) ↔ x%(3^p*2^q)=z := by
  obtain ⟨z,hz,hz3,hz2⟩ := mixed_residue_exists p q s r hs hr
  refine ⟨z,hz,fun x => ?_⟩
  have h3 : (x%(3^p*2^q))%3^p=x%3^p :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  have h2 : (x%(3^p*2^q))%2^q=x%2^q :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  constructor
  · rintro ⟨hx3,hx2⟩
    apply mixed_residue_unique p q _ z (Nat.mod_lt _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) hz
    · rwa [h3,hz3]
    · rwa [h2,hz2]
  · intro hx
    rw [hx,hz3] at h3
    rw [hx,hz2] at h2
    exact ⟨h3.symm,h2.symm⟩


def Past (w : List Branch) (z : Nat) : Prop := ∃ x, path w x z
def Future (w : List Branch) (z : Nat) : Prop := ∃ y, path w z y

theorem past_residue {w : List Branch} (A : Addr w) (z : Nat) :
    Past w z ↔ z % 3^pay w = A.s := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨t,_,rfl⟩ := (A.spec x z).mp h
    rw [Nat.mul_comm (3^pay w) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt A.hs]
  · intro h
    refine ⟨A.r+2^pay w*(z/3^pay w),(A.spec _ _).mpr ⟨z/3^pay w,rfl,?_⟩⟩
    have e := Nat.mod_add_div z (3^pay w)
    rw [h] at e
    exact e.symm

theorem future_residue {w : List Branch} (A : Addr w) (z : Nat) :
    Future w z ↔ z %2^pay w=A.r := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,rfl,_⟩ := (A.spec z y).mp h
    rw [Nat.mul_comm (2^pay w) t, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt A.hr]
  · intro h
    refine ⟨A.s+3^pay w*(z/2^pay w),(A.spec _ _).mpr ⟨z/2^pay w,?_,rfl⟩⟩
    have e := Nat.mod_add_div z (2^pay w)
    rw [h] at e
    exact e.symm

theorem mixed_cylinder (u v : List Branch) :
    ∃ z < 3^pay u*2^pay v, ∀ x, (Past u x ∧ Future v x) ↔ x%(3^pay u*2^pay v)=z := by
  obtain ⟨A⟩ := cylinders u
  obtain ⟨B⟩ := cylinders v
  obtain ⟨z,hz,h⟩ := mixed_residue_cell _ _ _ _ A.hs B.hr
  exact ⟨z,hz,fun x => by rw [past_residue A, future_residue B]; exact h x⟩

theorem some_path (n x : Nat) : ∃ w, w.length=n ∧ path w x (iter n x) := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨b,t,rfl⟩ := input_cover x
    obtain ⟨w,hw,hq⟩ := ih (ret (inp b t))
    refine ⟨b::w,by simp [hw],?_⟩
    refine ⟨t,rfl,?_⟩
    change path w (out b t) (iter n (ret (inp b t)))
    rwa [← local_affine b t]

def residueCount (m r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => residueCount m r n + if n%m=r then 1 else 0

theorem residue_count_eq (m r N : Nat) (hm : 0<m) (hr : r<m) :
    residueCount m r N = N/m + if r<N%m then 1 else 0 := by
  induction N with
  | zero => simp [residueCount]
  | succ n ih =>
    rw [residueCount,ih]
    have hm' : n%m<m := Nat.mod_lt _ hm
    by_cases h1 : m=1
    · subst m
      have hr' : r=0 := by omega
      subst r
      simp [Nat.mod_one]
    · have h1' : 1<m := by omega
      have e1 : 1%m=1 := Nat.mod_eq_of_lt h1'
      have e2 : 1/m=0 := Nat.div_eq_of_lt h1'
      have divE : (n+1)/m = n/m + (if m≤n%m+1 then 1 else 0) := by
        rw [Nat.add_div hm,e1,e2,Nat.add_zero]
      have modE : (n+1)%m = (n%m+1)%m := by
        rw [Nat.add_mod,e1]
      rw [divE,modE]
      by_cases hlt : n%m+1<m
      · rw [if_neg (by omega : ¬m≤n%m+1),Nat.mod_eq_of_lt hlt]
        by_cases hrlt : r<n%m
        · rw [if_pos hrlt, if_neg (by omega : n%m≠r),
            if_pos (by omega : r<n%m+1)]
        · by_cases hre : n%m=r
          · rw [if_neg hrlt,if_pos hre,if_pos (by omega : r<n%m+1)]
          · rw [if_neg hrlt,if_neg hre,if_neg (by omega : ¬ r<n%m+1)]
      · have he : n%m+1=m := by omega
        rw [he,Nat.mod_self,if_pos (Nat.le_refl _), if_neg (Nat.not_lt_zero _)]
        by_cases hre : n%m=r
        · rw [if_pos hre, if_neg (by omega : ¬ r<n%m)]
        · rw [if_neg hre, if_pos (by omega : r<n%m)]
#print axioms local_affine
#print axioms out_label_inj
#print axioms append_branch
#print axioms small_congruence
#print axioms lift_for_branch
#print axioms anchor_lt
#print axioms extend_addr
#print axioms cylinders

#print axioms inp_label_inj
#print axioms input_cover
#print axioms ret_inj
#print axioms iter_ret_inj
#print axioms path_eval
#print axioms path_equal_word
#print axioms output_word_unique

#print axioms two_pow_mod_three
#print axioms three_inv_mod_two_power
#print axioms odd_power_inv_mod_two_power
#print axioms mixed_residue_exists
#print axioms dvd_difference_of_remainders
#print axioms mixed_residue_unique
#print axioms mixed_residue_cell

#print axioms past_residue
#print axioms future_residue
#print axioms mixed_cylinder
#print axioms some_path
#print axioms residue_count_eq

end W18TwoSided
