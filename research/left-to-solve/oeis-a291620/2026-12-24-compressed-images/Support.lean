import Init
import Init.Data.Nat.Coprime
namespace RowlandImage

def row (i : Nat) : Nat → Nat
  | 0 => 2*i
  | n+1 => row i n + Nat.gcd (n+2) (row i n)

def maximum (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => max (maximum i n) (Nat.gcd (n+2) (row i n))

theorem maximum_bound (i n : Nat) : maximum i n ≤ n+1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [maximum]
    have hp := Nat.le_of_dvd (show 0 < n+2 by omega) (Nat.gcd_dvd_left (n+2) (row i n))
    omega

theorem joined {i j n : Nat} (h : row i n = row j n) (r : Nat) :
    row i (n+r) = row j (n+r) ∧
    max (n+1) (maximum i (n+r)) = max (n+1) (maximum j (n+r)) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨h,by have := maximum_bound i n; have := maximum_bound j n; omega⟩
  | succ r ih =>
    rw [← Nat.add_assoc, maximum, maximum, row, row, ih.1]
    refine ⟨rfl,?_⟩
    have e := ih.2
    omega

def candidate (i p : Nat) : Prop :=
  i ≤ p ∧ (∃ n, maximum i n = p) ∧
  ¬ (∃ j, 2 ≤ j ∧ j < i ∧ j ≤ p ∧ ∃ n, maximum j n = p)

theorem join_excludes {i j n : Nat} (hj : 2 ≤ j) (hji : j < i) (hi : n+1<i)
    (h : row i n = row j n) : ∀ p, ¬ candidate i p := by
  rintro p ⟨hp,⟨k,hk⟩,no⟩
  have hb := maximum_bound i k
  have hh := (joined h (k-n)).2
  rw [show n+(k-n)=k by omega,hk] at hh
  exact no ⟨j,hj,hji,by omega,k,by omega⟩

theorem gcd_odd {k x : Nat} (h : x % 2 = 1) : Nat.gcd k x % 2 = 1 := by
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_right k x
  rw [ha,Nat.mul_mod] at h
  by_cases hz : Nat.gcd k x % 2 = 0
  · simp [hz] at h
  · omega

theorem coprime_two (t : Nat) : Nat.Coprime 2 (2*t+1) := by
  rw [Nat.Coprime,Nat.gcd_rec]
  rw [show (2*t+1)%2=1 by omega,Nat.gcd_one_left]

theorem strip_twos (e m t : Nat) :
    Nat.gcd (2^e*m) (2*t+1) = Nat.gcd m (2*t+1) := by
  induction e with
  | zero => simp
  | succ e he =>
    rw [Nat.pow_succ, Nat.mul_comm (2^e) 2, Nat.mul_assoc, (coprime_two t).gcd_mul_left_cancel, he]

def step (k t : Nat) : Nat := t+(Nat.gcd k (2*t+1)-1)/2

theorem step_strip_twos (e m t : Nat) : step (2^e*m) t=step m t := by
  simp only [step,strip_twos]

theorem shift_step {M k : Nat} (h : k ∣ M) (t q : Nat) :
    step k (t+M*q) = step k t+M*q := by
  obtain ⟨v,hv⟩ := h
  have e : 2*(t+M*q)+1=(2*t+1)+(2*v*q)*k := by
    rw [hv, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  simp only [step,e,Nat.gcd_add_mul_right_right]
  omega

def timeCoord (t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => step (n+3) (timeCoord t n)

theorem timeCoord_row (i : Nat) (hi : 1 ≤ i) (n : Nat) :
    row i (n+1) = 2 * timeCoord (i-1) n + (n+4) := by
  induction n with
  | zero =>
    change 2*i + Nat.gcd 2 (2*i) = 2*(i-1)+4
    rw [Nat.gcd_rec, Nat.mul_mod_right, Nat.gcd_zero_left]
    omega
  | succ n ih =>
    rw [row,ih,timeCoord]
    simp only [step]
    let t := timeCoord (i-1) n
    change 2*t+(n+4)+Nat.gcd (n+1+2) (2*t+(n+4)) =
      2*(t+(Nat.gcd (n+3) (2*t+1)-1)/2)+(n+1+4)
    have e : 2*t+(n+4)=(2*t+1)+(n+3) := by omega
    rw [show n+1+2=n+3 by omega,e,Nat.gcd_add_self_right]
    have odd := gcd_odd (k:=n+3) (x:=2*t+1) (by omega)
    omega

theorem cutoff_bridge {t u n : Nat} (hu : 1 ≤ u) (hut : u<t) (hlt : n+2<t+1)
    (h : timeCoord u n=timeCoord t n) : ∀ p, ¬ candidate (t+1) p := by
  apply join_excludes (j:=u+1) (n:=n+1) (by omega) (by omega) (by omega)
  rw [timeCoord_row _ (by omega),timeCoord_row _ (by omega)]
  rw [show u+1-1=u by omega,show t+1-1=t by omega,h]

theorem nat_mod_add_cancel {a b c M : Nat} (e : (a+c)%M=(b+c)%M) :
    a%M=b%M := by
  have h' : (Int.ofNat c + Int.ofNat a) % (Int.ofNat M) =
      (Int.ofNat c + Int.ofNat b) % (Int.ofNat M) := by
    change Int.ofNat ((c+a)%M) = Int.ofNat ((c+b)%M)
    exact congrArg Int.ofNat (show (c+a)%M=(c+b)%M by rwa [Nat.add_comm c a,Nat.add_comm c b])
  have z := Int.emod_add_cancel_left.mp h'
  change Int.ofNat (a%M) = Int.ofNat (b%M) at z
  exact Int.ofNat.inj z

/-- Only a maximum-displacement input residue can be a least preimage once
    the starting index is larger than the displacement bound. -/
theorem not_max_has_earlier (M t r B : Nat) (d : Nat → Nat)
    (per : ∀ x, d x=d (x%M)) (hr : r<M) (hb : d r≤B) (ht : B<t)
    (e : (r+d r)%M=(t+d t)%M) (hlt : d t<d r) :
    ∃ u, 1≤u ∧ u<t ∧ u+d u=t+d t := by
  let u := t+d t-d r
  have hu : 1≤u := by dsimp [u]; omega
  have hUt : u<t := by dsimp [u]; omega
  have eq : u+d r=t+d t := by dsimp [u]; omega
  have er : (u+d r)%M=(r+d r)%M := by rw [eq,e]
  have res := nat_mod_add_cancel er
  rw [Nat.mod_eq_of_lt hr] at res
  exact ⟨u,hu,hUt,by calc
    u+d u = u+d (u%M) := by rw [←per u]
    _ = u+d r := by rw [res]
    _ = t+d t := eq⟩

theorem unique_max_residue {M a b : Nat} {d : Nat → Nat} (ha:a<M) (hb:b<M)
    (cong:(a+d a)%M=(b+d b)%M) (h : d a=d b) : a=b := by
  rw [h] at cong
  have e := nat_mod_add_cancel cong
  rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e

def slice (p : Nat) (a b : Bool) (q : Nat) : Bool :=
  if q=(p-1)/2 then false else if q=p-1 then a || b else a

theorem countSlice29 (a b : Bool) :
    ((List.range 29).filter (slice 29 a b)).length + (if a && b then 1 else 0) =
    28*(if a then 1 else 0)+(if b then 1 else 0) := by
  cases a <;> cases b <;> decide
theorem countSlice31 (a b : Bool) :
    ((List.range 31).filter (slice 31 a b)).length + (if a && b then 1 else 0) =
    30*(if a then 1 else 0)+(if b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem no_extra_fills_single29 (h j : Nat) (hh : h≤7) (hj : j≤7) :
    (14+h)%29 ≠ (28+j)%29 := by omega
theorem match_cross_plus15 (h j : Nat) (hh : h≤7) (hj : j≤7) :
    ((28+h)%29=(14+j+15)%29 ↔ h=j+1) ∧
    ((14+h)%29=(28+j+15)%29 ↔ h=j) := by omega
theorem same_family_no_match (i h j : Nat) (_hi : i=14∨i=28) (hh:h≤7) (hj:j≤7) :
    (i+h)%29 ≠ (i+j+15)%29 := by omega

theorem composite_record_at_400 : maximum 400 20=21 := by decide
theorem previous_max_at_400 : maximum 400 19 < 21 := by decide

#print axioms maximum_bound
#print axioms joined
#print axioms join_excludes
#print axioms gcd_odd
#print axioms coprime_two
#print axioms strip_twos
#print axioms step_strip_twos
#print axioms shift_step
#print axioms timeCoord_row
#print axioms cutoff_bridge
#print axioms nat_mod_add_cancel
#print axioms not_max_has_earlier
#print axioms unique_max_residue
#print axioms countSlice29
#print axioms countSlice31
#print axioms no_extra_fills_single29
#print axioms match_cross_plus15
#print axioms same_family_no_match
#print axioms composite_record_at_400
#print axioms previous_max_at_400

def budget : Nat → Nat
  | 0 => 0
  | n+1 => budget n+(n+2)/2

theorem coord_monotone (t n : Nat) : t≤timeCoord t n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [timeCoord,step]; omega

theorem coord_bound (t n : Nat) : timeCoord t n≤t+budget n := by
  induction n with
  | zero => simp [timeCoord,budget]
  | succ n ih =>
    simp only [timeCoord,step,budget]
    have hd := Nat.le_of_dvd (show 0<n+3 by omega) (Nat.gcd_dvd_left (n+3) (2*timeCoord t n+1))
    omega

theorem shifted_coord (t n M q : Nat)
    (fac : ∀ z<n, ∃ e m : Nat, z+3=2^e*m ∧ m∣M) :
    timeCoord (t+M*q) n=timeCoord t n+M*q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun z h => fac z (by omega))
    obtain ⟨e,m,eq,div⟩ := fac n (by omega)
    rw [timeCoord,timeCoord,prev,eq,step_strip_twos,step_strip_twos,shift_step div]

def drift (n t : Nat) := timeCoord t n-t

theorem drift_eq_residue (n M t : Nat)
    (fac : ∀ z<n, ∃ e m : Nat, z+3=2^e*m ∧ m∣M) :
    drift n t=drift n (t%M) := by
  have eq := Nat.mod_add_div t M
  have hh := shifted_coord (t%M) n M (t/M) fac
  rw [eq] at hh
  unfold drift
  omega

theorem nonmax_residue_excludes {M t r n : Nat}
    (fac : ∀ z<n, ∃ e m : Nat, z+3=2^e*m ∧ m∣M)
    (hr : r<M) (ht : budget n<t) (hcut : n+2<t+1)
    (eq : (timeCoord r n)%M=(timeCoord t n)%M)
    (hlt : drift n t<drift n r) : ∀ p, ¬ candidate (t+1) p := by
  have eqCoord (x : Nat) : x + drift n x=timeCoord x n := by
    have := coord_monotone x n
    unfold drift
    omega
  have hBound : drift n r≤budget n := by
    have := coord_bound r n
    unfold drift
    omega
  have ee : (r+drift n r)%M=(t+drift n t)%M := by simpa only [eqCoord] using eq
  obtain ⟨u,hu,hut,h⟩ := not_max_has_earlier M t r (budget n) (drift n)
    (fun x => drift_eq_residue n M x fac) hr hBound ht ee hlt
  rw [eqCoord,eqCoord] at h
  exact cutoff_bridge hu hut hcut h

def primeNat (p : Nat) : Prop := 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

theorem prime_step (p t : Nat) (hp : primeNat p) :
    step p t=if (2*t+1)%p=0 then t+(p-1)/2 else t := by
  by_cases ha : (2*t+1)%p=0
  · simp only [ha,if_pos,step]
    rw [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero ha)]
  · simp only [if_neg ha,step]
    rcases hp.2 _ (Nat.gcd_dvd_left p (2*t+1)) with eq|eq
    · rw [eq]; rfl
    · exfalso
      have hd : p ∣ (2*t+1) := by rw [←eq]; exact Nat.gcd_dvd_right _ _
      exact ha (Nat.dvd_iff_mod_eq_zero.mp hd)

theorem fiber_loss (P H l : Nat) (hle : H≤P) (hl : 2≤l) :
    (l-1)*(2*H-P) ≤ l*H-P := by
  let s := l-2
  have eq : l=s+2 := by dsimp [s]; omega
  by_cases hpos : P≤2*H
  · rw [eq,show s+2-1=s+1 by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.add_sub_assoc hpos]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left s (show 2*H-P≤H by omega)) _
  · rw [Nat.sub_eq_zero_of_le (show 2*H≤P by omega),Nat.mul_zero]
    exact Nat.zero_le _

def both : List Bool → List Bool → Nat
  | a::as,b::bs => (if a&&b then 1 else 0)+both as bs
  | _,_ => 0
def num (a : List Bool) := (a.filter id).length
theorem intersection_lower (a b : List Bool) (len : a.length=b.length) :
    num a+num b ≤ a.length+both a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => decide
    | cons => simp at len
  | cons a as ih =>
    cases b with
    | nil => simp at len
    | cons b bs =>
      have h := ih bs (by simpa using len)
      cases a <;> cases b <;> simp [num,both] at h ⊢ <;> omega

#print axioms coord_monotone
#print axioms coord_bound
#print axioms shifted_coord
#print axioms drift_eq_residue
#print axioms nonmax_residue_excludes
#print axioms prime_step
#print axioms fiber_loss
#print axioms intersection_lower

end RowlandImage