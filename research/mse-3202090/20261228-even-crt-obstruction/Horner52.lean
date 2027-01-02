import Lean

namespace CubicHeight

def weight (m : Nat) (a : Nat) (i : Bool) : Nat := 3*a + if i then m else 0

def mono (q u a : Nat) (i : Bool) : Nat := q^a * if i then u else 1

theorem cubeUpper (q u a m : Nat) (i : Bool) (h : u^3 ≤ 8*q^m) :
    mono q u a i ^ 3 ≤ 8*q^weight m a i := by
  cases i
  · simp [mono,weight,← Nat.pow_mul, Nat.mul_comm 3 a]
    omega
  · simp only [mono,weight,if_true,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 3 a,Nat.pow_add]
    have H := Nat.mul_le_mul_left (q^(a*3)) h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H

theorem cubeLower (q u a m : Nat) (i : Bool) (h : q^m ≤ 8*u^3) :
    q^weight m a i ≤ 8*mono q u a i ^ 3 := by
  cases i
  · simp [mono,weight,← Nat.pow_mul, Nat.mul_comm 3 a]
    omega
  · simp only [mono,weight,if_true,Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm 3 a,Nat.pow_add]
    have H := Nat.mul_le_mul_left (q^(a*3)) h
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using H

theorem ladder (q T wa wb : Nat) (h : T^3 ≤ q) (le : wa ≤ wb) :
    (T^wb)^3*q^wa ≤ (T^wa)^3*q^wb := by
  let d := wb-wa
  have hd : wb=wa+d := by omega
  rw [hd, Nat.pow_add T, Nat.pow_add q, Nat.mul_pow]
  have H := Nat.pow_le_pow_left h d
  rw [← Nat.pow_mul, Nat.mul_comm 3 d, Nat.pow_mul] at H
  calc
    _ = ((T^wa)^3*q^wa)*(T^d)^3 := by ac_rfl
    _ ≤ ((T^wa)^3*q^wa)*q^d := Nat.mul_le_mul_left _ H
    _ = _ := by ac_rfl

theorem dominates (q T u a b m : Nat) (i j : Bool)
    (hq : T^3 ≤ q) (up : u^3 ≤ 8*q^m) (lo : q^m ≤ 8*u^3)
    (wle : weight m a i ≤ weight m b j) :
    T^weight m b j * mono q u a i ≤ 4*T^weight m a i*mono q u b j := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, show (4:Nat)^3=64 by decide]
  let A := (T^weight m a i)^3
  let B := (T^weight m b j)^3
  let Q := q^weight m a i
  let R := q^weight m b j
  change B*(mono q u a i)^3 ≤ 64*A*(mono q u b j)^3
  have h1 := Nat.mul_le_mul_left B (cubeUpper q u a m i up)
  have h2 := Nat.mul_le_mul_left 8 (ladder q T _ _ hq wle)
  have h3 := Nat.mul_le_mul_left (8*A) (cubeLower q u b m j lo)
  change B*(mono q u a i)^3 ≤ B*(8*Q) at h1
  change 8*(B*Q) ≤ 8*(A*R) at h2
  change 8*A*R ≤ 8*A*(8*(mono q u b j)^3) at h3
  have e : 8*A*(8*(mono q u b j)^3) = 64*A*(mono q u b j)^3 := by grind
  rw [e] at h3
  exact Nat.le_trans h1 (Nat.le_trans (show B*(8*Q) ≤ 8*A*R by
    rw [show B*(8*Q)=8*(B*Q) by ac_rfl,show 8*A*R=8*(A*R) by ac_rfl]
    exact h2) h3)

abbrev Term := Int × Nat × Bool

def tEval (x u : Int) (t : Term) : Int := t.1 * x^t.2.1 * if t.2.2 then u else 1

def coeffWeight (m T : Nat) (t : Term) : Nat := t.1.natAbs*T^weight m t.2.1 t.2.2

theorem tEval_abs (x u : Int) (t : Term) :
    (tEval x u t).natAbs = t.1.natAbs * mono x.natAbs u.natAbs t.2.1 t.2.2 := by
  rcases t with ⟨c,a,i⟩
  cases i <;> simp [tEval,mono,Int.natAbs_mul,Int.natAbs_pow,Nat.mul_assoc]

theorem boundTail (x u : Int) (T b m : Nat) (j : Bool) (ts : List Term)
    (hq : T^3 ≤ x.natAbs) (up : u.natAbs^3 ≤ 8*x.natAbs^m) (lo : x.natAbs^m ≤ 8*u.natAbs^3)
    (hw : ∀ t ∈ ts, weight m t.2.1 t.2.2 ≤ weight m b j) :
    T^weight m b j * ((ts.map (tEval x u)).sum).natAbs ≤
      4*(ts.map (coeffWeight m T)).sum*mono x.natAbs u.natAbs b j := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    have ht := Nat.mul_le_mul_left t.1.natAbs
      (dominates x.natAbs T u.natAbs t.2.1 b m t.2.2 j hq up lo (hw t (by simp)))
    have hs := ih (fun z hz => hw z (by simp [hz]))
    have h0 := Nat.mul_le_mul_left (T^weight m b j)
      (Int.natAbs_add_le (tEval x u t) (List.map (tEval x u) ts).sum)
    rw [Nat.mul_add,tEval_abs] at h0
    unfold coeffWeight at *
    grind

#print axioms dominates
#print axioms boundTail


theorem certificateRejects (x u : Int) (T b m s : Nat) (j : Bool) (c : Int)
    (ts : List Term)
    (Tpos : 0<T) (uPos : 0<u.natAbs)
    (hq : T^3 ≤ x.natAbs) (up : u.natAbs^3 ≤ 8*x.natAbs^m) (lo : x.natAbs^m ≤ 8*u.natAbs^3)
    (hw : ∀ t ∈ ts, weight m t.2.1 t.2.2 ≤ weight m b j)
    (lead : 4*(ts.map (coeffWeight m T)).sum < c.natAbs*T^weight m b j)
    (hdeg : weight m b j ≤ 3*s)
    (bound : 4*c.natAbs ≤ T^(3*s-weight m b j)) :
    ¬ (x^s) ∣ (tEval x u (c,b,j)+(ts.map (tEval x u)).sum) := by
  let L := mono x.natAbs u.natAbs b j
  let d := weight m b j
  let ca := c.natAbs
  let top := tEval x u (c,b,j)
  let tail := (ts.map (tEval x u)).sum
  have qpos : 0<x.natAbs := by
    exact Nat.lt_of_lt_of_le (Nat.pow_pos Tpos) hq
  have Lpos : 0<L := by
    unfold L mono
    apply Nat.mul_pos (Nat.pow_pos qpos)
    cases j <;> simp [uPos]
  have absTop : top.natAbs=ca*L := tEval_abs _ _ _
  have htail := boundTail x u T b m j ts hq up lo hw
  change T^d * tail.natAbs ≤ 4*(ts.map (coeffWeight m T)).sum*L at htail
  have A := Nat.mul_lt_mul_of_pos_right lead Lpos
  change 4*(ts.map (coeffWeight m T)).sum*L < ca*T^d*L at A
  have B : T^d * tail.natAbs < T^d * top.natAbs := by
    rw [absTop]
    exact Nat.lt_of_le_of_lt htail (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using A)
  have smallTail := Nat.lt_of_mul_lt_mul_left B
  have nz : top+tail≠0 := by
    intro hz
    have E : top = -tail := by omega
    rw [E,Int.natAbs_neg] at smallTail
    omega
  have H : ((2*ca)*L)^3 ≤ (x.natAbs^s)^3 := by
    let D := 3*s-d
    have de : d+D=s*3 := by omega
    have bound2 := Nat.pow_le_pow_left bound 3
    rw [← Nat.pow_mul,Nat.mul_comm (3*s-weight m b j) 3,Nat.pow_mul] at bound2
    change (4*ca)^3 ≤ (T^3)^D at bound2
    have C := Nat.le_trans bound2 (Nat.pow_le_pow_left hq D)
    have U := cubeUpper x.natAbs u.natAbs b m j up
    change L^3 ≤ 8*x.natAbs^d at U
    calc
      ((2*ca)*L)^3 = (2*ca)^3*L^3 := Nat.mul_pow _ _ _
      _ ≤ (2*ca)^3*(8*x.natAbs^d) := Nat.mul_le_mul_left _ U
      _ = (4*ca)^3*x.natAbs^d := by rw [Nat.mul_pow,Nat.mul_pow]; grind
      _ ≤ x.natAbs^D*x.natAbs^d := Nat.mul_le_mul_right _ C
      _ = (x.natAbs^s)^3 := by rw [Nat.mul_comm,← Nat.pow_add,de,Nat.pow_mul]
  have H' := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp H
  have hsum : (top+tail).natAbs < x.natAbs^s := by
    have h1 := Int.natAbs_add_le top tail
    rw [absTop] at smallTail h1
    rw [Nat.mul_assoc] at H'
    omega
  intro hd
  have v := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at v
  exact (Nat.not_le_of_lt hsum) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) v)

#print axioms certificateRejects

end CubicHeight

namespace CubicCertificate
open CubicHeight

def ev (x : Int) : List Int → Int
  | [] => 0
  | a::L => a+x*ev x L

def addPoly : List Int → List Int → List Int
  | [], B => B
  | A, [] => A
  | a::A,b::B => (a+b)::addPoly A B

def scalePoly (a : Int) (P : List Int) := P.map (a*·)

def mulX (P : List Int) : List Int :=
  addPoly (0::scalePoly (-2) P)
    (addPoly (0::0::scalePoly (-3) P) (0::0::0::scalePoly (-1) P))

def xfun (u : Int) := -2*u-3*u^2-u^3

def powX : Nat → List Int → List Int
  | 0,P => P
  | n+1,P => mulX (powX n P)

def termSub (t : Term) : List Int :=
  powX t.2.1 (if t.2.2 then [0,t.1] else [t.1])

def subst : List Term → List Int
  | [] => []
  | t::ts => addPoly (termSub t) (subst ts)

theorem evAdd (x : Int) (A B : List Int) :
    ev x (addPoly A B) = ev x A + ev x B := by
  induction A generalizing B with
  | nil => simp [ev,addPoly]
  | cons a A ih =>
    cases B with
    | nil => simp [ev,addPoly]
    | cons b B =>
      simp only [ev,addPoly,ih]
      grind

theorem evScale (x k : Int) (P : List Int) :
    ev x (scalePoly k P) = k * ev x P := by
  induction P with
  | nil => simp [ev,scalePoly]
  | cons p P ih =>
    simp only [scalePoly, List.map_cons, ev] at ih ⊢
    rw [ih]
    grind

theorem evMulX (u : Int) (P : List Int) :
    ev u (mulX P) = xfun u*ev u P := by
  simp only [mulX, evAdd, ev, evScale, xfun]
  grind

theorem evPowX (u : Int) (n : Nat) (P : List Int) :
    ev u (powX n P)=xfun u^n*ev u P := by
  induction n with
  | zero => simp [powX]
  | succ n ih =>
    rw [powX,evMulX,ih,Int.pow_succ]
    grind

theorem evTerm (u : Int) (t : Term) :
    ev u (termSub t)=tEval (xfun u) u t := by
  rcases t with ⟨c,a,i⟩
  cases i <;> simp [termSub,evPowX,ev,tEval,Int.mul_comm,Int.mul_assoc]

theorem evSubst (u : Int) (ts : List Term) :
    ev u (subst ts)=(ts.map (tEval (xfun u) u)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [subst,evAdd,evTerm,ih]

theorem prefixDvd (u : Int) (P : List Int) (s : Nat)
    (h : (P.take s).all (·==0)=true) : u^s∣ev u P := by
  induction s generalizing P with
  | zero => exact ⟨ev u P,by simp⟩
  | succ s ih =>
    cases P with
    | nil => exact ⟨0,by simp [ev]⟩
    | cons a P =>
      simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨k,hk⟩ := ih P h.2
      refine ⟨k,?_⟩
      rw [ev,h.1,Int.zero_add,hk,Int.pow_succ]
      grind

theorem powCongDvd (v x y : Int) (n : Nat) (h : v∣x-y) : v∣x^n-y^n := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := ih
    refine ⟨x^n*a+b*y,?_⟩
    calc
      x^(n+1)-y^(n+1)=x^n*(x-y)+(x^n-y^n)*y := by rw [Int.pow_succ,Int.pow_succ]; grind
      _ = v*(x^n*a+b*y) := by rw [ha,hb]; grind

theorem evalCongDvd (v x y u : Int) (ts : List Term) (h : v∣x-y) :
    v∣(ts.map (tEval x u)).sum-(ts.map (tEval y u)).sum := by
  induction ts with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    have tCong : v∣tEval x u t-tEval y u t := by
      obtain ⟨a,ha⟩ := powCongDvd v x y t.2.1 h
      refine ⟨t.1*a*(if t.2.2 then u else 1),?_⟩
      unfold tEval
      grind
    obtain ⟨a,ha⟩ := tCong
    obtain ⟨b,hb⟩ := ih
    refine ⟨a+b,?_⟩
    simp only [List.map_cons,List.sum_cons]
    grind

theorem certificateDivides (x u : Int) (s : Nat) (ts : List Term)
    (hshift : x^s ∣ x-xfun u) (hu : x∣u)
    (hprefix : ((subst ts).take s).all (·==0)=true) :
    x^s∣(ts.map (tEval x u)).sum := by
  obtain ⟨k,hk⟩ := hu
  have divp : x^s∣u^s := by
    refine ⟨k^s,?_⟩
    rw [hk,Int.mul_pow]
  have evd := Int.dvd_trans divp (prefixDvd u _ s hprefix)
  rw [evSubst] at evd
  have c := evalCongDvd (x^s) x (xfun u) u ts hshift
  obtain ⟨a,ha⟩ := c
  obtain ⟨b,hb⟩ := evd
  exact ⟨a+b,by grind⟩

#print axioms evSubst
#print axioms certificateDivides

end CubicCertificate

namespace CubicApplication
open CubicHeight CubicCertificate

theorem gap (p : Nat) (hp : 0<p) : (p-1)^3+p≤p^3 := by
  let y := p-1
  have hy : y+1=p := by omega
  have h1 := Nat.pow_le_pow_left (show y≤p by omega) 2
  have h2 := Nat.mul_le_mul_left y h1
  have H : y^3 = y*y^2 := by grind
  rw [← H] at h2
  have h3 := Nat.le_self_pow (by decide : 2≠0) p
  have E : p^3=y*p^2+p^2 := by grind
  change y^3+p≤p^3
  rw [E]
  exact Nat.add_le_add h2 h3

theorem abs_u (p : Nat) (hp : 3≤p) (e : Int) (he : e=1 ∨ e= -1) :
    p-1 ≤ (e*p-1).natAbs ∧ (e*p-1).natAbs ≤ p+1 := by
  rcases he with rfl|rfl
  · have hp' : (1:Int) ≤ p := by omega
    have h : (1*(p:Int)-1).natAbs=p-1 := by
      have H : ((p-1:Nat):Int)=1*(p:Int)-1 := by omega
      rw [← H,Int.natAbs_natCast]
    rw [h]
    omega
  · have h : (-1*(p:Int)-1).natAbs=p+1 := by
      have H : ((p+1:Nat):Int)=(p:Int)+1 := by omega
      rw [show -1*(p:Int)-1= -((p:Int)+1) by grind, Int.natAbs_neg,← H,Int.natAbs_natCast]
    rw [h]
    omega

theorem signedBoundOfDivides (p q m s T b : Nat) (e c : Int) (j : Bool) (ts : List Term)
    (hp : 3≤p) (hq : q<p) (Ts : 0<T) (Tq : T^3≤q) (sm : s≤m)
    (he : e=1∨e= -1) (div : (e*q)∣(e*p-1))
    (hw : ∀ t ∈ ts, weight m t.2.1 t.2.2 ≤ weight m b j)
    (lead : 4*(ts.map (coeffWeight m T)).sum < c.natAbs*T^weight m b j)
    (hdeg : weight m b j ≤ 3*s)
    (bound : 4*c.natAbs ≤ T^(3*s-weight m b j))
    (hproof : ∀ x u : Int, x^s∣x-xfun u → x∣u → x^s∣(tEval x u (c,b,j)+(ts.map (tEval x u)).sum))
    (eq : p^3+q=q^m+p) : False := by
  let x := e*(q:Int)
  let u := e*(p:Int)-1
  have eqI : (p:Int)^3+q=(q:Int)^m+p := by
    have E := congrArg (fun n : Nat => (n:Int)) eq
    simpa only [Int.natCast_add,Int.natCast_pow] using E
  have xAbs : x.natAbs=q := by
    rcases he with rfl|rfl <;> simp [x]
  have exactShift : x-xfun u=e*(q:Int)^m := by
    rcases he with rfl|rfl <;> unfold x u xfun <;> grind
  have hshift : x^s∣x-xfun u := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [exactShift,Int.natAbs_pow,xAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rcases he with rfl|rfl <;> simp <;> exact Nat.pow_dvd_pow q sm
  have hn1 := gap p (by omega)
  have hsmall : (p-1)^3≤q^m := by omega
  have hbig : q^m≤p^3 := by omega
  have ⟨uLow,uHigh⟩ := abs_u p hp e he
  change p-1≤u.natAbs at uLow
  change u.natAbs≤p+1 at uHigh
  have up : u.natAbs^3≤8*x.natAbs^m := by
    rw [xAbs]
    have h := Nat.pow_le_pow_left (show u.natAbs≤2*(p-1) by omega) 3
    have h' : (2*(p-1))^3=8*(p-1)^3 := by rw [Nat.mul_pow]
    rw [h'] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ hsmall)
  have lo : x.natAbs^m≤8*u.natAbs^3 := by
    rw [xAbs]
    have h := Nat.pow_le_pow_left (show p≤2*u.natAbs by omega) 3
    have h' : (2*u.natAbs)^3=8*u.natAbs^3 := by rw [Nat.mul_pow]
    rw [h'] at h
    exact Nat.le_trans hbig h
  have h := certificateRejects x u T b m s j c ts Ts (by omega) (by rw [xAbs]; exact Tq)
    up lo hw lead hdeg bound
  exact h (hproof x u hshift div)

#print axioms signedBoundOfDivides

end CubicApplication

namespace CubicHorner
open CubicHeight CubicCertificate

def scan (a b : Int) : List Int → List Int
  | [] => [-3*a-b,-a]
  | p::P => (-2*p-3*a-b)::scan p a P

def mulFast (P : List Int) := 0::scan 0 0 P

def hPoly : List (Int×Int) → List Int
  | [] => []
  | (b,a)::Q => addPoly [b,a] (mulFast (hPoly Q))

def hEval (x u : Int) : List (Int×Int) → Int
  | [] => 0
  | (b,a)::Q => b+a*u+x*hEval x u Q

def pairTerms (i : Nat) : List (Int×Int) → List Term
  | [] => []
  | (b,a)::Q => (b,i,false)::(a,i,true)::pairTerms (i+1) Q

theorem scan_ev (u a b : Int) (P : List Int) :
    ev u (scan a b P) = (-2-3*u-u^2)*ev u P-(3+u)*a-b := by
  induction P generalizing a b with
  | nil => simp only [scan,ev]; grind
  | cons p P ih =>
    simp only [scan,ev,ih]
    grind

theorem mulFast_ev (u : Int) (P : List Int) :
    ev u (mulFast P)=xfun u*ev u P := by
  simp only [mulFast,ev,scan_ev,xfun]
  grind

theorem hPoly_ev (u : Int) (Q : List (Int×Int)) :
    ev u (hPoly Q) = hEval (xfun u) u Q := by
  induction Q with
  | nil => rfl
  | cons z Q ih =>
    rcases z with ⟨b,a⟩
    simp only [hPoly,hEval,evAdd,mulFast_ev,ih,ev]
    grind

theorem pairTerms_ev (x u : Int) (i : Nat) (Q : List (Int×Int)) :
    ((pairTerms i Q).map (tEval x u)).sum = x^i*hEval x u Q := by
  induction Q generalizing i with
  | nil => simp [pairTerms,hEval]
  | cons z Q ih =>
    rcases z with ⟨b,a⟩
    simp only [pairTerms,List.map_cons,List.sum_cons,ih,hEval,tEval,if_true,if_false,
      Bool.false_eq_true,Int.mul_one,Int.pow_succ]
    grind

theorem hornerDivides (x u : Int) (s : Nat) (Q : List (Int×Int))
    (hshift : x^s ∣ x-xfun u) (hu : x∣u)
    (hprefix : ((hPoly Q).take s).all (·==0)=true) :
    x^s∣((pairTerms 0 Q).map (tEval x u)).sum := by
  obtain ⟨k,hk⟩ := hu
  have dv : x^s∣u^s := ⟨k^s,by rw [hk,Int.mul_pow]⟩
  have H := Int.dvd_trans dv (prefixDvd u _ s hprefix)
  rw [hPoly_ev] at H
  obtain ⟨a,ha⟩ := H
  obtain ⟨b,hb⟩ := evalCongDvd (x^s) x (xfun u) u (pairTerms 0 Q) hshift
  simp only [pairTerms_ev,Int.pow_zero,Int.one_mul] at hb ⊢
  exact ⟨a+b,by grind⟩

#print axioms hPoly_ev
#print axioms hornerDivides
end CubicHorner

namespace CubicCaseH52
open CubicHeight CubicCertificate CubicApplication CubicHorner

theorem filterEraseZero (x u : Int) (ts : List Term) :
    ((ts.filter (fun t => t.1 != 0)).map (tEval x u)).sum=(ts.map (tEval x u)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1=0
    · simp [h,ih,tEval]
    · simp [h,ih]

def coeff52 : Int := -22076843846763287446453380826377001893888
def pairs52 : List (Int×Int) := [
  (0, -98281119042950195496779888424392851456),
  (-49140559521475097748389944212196425728, 1491112163667357792654423061394922405888),
  (708700662192572573015919072538313883648, -9325280334833317532992287926730335715328),
  (-4152613665562874691999125259554268381184, 30174313132329956165707159626831122923520),
  (12255111291971242822065231119366012010496, -50706010594859663733558383657006514831360),
  (-17624521772028802925093489346892821168128, 37535065654148008825072746536792122982400),
  (9138738742087600201484115810932878213120, -25999404062257408144224257434358149808128),
  (-9729437523735086439326075115899124187136, 119109964977018687198638842898022114787328),
  (52591817040569040548847014632385796898816, -215734622818017680374758226639649897447424),
  (-72717483535574143702411366862443742494720, 79448350646464285570220089119610272481280),
  (2427213623964659729642597521744770105344, 80376040683122292888342183706983418298368),
  (30240162836527797583129991184846648508416, 47020385771601546580628285477088208617472),
  (36717578297572188826532895038160347594752, -96993282278554659658862237277371525758976),
  (-19880495904585297411208115194139462598656, -126725936119983234613901069036196313694208),
  (-63986912247069358131635508864570326253568, 163724029849634951774821241858753187282944),
  (40728808919311281525428095559703495442432, -18976994728414891162872273182796751568896),
  (4079614941454146970209684652268239978496, 6452827482433005050727390449219561062400),
  (6811256788830620515554198949953756200960, -22076843846763287446453380826377001893888),
  (-5318008322512856685664218902509958201344, 0),
  (-1268778512119877355472111323951409397760, 0),
  (-565965640485456570143426602562379317248, 0),
  (-332453067336724278238719483821116358656, 0),
  (-232227539098964748361889417808800907264, 0),
  (-183530957516665947919717631744075104256, 0),
  (-159027627001559271432113085520664330240, 0),
  (-147671454101254422961425911415660609536, 0),
  (-144365063801470983533457200129168769024, 0),
  (-146469403759847085803000734094195425280, 0),
  (-152414845683092470136415349891066945536, 0),
  (-161060010908216048453526195357063790592, 0),
  (-171348554459036928819008145526873981952, 0),
  (-182102220329887842645334214757160704000, 0),
  (-191897527583510664231046523182742486232, 0),
  (-199023898392151783283610571142985731984, 0),
  (-201548488357333831855410154491357405719, 0),
  (-197524665819912388041478893502619604762, 0),
  (-185371443467907693229091136198344635658, 0),
  (-164408185344223811235626837680610295652, 0),
  (-135442141413488362429790964563066654740, 0),
  (-101182382783170475999363851359228445756, 0),
  (-66140542528898582091254916039997892070, 0),
  (-35688625175801929301064125176777160507, 0),
  (-14238726922034682735444401471336898731, 0),
  (-3180375021457097594135914489608865373, 0)
]
def first52 : List Term := [
  (-98281119042950195496779888424392851456, 0, true),
  (-49140559521475097748389944212196425728, 1, false),
  (1491112163667357792654423061394922405888, 1, true),
  (708700662192572573015919072538313883648, 2, false),
  (-9325280334833317532992287926730335715328, 2, true),
  (-4152613665562874691999125259554268381184, 3, false),
  (30174313132329956165707159626831122923520, 3, true),
  (12255111291971242822065231119366012010496, 4, false),
  (-50706010594859663733558383657006514831360, 4, true),
  (-17624521772028802925093489346892821168128, 5, false),
  (37535065654148008825072746536792122982400, 5, true),
  (9138738742087600201484115810932878213120, 6, false),
  (-25999404062257408144224257434358149808128, 6, true),
  (-9729437523735086439326075115899124187136, 7, false),
  (119109964977018687198638842898022114787328, 7, true),
  (52591817040569040548847014632385796898816, 8, false),
  (-215734622818017680374758226639649897447424, 8, true),
  (-72717483535574143702411366862443742494720, 9, false),
  (79448350646464285570220089119610272481280, 9, true),
  (2427213623964659729642597521744770105344, 10, false),
  (80376040683122292888342183706983418298368, 10, true),
  (30240162836527797583129991184846648508416, 11, false),
  (47020385771601546580628285477088208617472, 11, true),
  (36717578297572188826532895038160347594752, 12, false),
  (-96993282278554659658862237277371525758976, 12, true),
  (-19880495904585297411208115194139462598656, 13, false),
  (-126725936119983234613901069036196313694208, 13, true),
  (-63986912247069358131635508864570326253568, 14, false),
  (163724029849634951774821241858753187282944, 14, true),
  (40728808919311281525428095559703495442432, 15, false),
  (-18976994728414891162872273182796751568896, 15, true),
  (4079614941454146970209684652268239978496, 16, false),
  (6452827482433005050727390449219561062400, 16, true),
  (6811256788830620515554198949953756200960, 17, false)
]
def last52 : List Term := [
  (-5318008322512856685664218902509958201344, 18, false),
  (-1268778512119877355472111323951409397760, 19, false),
  (-565965640485456570143426602562379317248, 20, false),
  (-332453067336724278238719483821116358656, 21, false),
  (-232227539098964748361889417808800907264, 22, false),
  (-183530957516665947919717631744075104256, 23, false),
  (-159027627001559271432113085520664330240, 24, false),
  (-147671454101254422961425911415660609536, 25, false),
  (-144365063801470983533457200129168769024, 26, false),
  (-146469403759847085803000734094195425280, 27, false),
  (-152414845683092470136415349891066945536, 28, false),
  (-161060010908216048453526195357063790592, 29, false),
  (-171348554459036928819008145526873981952, 30, false),
  (-182102220329887842645334214757160704000, 31, false),
  (-191897527583510664231046523182742486232, 32, false),
  (-199023898392151783283610571142985731984, 33, false),
  (-201548488357333831855410154491357405719, 34, false),
  (-197524665819912388041478893502619604762, 35, false),
  (-185371443467907693229091136198344635658, 36, false),
  (-164408185344223811235626837680610295652, 37, false),
  (-135442141413488362429790964563066654740, 38, false),
  (-101182382783170475999363851359228445756, 39, false),
  (-66140542528898582091254916039997892070, 40, false),
  (-35688625175801929301064125176777160507, 41, false),
  (-14238726922034682735444401471336898731, 42, false),
  (-3180375021457097594135914489608865373, 43, false)
]
def tail52 : List Term := first52++last52

theorem h52Terms :
    (pairTerms 0 pairs52).filter (fun t => t.1 != 0) = first52++(coeff52,17,true)::last52 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prefix52 : ((hPoly pairs52).take 52).all (·==0)=true := by decide +kernel

theorem h52Proof : ∀ x u : Int, x^52∣x-xfun u → x∣u →
    x^52∣(tEval x u (coeff52,17,true)+(tail52.map (tEval x u)).sum) := by
  intro x u hshift hu
  have Hd := hornerDivides x u 52 pairs52 hshift hu prefix52
  rw [← filterEraseZero,h52Terms] at Hd
  simpa [tail52,List.map_append,List.sum_append,Int.add_comm,Int.add_left_comm,Int.add_assoc] using Hd


theorem exact88_large (p q : Nat) (e : Int) (hp : 3≤p) (hqp : q<p)
    (hlarge : 16974593≤q) (he : e=1∨e= -1) (hd : (e*q)∣(e*p-1))
    (eq : p^3+q=q^88+p) : False := by
  apply signedBoundOfDivides p q 88 52 257 17 e coeff52 true tail52 hp hqp
    (by decide) hlarge (by decide) he hd ?_ (by decide +kernel)
    (by decide) (by decide +kernel) h52Proof eq
  have H : tail52.all (fun t => decide (weight 88 t.2.1 t.2.2 ≤ weight 88 17 true)) = true := by
    decide +kernel
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp H t ht)

#print axioms exact88_large

theorem exact92_large (p q : Nat) (e : Int) (hp : 3≤p) (hqp : q<p)
    (hlarge : 2815166528≤q) (he : e=1∨e= -1) (hd : (e*q)∣(e*p-1))
    (eq : p^3+q=q^92+p) : False := by
  apply signedBoundOfDivides p q 92 52 1412 17 e coeff52 true tail52 hp hqp
    (by decide) hlarge (by decide) he hd ?_ (by decide +kernel)
    (by decide) (by decide +kernel) h52Proof eq
  have H : tail52.all (fun t => decide (weight 92 t.2.1 t.2.2 ≤ weight 92 17 true)) = true := by
    decide +kernel
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp H t ht)

#print axioms exact92_large

theorem exact94_large (p q : Nat) (e : Int) (hp : 3≤p) (hqp : q<p)
    (hlarge : 146947188933≤q) (he : e=1∨e= -1) (hd : (e*q)∣(e*p-1))
    (eq : p^3+q=q^94+p) : False := by
  apply signedBoundOfDivides p q 94 52 5277 17 e coeff52 true tail52 hp hqp
    (by decide) hlarge (by decide) he hd ?_ (by decide +kernel)
    (by decide) (by decide +kernel) h52Proof eq
  have H : tail52.all (fun t => decide (weight 94 t.2.1 t.2.2 ≤ weight 94 17 true)) = true := by
    decide +kernel
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp H t ht)

#print axioms exact94_large

#print axioms prefix52
end CubicCaseH52
