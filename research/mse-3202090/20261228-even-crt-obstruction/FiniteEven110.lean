import Lean


namespace CubicCertificate

def ev (x : Int) : List Int → Int
  | [] => 0
  | a::L => a+x*ev x L

def addPoly : List Int → List Int → List Int
  | [], B => B
  | A, [] => A
  | a::A,b::B => (a+b)::addPoly A B

def scalePoly (a : Int) (P : List Int) := P.map (a*·)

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

end CubicCertificate
namespace CubicRemainder
open CubicCertificate

abbrev Poly3 := List Int × List Int × List Int

def step (P : Poly3) : Poly3 :=
  let (B,A,C):=P
  (addPoly (scalePoly (-1) B) (0::scalePoly (-1) C),
    addPoly B (addPoly (scalePoly (-1) A) C),addPoly A (scalePoly (-1) C))

def remainder : Nat → Poly3
  | 0 => ([1],[],[])
  | n+1 => step (remainder n)

def value (X Y : Int) (P : Poly3) : Int :=
  ev X P.1 + Y*ev X P.2.1 + Y^2*ev X P.2.2

theorem step_ev (X Y : Int) (P : Poly3) :
    value X Y (step P) = (Y-1)*value X Y P-(Y^3-Y+X)*ev X P.2.2 := by
  rcases P with ⟨B,A,C⟩
  simp only [value,step,evAdd,evScale,ev]
  grind

theorem remainder_cong (X Y Z : Int) (m : Nat) (h : Z∣Y^3-Y+X) :
    Z∣value X Y (remainder m)-(Y-1)^m := by
  obtain ⟨k,hk⟩ := h
  induction m with
  | zero => exact ⟨0,by simp [remainder,value,ev]⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨(Y-1)*a-k*ev X (remainder m).2.2,?_⟩
    rw [remainder,step_ev,hk,Int.pow_succ]
    grind

theorem remainder_dvd (X Y q : Int) (m : Nat) (hy : q∣Y-1)
    (h : q^m∣Y^3-Y+X) : q^m∣value X Y (remainder m) := by
  obtain ⟨k,hk⟩ := hy
  obtain ⟨c,hc⟩ := remainder_cong X Y (q^m) m h
  rw [hk,Int.mul_pow] at hc
  exact ⟨c+k^m,by grind⟩

abbrev TermN := Int×Nat×Nat

def mkTerms (a j : Nat) : List Int → List TermN
  | [] => []
  | x::L => (x,a,j)::mkTerms (a+1) j L


def wt (m : Nat) (t : TermN) : Nat := 3*t.2.1 + m*t.2.2
def mon (q p : Nat) (t : TermN) : Nat := q^t.2.1*p^t.2.2
def termEv (X Y : Int) (t : TermN) : Int := t.1*X^t.2.1*Y^t.2.2
def abswt (m T : Nat) (t : TermN) : Nat := t.1.natAbs*T^wt m t

theorem absEv (X Y : Int) (t : TermN) :
    (termEv X Y t).natAbs = t.1.natAbs*mon X.natAbs Y.natAbs t := by
  simp [termEv,mon,Int.natAbs_mul,Int.natAbs_pow,Nat.mul_assoc]

theorem evTerms (X Y : Int) (P : List Int) (a j : Nat) :
    ((mkTerms a j P).map (termEv X Y)).sum = X^a*Y^j*ev X P := by
  induction P generalizing a with
  | nil => simp [mkTerms,ev]
  | cons c P ih =>
    simp only [mkTerms,List.map_cons,List.sum_cons,ev]
    rw [ih,termEv,Int.pow_succ]
    grind

def terms (P : Poly3) : List TermN :=
  (mkTerms 0 0 P.1 ++ mkTerms 0 1 P.2.1 ++ mkTerms 0 2 P.2.2).filter (fun t=>t.1≠0)

theorem evFilter (X Y : Int) (ts : List TermN) :
    ((ts.filter (fun t=>t.1≠0)).map (termEv X Y)).sum = (ts.map (termEv X Y)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [ne_eq,decide_not] at ih
    by_cases e : t.1=0
    · simp [e,ih,termEv]
    · simp [e,ih]

theorem evAll (X Y : Int) (P : Poly3) :
    ((terms P).map (termEv X Y)).sum = value X Y P := by
  unfold terms
  rw [evFilter]
  simp [evTerms,value,Int.add_assoc,Int.pow_one]

theorem mono_le (q p T m b : Nat) (w : TermN)
    (hq : T^3 ≤ q) (hlo : q^m≤p^3) (hj : w.2.2≤2)
    (hw : wt m w ≤ 3*b+2*m) :
    T^(3*b+2*m)*mon q p w ≤ T^wt m w*(q^b*p^2) := by
  rcases w with ⟨c,a,j⟩
  change j≤2 at hj
  change 3*a+m*j≤3*b+2*m at hw
  let d := 3*b+2*m-(3*a+m*j)
  let k := 2-j
  have jk : j+k=2 := by omega
  have mjk : m*j+m*k=2*m := by rw [← Nat.mul_add,jk,Nat.mul_comm]
  have de : 3*b+2*m=3*a+m*j+d := by omega
  have ee : d+3*a=3*b+m*k := by omega
  have Hq := Nat.pow_le_pow_left hq d
  rw [← Nat.pow_mul,Nat.mul_comm 3 d,Nat.pow_mul] at Hq
  have Hp := Nat.pow_le_pow_left hlo k
  rw [← Nat.pow_mul] at Hp
  have H : (T^d*q^a)^3 ≤ (q^b*p^k)^3 := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul q a 3,← Nat.pow_mul q b 3,
      Nat.mul_comm a 3,Nat.mul_comm b 3]
    calc
      _ ≤ q^d*q^(3*a) := Nat.mul_le_mul_right _ Hq
      _ = q^(3*b)*q^(m*k) := by rw [← Nat.pow_add,ee,Nat.pow_add]
      _ ≤ q^(3*b)*(p^3)^k := Nat.mul_le_mul_left _ Hp
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 3 k]
  have H1 := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp H
  have H2 := Nat.mul_le_mul_left (T^(3*a+m*j)*p^j) H1
  change T^(3*b+2*m)*(q^a*p^j) ≤ T^(3*a+m*j)*(q^b*p^2)
  rw [de,Nat.pow_add]
  calc
    _ = (T^(3*a+m*j)*p^j)*(T^d*q^a) := by ac_rfl
    _ ≤ (T^(3*a+m*j)*p^j)*(q^b*p^k) := H2
    _ = _ := by rw [show (T^(3*a+m*j)*p^j)*(q^b*p^k)=T^(3*a+m*j)*(q^b*(p^j*p^k)) by ac_rfl,← Nat.pow_add,jk]

theorem boundT (X Y : Int) (T b m : Nat) (ts : List TermN)
    (hq : T^3 ≤ X.natAbs) (hlo : X.natAbs^m≤Y.natAbs^3)
    (hw : ∀ t ∈ ts, t.2.2≤2 ∧ wt m t ≤ 3*b+2*m) :
    T^(3*b+2*m)*((ts.map (termEv X Y)).sum).natAbs ≤
      (ts.map (abswt m T)).sum*(X.natAbs^b*Y.natAbs^2) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    have hi := hw t (by simp)
    have ht := Nat.mul_le_mul_left t.1.natAbs (mono_le X.natAbs Y.natAbs T m b t hq hlo hi.1 hi.2)
    have hs := ih (fun z hz => hw z (by simp [hz]))
    have h0 := Nat.mul_le_mul_left (T^(3*b+2*m))
      (Int.natAbs_add_le (termEv X Y t) (List.map (termEv X Y) ts).sum)
    rw [Nat.mul_add,absEv] at h0
    unfold abswt at *
    grind


theorem highReject (X Y : Int) (T b m : Nat) (c : Int) (ts : List TermN)
    (Tpos : 0<T) (Ypos : 0<Y.natAbs)
    (hq : T^3 ≤ X.natAbs) (hlo : X.natAbs^m≤Y.natAbs^3)
    (hup : Y.natAbs^3≤2*X.natAbs^m)
    (hw : ∀ t ∈ ts, t.2.2≤2 ∧ wt m t ≤ 3*b+2*m)
    (lead : (ts.map (abswt m T)).sum < c.natAbs*T^(3*b+2*m))
    (hdeg : 3*b+2*m≤3*m)
    (bound : 4*c.natAbs≤T^(3*m-(3*b+2*m))) :
    ¬ X^m∣termEv X Y (c,b,2)+(ts.map (termEv X Y)).sum := by
  let q := X.natAbs
  let p := Y.natAbs
  let L := q^b*p^2
  let w := 3*b+2*m
  let ca := c.natAbs
  let top := termEv X Y (c,b,2)
  let tail := (ts.map (termEv X Y)).sum
  have qpos : 0<q := Nat.lt_of_lt_of_le (Nat.pow_pos Tpos) hq
  have Lpos : 0<L := Nat.mul_pos (Nat.pow_pos qpos) (Nat.pow_pos Ypos)
  have absTop : top.natAbs=ca*L := absEv _ _ _
  have htail := boundT X Y T b m ts hq hlo hw
  change T^w*tail.natAbs ≤ (ts.map (abswt m T)).sum*L at htail
  have A := Nat.mul_lt_mul_of_pos_right lead Lpos
  change (ts.map (abswt m T)).sum*L < ca*T^w*L at A
  have B : T^w*tail.natAbs < T^w*top.natAbs := by
    rw [absTop]
    exact Nat.lt_of_le_of_lt htail (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using A)
  have smallTail := Nat.lt_of_mul_lt_mul_left B
  have nz : top+tail≠0 := by
    intro hz
    have E : top = -tail := by omega
    rw [E,Int.natAbs_neg] at smallTail
    omega
  have U : L^3≤4*q^w := by
    have HH := Nat.pow_le_pow_left hup 2
    change (p^3)^2 ≤ (2*q^m)^2 at HH
    rw [Nat.mul_pow,show (2:Nat)^2=4 by decide,← Nat.pow_mul p 3 2,← Nat.pow_mul q m 2] at HH
    unfold L w
    rw [Nat.mul_pow, ← Nat.pow_mul q b 3,← Nat.pow_mul p 2 3,
        Nat.mul_comm 2 3,Nat.mul_comm b 3,Nat.mul_comm 2 m,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left (q^(3*b)) HH) (by
      rw [Nat.mul_comm m 2]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.le_refl])
  have H : ((2*ca)*L)^3 ≤ (q^m)^3 := by
    let D := 3*m-w
    have de : w+D=m*3 := by omega
    have bound2 := Nat.pow_le_pow_left bound 3
    rw [← Nat.pow_mul,Nat.mul_comm (3*m-(3*b+2*m)) 3,Nat.pow_mul] at bound2
    change (4*ca)^3 ≤ (T^3)^D at bound2
    have C := Nat.le_trans bound2 (Nat.pow_le_pow_left hq D)
    calc
      ((2*ca)*L)^3 = (2*ca)^3*L^3 := Nat.mul_pow _ _ _
      _ ≤ (2*ca)^3*(4*q^w) := Nat.mul_le_mul_left _ U
      _ ≤ (4*ca)^3*q^w := by
        rw [Nat.mul_pow,Nat.mul_pow,show (2:Nat)^3=8 by decide,show (4:Nat)^3=64 by decide]
        calc
          _=32*ca^3*q^w := by grind
          _≤64*ca^3*q^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ q^D*q^w := Nat.mul_le_mul_right _ C
      _ = (q^m)^3 := by rw [Nat.mul_comm,← Nat.pow_add,de,Nat.pow_mul]
  have H' := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp H
  have hsum : (top+tail).natAbs < q^m := by
    have h1 := Int.natAbs_add_le top tail
    rw [absTop] at smallTail h1
    rw [Nat.mul_assoc] at H'
    omega
  intro hd
  have v := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at v
  exact (Nat.not_le_of_lt hsum) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) v)

#print axioms remainder_cong
#print axioms remainder_dvd
#print axioms evAll
#print axioms mono_le
#print axioms boundT
#print axioms highReject

end CubicRemainder

namespace CubicRemainder


open CubicCertificate

def addRows (P Q : Poly3) : Poly3 :=
  (addPoly P.1 Q.1, addPoly P.2.1 Q.2.1, addPoly P.2.2 Q.2.2)

def scaleRows (k : Int) (P : Poly3) : Poly3 :=
  (scalePoly k P.1,scalePoly k P.2.1,scalePoly k P.2.2)

theorem valAdd (X Y : Int) (P Q : Poly3) :
    value X Y (addRows P Q)=value X Y P+value X Y Q := by
  simp only [value,addRows,evAdd,Int.mul_add]
  ac_rfl

theorem valScale (X Y k : Int) (P : Poly3) :
    value X Y (scaleRows k P)=k*value X Y P := by
  simp only [value,scaleRows,evScale,Int.mul_add]
  grind

def multipRem (m : Nat) (mix : Bool) : Poly3 :=
  if mix then addRows (scaleRows ((m:Int)+1) (remainder m)) (remainder (m+1)) else remainder m

theorem multipDvd (X Y q : Int) (m : Nat) (mix : Bool) (hy : q∣Y-1)
    (hs : q^m∣Y^3-Y+X) : q^m∣value X Y (multipRem m mix) := by
  cases mix
  · exact remainder_dvd X Y q m hy hs
  · have powerDvd : q^m∣(Y-1)^(m+1) := by
      obtain ⟨a,ha⟩ := hy
      refine ⟨a^(m+1)*q,?_⟩
      rw [ha,Int.mul_pow,Int.pow_succ q]
      ac_rfl
    have base := remainder_dvd X Y q m hy hs
    obtain ⟨u,hu⟩ := base
    obtain ⟨v,hv⟩ := powerDvd
    obtain ⟨w,hw⟩ := remainder_cong X Y (q^m) (m+1) hs
    refine ⟨((m:Int)+1)*u+v+w,?_⟩
    simp only [multipRem,if_true,valAdd,valScale]
    rw [hu]
    grind

#print axioms multipDvd
def certTerms (m : Nat) (mix : Bool) : List TermN := (terms (multipRem m mix)).reverse

def certTail (m : Nat) (mix : Bool) : List TermN := (certTerms m mix).tail

theorem certHeadVal (X Y : Int) (m b : Nat) (mix : Bool) (c : Int)
    (head : (certTerms m mix).head?=some (c,b,2)) :
    value X Y (multipRem m mix) =
      termEv X Y (c,b,2)+((certTail m mix).map (termEv X Y)).sum := by
  have H : ((certTerms m mix).map (termEv X Y)).sum=value X Y (multipRem m mix) := by
    simp [certTerms,List.sum_reverse,evAll]
  unfold certTail
  generalize h : certTerms m mix=L at *
  cases L with
  | nil => contradiction
  | cons t L =>
    simp only [List.head?_cons,Option.some.injEq] at head
    subst t
    simpa using H.symm

theorem signedHigh (p q : Nat) (e : Int) (T m b : Nat) (mix : Bool) (c : Int)
    (hp : 3≤p) (hqp : q<p) (hT : 0<T) (hq : T^3≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1)
    (head : (certTerms m mix).head?=some (c,b,2))
    (hw : (certTail m mix).all (fun t => decide (t.2.2≤2 ∧ wt m t≤3*b+2*m))=true)
    (lead : ((certTail m mix).map (abswt m T)).sum < c.natAbs*T^(3*b+2*m))
    (hdeg : 3*b+2*m≤3*m)
    (bound : 4*c.natAbs≤T^(3*m-(3*b+2*m)))
    (eq : p^3+q=q^m+p) : False := by
  let X := e*(q:Int)
  let Y := e*(p:Int)
  have eqI : (p:Int)^3+q=(q:Int)^m+p := by
    have E := congrArg (fun n : Nat => (n:Int)) eq
    simpa only [Int.natCast_add,Int.natCast_pow] using E
  have xAbs : X.natAbs=q := by rcases hs with rfl|rfl <;> simp [X]
  have yAbs : Y.natAbs=p := by rcases hs with rfl|rfl <;> simp [Y]
  have exactShift : Y^3-Y+X=e*(q:Int)^m := by
    rcases hs with rfl|rfl <;> unfold X Y <;> grind
  have hshift : X^m∣Y^3-Y+X := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [exactShift,Int.natAbs_pow,xAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    rcases hs with rfl|rfl <;> simp
  have hd' : X∣Y-1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [xAbs]
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have h1 : p≤p^3 := Nat.le_self_pow (by decide) p
  have h2 := Nat.mul_le_mul_right p (show 2≤p by omega)
  have h3 := Nat.mul_le_mul_left p (show p≤p^2 by exact Nat.le_self_pow (by decide) p)
  have h4 : p*p^2=p^3 := by grind
  rw [h4] at h3
  have hup : Y.natAbs^3≤2*X.natAbs^m := by
    rw [xAbs,yAbs]
    omega
  have hlo : X.natAbs^m≤Y.natAbs^3 := by rw [xAbs,yAbs]; omega
  have H := highReject X Y T b m c (certTail m mix) hT (by rw [yAbs]; omega)
    (by rwa [xAbs]) hlo hup (fun t ht => of_decide_eq_true (List.all_eq_true.mp hw t ht))
    lead hdeg bound
  have h0 := multipDvd X Y X m mix hd' hshift
  rw [certHeadVal X Y m b mix c head] at h0
  exact H h0

theorem hasSign (p q m : Nat) (hm : 0<m)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) (eq : p^3+q=q^m+p) :
    ∃ e : Int, (e=1∨e= -1) ∧ (q:Int)∣e*p-1 := by
  have eqI : (p:Int)^3+q=(q:Int)^m+p := by
    have E := congrArg (fun n : Nat => (n:Int)) eq
    simpa only [Int.natCast_add,Int.natCast_pow] using E
  have hd : (q:Int)∣(p:Int)*(((p:Int)-1)*((p:Int)+1)) := by
    refine ⟨(q:Int)^(m-1)-1,?_⟩
    have H := Int.pow_succ (q:Int) (m-1)
    rw [show (m-1).succ=m by omega] at H
    rw [H] at eqI
    grind
  rcases primeQ _ _ hd with bad|pr
  · exact False.elim (pq bad)
  rcases primeQ _ _ pr with minus|plus
  · exact ⟨1,Or.inl rfl,by simpa using minus⟩
  · obtain ⟨a,ha⟩ := plus
    exact ⟨-1,Or.inr rfl,⟨-a,by grind⟩⟩

#print axioms certHeadVal
#print axioms signedHigh
#print axioms hasSign
end CubicRemainder
namespace CubicEven

theorem cube_mod_three (a : Nat) : a^3%3 = a%3 := by
  rw [Nat.pow_mod]
  have ha : a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 := by omega
  rcases ha with h|h|h <;> rw [h] <;> decide

theorem square_mod_three (a : Nat) (ha : a%3 ≠ 0) : a^2%3 = 1 := by
  rw [Nat.pow_mod]
  have h : a%3 = 1 ∨ a%3 = 2 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem oddSquare_mod_eight (a : Nat) (ha : a%2 = 1) : a^2%8 = 1 := by
  rw [Nat.pow_mod]
  have h8 : (a%8)%2 = 1 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).trans ha
  have h : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem evenPower_mod_three (q s : Nat) (hq : q%3 ≠ 0) :
    q^(2*s)%3 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, square_mod_three q hq, Nat.one_pow]

theorem evenPower_mod_eight (q s : Nat) (hq : q%2 = 1) :
    q^(2*s)%8 = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, oddSquare_mod_eight q hq, Nat.one_pow]

theorem oddCube_mod_eight (p : Nat) (hp : p%2 = 1) :
    p^3%8 = p%8 := by
  rw [show 3=2+1 by decide, Nat.pow_succ, Nat.mul_mod, oddSquare_mod_eight p hp]
  simp only [Nat.one_mul, Nat.mod_mod]

theorem even_requires_q_one_mod24 (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hqn : q%3 ≠ 0) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h3 := congrArg (· % 3) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), cube_mod_three, evenPower_mod_three q s hqn] at h3
  have a3 : q%3=1 := by omega
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  rw [← Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)] at a3
  rw [← Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)] at a8
  omega

theorem even_requires_q_one_mod24_of_prime (p q s : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q = q^(2*s)+p) : q%24=1 := by
  have h8 := congrArg (· % 8) he
  rw [Nat.add_mod, Nat.add_mod (q^(2*s)), oddCube_mod_eight p hp, evenPower_mod_eight q s hq] at h8
  have a8 : q%8=1 := by omega
  have hqn : q%3 ≠ 0 := by
    intro hz
    have h := hprimediv (Nat.dvd_iff_mod_eq_zero.mpr hz)
    rw [h] at a8
    contradiction
  exact even_requires_q_one_mod24 p q s hp hq hqn he

theorem twoPower_not_zero_mod3 (d : Nat) :
    2^d%3=1 ∨ 2^d%3=2 := by
  induction d with
  | zero => exact Or.inl (by decide)
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h|h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h])

theorem fermat_shape_excluded (p q s d : Nat) (hp : p%2 = 1) (hq : q%2 = 1)
    (hprimediv : 3 ∣ q → q=3) (he : p^3+q=q^(2*s)+p) (shape : q=2^d+1) : False := by
  have h := even_requires_q_one_mod24_of_prime p q s hp hq hprimediv he
  have h3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)
  rw [h] at h3
  have a3 : q%3=1 := h3.symm
  rw [shape, Nat.add_mod] at a3
  rcases twoPower_not_zero_mod3 d with H|H <;> rw [H] at a3 <;> contradiction

#print axioms even_requires_q_one_mod24_of_prime
#print axioms fermat_shape_excluded

end CubicEven

namespace CubicResidue

def accepts (l e a : Nat) : Bool :=
  let v := a^e%l
  (List.range l).any fun z => (z^3+a)%l == (v+z)%l

def count (l e : Nat) : Nat :=
  ((List.range l).filter fun a => a != 0 && accepts l e a).length

theorem pow_period_mod (q l D m : Nat) (h : q^D%l = 1%l) :
    q^m%l = q^(m%D)%l := by
  have hb : q^(D*(m/D))%l=1%l := by
    rw [Nat.pow_mul, Nat.pow_mod, h]
    exact (Nat.pow_mod 1 (m/D) l).symm.trans (by rw [Nat.one_pow])
  calc
    q^m%l = (q^(m%D)*q^(D*(m/D)))%l := by
      rw [← Nat.pow_add, Nat.mod_add_div]
    _ = (q^(m%D)%l*(1%l))%l := by rw [Nat.mul_mod, hb]
    _ = q^(m%D)%l := by rw [← Nat.mul_mod, Nat.mul_one]

theorem admits_reduced (p q l D m : Nat) (hl : 0<l) (h : q^D%l=1%l)
    (he : p^3+q=q^m+p) : accepts l (m%D) (q%l)=true := by
  unfold accepts
  apply List.any_eq_true.mpr
  refine ⟨p%l,List.mem_range.mpr (Nat.mod_lt p hl),?_⟩
  apply beq_iff_eq.mpr
  calc
    ((p%l)^3+q%l)%l = (p^3+q)%l := by
      rw [Nat.add_mod (p^3), Nat.pow_mod]
      rw [Nat.add_mod ((p%l)^3), Nat.mod_mod]
    _ = (q^m+p)%l := congrArg (· % l) he
    _ = ((q%l)^(m%D)%l+p%l)%l := by
      rw [Nat.add_mod (q^m), pow_period_mod q l D m h, Nat.pow_mod]

theorem tables_small :
    (List.range 2).map (fun a => count 5 (2*a)) = [2,2] ∧
    (List.range 3).map (fun a => count 7 (2*a)) = [4,3,5] ∧
    (List.range 8).map (fun a => count 17 (2*a)) = [10,8,10,6,10,8,10,6] := by decide

#print axioms pow_period_mod
#print axioms admits_reduced
#print axioms tables_small

end CubicResidue


namespace CubicScreen
open CubicResidue

abbrev Row := Nat×Nat

def valid (m : Nat) (r : Row) : Bool :=
  decide (0<r.1) && (List.range r.1).all (fun a => !(accepts r.1 m a) || r.2.testBit a)

def passes (q : Nat) (r : Row) : Bool := r.2.testBit (q%r.1)

def screened (R : List Row) (k : Nat) : Bool :=
  !(R.all (passes (25+24*k)))

def slab (R : List Row) (s n : Nat) : Bool :=
  (List.range' s n).all (screened R)

theorem equation_passes (p q m : Nat) (r : Row) (h : valid m r=true)
    (eq : p^3+q=q^m+p) : passes q r=true := by
  unfold valid at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hh : accepts r.1 m (q%r.1)=true := by
    simpa using admits_reduced p q r.1 0 m h.1 (by simp) eq
  have hx := List.all_eq_true.mp h.2 (q%r.1) (List.mem_range.mpr (Nat.mod_lt q h.1))
  simpa [hh,passes] using hx

theorem screenedRejects (p q m k : Nat) (R : List Row)
    (he : R.all (valid m)=true) (hk : screened R k=true)
    (eqQ : q=25+24*k) (eq : p^3+q=q^m+p) : False := by
  have h : R.all (passes q)=true := by
    apply List.all_eq_true.mpr
    intro r hr
    exact equation_passes p q m r (List.all_eq_true.mp he r hr) eq
  rw [eqQ] at h
  unfold screened at hk
  simp [h] at hk

theorem actualSlab (R : List Row) (s n k : Nat)
    (h : slab R s n=true) (hs : s≤k) (hn : k<s+n) : screened R k=true := by
  apply List.all_eq_true.mp h
  apply List.mem_range'.mpr
  exact ⟨k-s,by omega,by omega⟩

theorem qParam (q B N : Nat) (q3 : 3≤q) (q24 : q%24=1)
    (qlt : q<B) (hn : B≤25+24*N) : ∃ k<N, q=25+24*k := by
  refine ⟨q/24-1,?_,?_⟩
  · omega
  · omega

#print axioms equation_passes
#print axioms screenedRejects
#print axioms actualSlab
#print axioms qParam
end CubicScreen

namespace CubicFastScreen
open CubicScreen CubicResidue

def diff (l a m : Nat) : Nat := (a^m%l+l-a)%l

theorem diffMerge (l a z m : Nat) (ha : a<l) (hz : z<l)
    (eq : (z^3+a)%l=(a^m%l+z)%l) : diff l z 3 = diff l a m := by
  let s := (l-a)+(l-z)
  have H : (z^3+a+s)%l = (a^m%l+z+s)%l := by
    rw [Nat.add_mod (z^3+a),Nat.add_mod (a^m%l+z),eq]
  have F : z^3+a+s = (z^3+l-z)+l := by omega
  have G : a^m%l+z+s = (a^m%l+l-a)+l := by omega
  rw [F,G,Nat.add_mod_right,Nat.add_mod_right] at H
  have E : z^3+l-z=z^3+(l-z) := by omega
  have E' : z^3%l+l-z=z^3%l+(l-z) := by omega
  unfold diff
  rw [E',Nat.mod_add_mod,← E]
  exact H

def validFast (m : Nat) (r : Row) (img : Nat) : Bool :=
  decide (0<r.1) && (List.range r.1).all
    (fun a => img.testBit (diff r.1 a 3) && (!img.testBit (diff r.1 a m) || r.2.testBit a))

theorem fastSound (m : Nat) (r : Row) (img : Nat)
    (h : validFast m r img=true) : valid m r=true := by
  unfold validFast at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  unfold valid
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨h.1,?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  by_cases yes : accepts r.1 m a=true
  · obtain ⟨z,hz,he⟩ := List.any_eq_true.mp yes
    have E : (z^3+a)%r.1=(a^m%r.1+z)%r.1 := beq_iff_eq.mp he
    have D := diffMerge r.1 a z m (List.mem_range.mp ha) (List.mem_range.mp hz) E
    have zg := List.all_eq_true.mp h.2 z hz
    have ag := List.all_eq_true.mp h.2 a ha
    simp only [Bool.and_eq_true] at zg ag
    have zBit := zg.1
    rw [D] at zBit
    simpa [yes,zBit] using ag.2
  · cases h0 : accepts r.1 m a with
    | false => simp
    | true => exact (yes h0).elim

theorem certifyRows (m : Nat) (ps : List (Row×Nat))
    (h : ps.all (fun p=>validFast m p.1 p.2)=true) :
    (ps.map Prod.fst).all (valid m)=true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact fastSound m u.1 u.2 (List.all_eq_true.mp h u hu)

#print axioms diffMerge
#print axioms fastSound
#print axioms certifyRows
end CubicFastScreen

namespace CubicFinite
open CubicRemainder CubicEven CubicScreen CubicFastScreen

def NoRoots (m : Nat) : Prop :=
  ∀ p q : Nat, 3≤q → q<p → p%2=1 → q%2=1 → (3∣q → q=3) →
  (∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b) →
  (¬ (q:Int)∣(p:Int)) → p^3+q≠q^m+p

theorem exclusionByData (m T b : Nat) (mix : Bool) (c : Int)
    (L : List TermN) (P : List (Row×Nat)) (N : Nat)
    (hm : 0<m) (hmEven : m%2=0) (tpos : 0<T) (hn : T^3≤25+24*N)
    (hL : certTerms m mix=L) (hh : L.head?=some (c,b,2))
    (hw : L.tail.all (fun t => decide (t.2.2≤2 ∧ wt m t≤3*b+2*m))=true)
    (lead : (L.tail.map (abswt m T)).sum < c.natAbs*T^(3*b+2*m))
    (hdeg : 3*b+2*m≤3*m)
    (bd : 4*c.natAbs≤T^(3*m-(3*b+2*m)))
    (hP : P.all (fun x=>validFast m x.1 x.2)=true)
    (hN : slab (P.map Prod.fst) 0 N=true) : NoRoots m := by
  intro p q q3 qp pOdd qOdd q3Prime primeQ pq eq
  by_cases h : T^3≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q m hm primeQ pq eq
    exact signedHigh p q e T m b mix c (by omega) qp tpos h he hd (by rwa [hL])
      (by rwa [certTail,hL]) (by rwa [certTail,hL]) hdeg bd eq
  · have M : q^m=q^(2*(m/2)) := congrArg (q^·) (by omega : m=2*(m/2))
    have h24 := even_requires_q_one_mod24_of_prime p q (m/2) pOdd qOdd q3Prime
      (eq.trans (congrArg (·+p) M))
    obtain ⟨k,hk,hq⟩ := qParam q (T^3) N q3 h24 (by omega) hn
    exact screenedRejects p q m k (P.map Prod.fst) (certifyRows m P hP)
      (actualSlab (P.map Prod.fst) 0 N k hN (by omega) (by omega)) hq eq

#print axioms exclusionByData
private def ts14 : List TermN := [(1,4,2),(420,3,2),(6562,2,2),(16398,1,2),(8191,0,2),(-14,4,1),(-1375,3,1),(-11762,2,1),(-20481,1,1),(-8192,0,1),(95,4,0),(3178,3,0),(12381,2,0),(8178,1,0),(1,0,0)]
private def rs14 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1051),1639),((13,6831),3565),((17,431),77779),((19,316763),484975)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes14 : NoRoots 14 := by
  exact exclusionByData 14 8 4 false 1 ts14 rs14 21
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes14

private def ts16 : List TermN := [(125,4,2),(6768,3,2),(49029,2,2),(81936,1,2),(32767,0,2),(-1,5,1),(-640,4,1),(-16508,3,1),(-77808,2,1),(-98305,1,1),(-32768,0,1),(16,5,0),(2310,4,0),(28064,3,0),(65658,2,0),(32752,1,0),(1,0,0)]
private def rs16 : List (Row×Nat) := [((5,7),19),((7,63),91),((23,5832359),7815919),((37,20366145279),94414993387)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes16 : NoRoots 16 := by
  exact exclusionByData 16 5 4 false 125 ts16 rs16 5
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes16

private def ts20 : List TermN := [(19194,5,2),(1144560,4,2),(11951758,3,2),(35385600,2,2),(34603407,1,2),(9961452,0,2),(-203,6,1),(-97356,5,1),(-3057635,4,1),(-21630740,3,1),(-48954993,2,1),(-39583764,1,1),(-9961472,0,1),(-1,7,0),(2660,6,0),(364210,5,0),(6009320,4,0),(24290049,3,0),(29626092,2,0),(9961073,1,0),(20,0,0)]
private def rs20 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1231),1639),((13,6991),3565),((17,57131),77779),((19,431407),484975),((23,6197171),7815919),((29,440253163),198630133),((83,8875055568969134073967935),8386668890647431246839671)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes20 : NoRoots 20 := by
  exact exclusionByData 20 10 5 true 19194 ts20 rs20 41
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes20

private def ts22 : List TermN := [(238,6,2),(36036,5,2),(810715,4,2),(4982364,3,2),(10616598,2,2),(8388630,1,2),(2097151,0,2),(-1,7,1),(-1694,6,1),(-123410,5,1),(-1800590,4,1),(-8192235,3,1),(-14024682,2,1),(-9437185,1,1),(-2097152,0,1),(22,7,0),(8722,6,0),(326084,5,0),(2826297,4,0),(7731642,3,0),(7340265,2,0),(2097130,1,0),(1,0,0)]
private def rs22 : List (Row×Nat) := [((5,11),19),((11,1983),1639),((13,5887),3565),((17,21767),77779),((29,536841923),198630133),((61,2268397079094606843),1866440461186357735)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes22 : NoRoots 22 := by
  exact exclusionByData 22 6 6 false 238 ts22 rs22 8
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes22

private def ts26 : List TermN := [(55422,7,2),(7752420,6,2),(203243139,5,2),(1664841150,4,2),(5300621655,3,2),(7216291530,2,2),(4177527459,1,2),(838860774,0,2),(-342,8,1),(-369720,7,1),(-27404349,6,1),(-486058950,5,1),(-3009997830,4,1),(-7761568080,3,1),(-8990489949,2,1),(-4596957210,1,1),(-838860800,0,1),(-1,9,0),(5850,8,0),(1858344,7,0),(76572600,6,0),(859494426,5,0),(3464915160,4,0),(5651755340,3,0),(3758104860,2,0),(838860125,1,0),(26,0,0)]
private def rs26 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1915),1639),((13,6831),3565),((17,52835),77779),((19,389499),484975),((23,7289855),7815919),((31,1802722231),798915061),((43,4393415834367),6518811278203)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes26 : NoRoots 26 := by
  exact exclusionByData 26 12 7 true 55422 ts26 rs26 71
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes26

private def ts28 : List TermN := [(387,8,2),(125496,7,2),(6350547,6,2),(93703932,5,2),(526887060,4,2),(1291849020,3,2),(1459617411,2,2),(738197532,1,2),(134217727,0,2),(-1,9,1),(-3528,8,1),(-554268,7,1),(-18228084,6,1),(-198203628,5,1),(-884470440,4,1),(-1811939710,3,1),(-1778384868,2,1),(-805306369,1,1),(-134217728,0,1),(28,9,0),(23535,8,0),(1966080,7,0),(40877760,6,0),(297156216,5,0),(889214445,4,0),(1174401760,3,0),(671089020,2,0),(134217700,1,0),(1,0,0)]
private def rs28 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1791),1639),((13,8155),3565),((17,54251),77779),((19,483323),484975),((31,1274016255),798915061),((47,48901934886643),30679889668057),((67,129527182803860376571),129105974307698434039)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes28 : NoRoots 28 := by
  exact exclusionByData 28 8 8 false 387 ts28 rs28 21
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes28

private def ts32 : List TermN := [(127985,9,2),(34667424,8,2),(1824828984,7,2),(31422113856,6,2),(223681222611,5,2),(746668772640,4,2),(1247688161804,3,2),(1058977857984,2,2),(431644214271,1,2),(66571993056,0,2),(-517,10,1),(-1058464,9,1),(-152640477,8,1),(-5443946208,7,1),(-70674866724,6,1),(-404390867328,5,1),(-1134609400309,4,1),(-1648596368992,3,1),(-1249835482113,2,1),(-464930209824,1,1),(-66571993088,0,1),(-1,11,0),(10912,10,0),(6666275,9,0),(549080928,8,0),(12946831788,7,0),(117182916480,6,0),(473177385527,5,0),(921405912160,4,0),(884763101683,3,0),(398358232608,2,0),(66571992065,1,0),(32,0,0)]
private def rs32 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1983),1639),((13,6991),3565),((17,24487),77779),((19,316763),484975),((23,6631387),7815919),((29,405667455),198630133),((31,2067257791),798915061),((37,41233906271),94414993387),((41,1916820336319),955193924077),((47,65881832612703),30679889668057)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes32 : NoRoots 32 := by
  exact exclusionByData 32 14 9 true 127985 ts32 rs32 114
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes32

private def ts34 : List TermN := [(572,10,2),(339966,9,2),(32440320,8,2),(934766352,7,2),(10731538608,6,2),(57076403706,5,2),(153377259476,4,2),(217432725480,3,2),(162671885772,2,2),(60129542178,1,2),(8589934591,0,2),(-1,11,1),(-6358,10,1),(-1839739,9,1),(-114393510,8,1),(-2428141092,7,1),(-22032357816,6,1),(-97123353187,5,1),(-224110045174,4,1),(-280515052085,3,1),(-189515431902,2,1),(-64424509441,1,1),(-8589934592,0,1),(34,11,0),(52041,10,0),(8158810,9,0),(330545358,8,0),(4912420776,7,0),(32062894773,6,0),(101703174706,5,0),(165087854070,4,0),(137975818298,3,0),(55834575411,2,0),(8589934558,1,0),(1,0,0)]
private def rs34 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1051),1639),((13,5887),3565),((17,39627),77779),((19,384991),484975),((31,1792397303),798915061)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes34 : NoRoots 34 := by
  exact exclusionByData 34 9 10 false 572 ts34 rs34 30
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes34

private def ts38 : List TermN := [(255567,11,2),(118825278,10,2),(10980405722,9,2),(340994247084,8,2),(4525203994155,7,2),(29389833160254,6,2),(101423526160866,5,2),(195038756948172,4,2),(212802744940549,3,2),(129493263947610,2,2),(40613210752419,1,2),(5085241278426,0,2),(-728,12,1),(-2522364,11,1),(-626607124,10,1),(-39309215140,9,1),(-920199099456,8,1),(-9788827970736,7,1),(-53145333615920,6,1),(-158200828338252,5,1),(-269015276257880,4,1),(-264862043236556,3,1),(-147892903869021,2,1),(-43155831390246,1,1),(-5085241278464,0,1),(-1,13,0),(18278,12,0),(19076018,11,0),(2748864976,10,0),(116708886866,9,0),(1970852932908,8,0),(15540149848886,7,0),(62908507729976,6,0),(138134717553001,5,0),(168354130972226,4,0),(112364934073758,3,0),(38070590138496,2,0),(5085241277021,1,0),(38,0,0)]
private def rs38 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1791),1639),((13,6831),3565),((17,21767),77779),((19,431407),484975),((23,5832359),7815919),((31,1541795647),798915061),((37,66769053947),94414993387),((47,13004713516239),30679889668057),((59,324040348744397115),573885949705303807)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes38 : NoRoots 38 := by
  exact exclusionByData 38 16 11 true 255567 ts38 rs38 170
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes38

private def ts40 : List TermN := [(793,12,2),(779688,11,2),(125382686,10,2),(6223492080,9,2),(126342573750,8,2),(1227311172936,7,2),(6283532654014,6,2),(18013093557552,5,2),(29914447121335,4,2),(29033978931000,3,2),(16080357555441,2,2),(4672924418088,1,2),(549755813887,0,2),(-1,13,1),(-10400,12,1),(-4996264,11,1),(-524812288,10,1),(-19204570450,9,1),(-307778176512,8,1),(-2469610792900,7,1),(-10795399570208,6,1),(-27114128635739,5,1),(-40286793226400,4,1),(-35596688950032,3,1),(-18210661335000,2,1),(-4947802324993,1,1),(-549755813888,0,1),(40,13,0),(100828,12,0),(26545168,11,0),(1848483780,10,0),(48558922480,9,0),(579931580655,8,0),(3519702169456,7,0),(11630775840724,6,0),(21766893548120,5,0),(23364622184760,4,0),(14087492720880,3,0),(4398046511886,2,0),(549755813848,1,0),(1,0,0)]
private def rs40 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1231),1639),((13,8155),3565),((17,6127),77779),((19,457695),484975),((23,5475947),7815919),((29,466967207),198630133),((31,1246691299),798915061),((43,3008841612927),6518811278203)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes40 : NoRoots 40 := by
  exact exclusionByData 40 11 12 false 793 ts40 rs40 55
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes40

private def ts44 : List TermN := [(460740,13,2),(338391768,12,2),(50158776876,11,2),(2543382770016,10,2),(56271678124145,9,2),(624770018886420,8,2),(3803470499926332,7,2),(13453383406899744,6,2),(28667566722183624,5,2),(37446101860737240,4,2),(29884726043541210,3,2),(14097938091302160,2,2),(3588805953062799,1,2),(378231999954900,0,2),(-975,14,1),(-5284356,13,1),(-2079425530,12,1),(-209632902024,11,1),(-8017914959626,10,1),(-142084683625720,9,1),(-1315518967965114,8,1),(-6879764872771560,7,1),(-21396526289516721,6,1),(-40856220006793884,5,1),(-48585872642603415,4,1),(-35777008856245020,3,1),(-15750504067889265,2,1),(-3777921953038380,1,1),(-378231999954944,0,1),(-1,15,0),(28380,14,0),(46625740,13,0),(10748156848,12,0),(743872189346,11,0),(20935968369448,10,0),(282563164167955,9,0),(2023970844137220,8,0),(8214032730247977,7,0),(19677393012770724,6,0),(28408734711290928,5,0),(24700528724114400,4,0),(12539930114197685,3,0),(3399689953125060,2,0),(378231999953009,1,0),(44,0,0)]
private def rs44 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1051),1639),((13,6991),3565),((17,54251),77779),((19,389499),484975),((23,7243231),7815919),((41,2014200560499),955193924077),((53,6153828599909915),8379085754943727)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes44 : NoRoots 44 := by
  exact exclusionByData 44 18 13 true 460740 ts44 rs44 242
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes44

private def ts46 : List TermN := [(1050,14,2),(1588104,13,2),(398024042,12,2),(31256180280,11,2),(1021434789188,10,2),(16301116615410,9,2),(140528829692691,8,2),(699804856383768,7,2),(2104954871296830,6,2),(3930204314948112,5,2),(4605579330678345,4,2),(3360107534498820,3,2),(1471146557963250,2,2),(351843720888366,1,2),(35184372088831,0,2),(-1,15,1),(-15870,14,1),(-11760644,13,1),(-1929266404,12,1),(-111816385174,11,1),(-2884566895540,10,1),(-37973243410355,9,1),(-278719688638116,8,1),(-1210910205242031,7,1),(-3240801931456866,6,1),(-5472681688470984,5,1),(-5881012819051470,4,1),(-3981331604177935,3,1),(-1633874278875090,2,1),(-369435906932737,1,1),(-35184372088832,0,1),(46,15,0),(177780,14,0),(72746792,13,0),(7998972566,12,0),(337954260868,11,0),(6633298292247,10,0),(67912522718150,9,0),(391147308480573,8,0),(1332324561474114,7,0),(2768157972247272,6,0),(3556645236501072,5,0),(2809252209135015,4,0),(1317214930060330,3,0),(334251534844941,2,0),(35184372088786,1,0),(1,0,0)]
private def rs46 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1915),1639),((13,5887),3565),((17,431),77779),((19,483323),484975),((23,7143023),7815919),((29,470806391),198630133),((37,63609894911),94414993387),((41,1528951569759),955193924077),((43,2473478447483),6518811278203),((61,1700943800956993375),1866440461186357735),((67,103308430840600364863),129105974307698434039)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes46 : NoRoots 46 := by
  exact exclusionByData 46 13 14 false 1050 ts46 rs46 91
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes46

private def ts50 : List TermN := [(769964,15,2),(840592200,14,2),(187280010162,13,2),(14454732543300,12,2),(493837061301513,11,2),(8608411740678750,10,2),(83913125569576615,9,2),(486849875991375078,8,2),(1755115370345220120,7,2),(4045032634091217552,6,2),(6054292553181127101,5,2),(5898473063704160730,4,2),(3685615752864274019,3,2),(1415995054714982490,2,2),(303148549917379011,1,2),(27584547717644238,0,2),(-1258,16,1),(-10062640,15,1),(-5898878790,14,1),(-895298487300,13,1),(-52168500213492,12,1),(-1427546662894800,11,1),(-20730548787883649,10,1),(-173229595508619650,9,1),(-880876182749945310,8,1),(-2833633055566480608,7,1),(-5915328851735046807,6,1),(-8122120981695497826,5,1),(-7339229120287530970,4,1),(-4293724847860674520,3,1),(-1557225124279612989,2,1),(-316940823776198706,1,1),(-27584547717644288,0,1),(-1,17,0),(41650,16,0),(101445120,15,0),(35073536400,14,0),(3689241487176,13,0),(160220180782200,12,0),(3395926719981952,11,0),(39001275236023100,10,0),(260276604614839930,9,0),(1058737921831941624,8,0),(2709684003623176896,7,0),(4443113294565959328,6,0),(4687295034912393260,5,0),(3139501521498220060,4,0),(1281661122078896992,3,0),(289356276058615668,2,0),(27584547717641789,1,0),(50,0,0)]
private def rs50 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1231),1639),((13,6831),3565),((17,39627),77779),((19,316763),484975),((23,6994935),7815919),((29,536841923),198630133),((31,1530837419),798915061),((37,36938676863),94414993387),((47,69037195198183),30679889668057),((59,493590273008809727),573885949705303807),((61,1757510802903661295),1866440461186357735),((101,2369581361260501666004897102743),2293719013732043041799788934095)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes50 : NoRoots 50 := by
  exact exclusionByData 50 20 15 true 769964 ts50 rs50 333
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes50

private def ts52 : List TermN := [(1343,16,2),(2959632,15,2),(1091307690,14,2),(127466624376,13,2),(6272678115132,12,2),(152879361028524,11,2),(2045809136641699,10,2),(16123913689368420,9,2),(78619650283020204,8,2),(245436284242420128,7,2),(501624692359814793,6,2),(678719731735835244,5,2),(607238281787851910,4,2),(352969620795184932,3,2),(127508164449925839,2,2),(25895697857380404,1,2),(2251799813685247,0,2),(-1,17,1),(-22984,16,1),(-24871272,15,1),(-6012906120,14,1),(-518932736700,13,1),(-20167259460816,12,1),(-405273883051622,11,1),(-4611260538937052,10,1),(-31633637697188540,9,1),(-136792474836427800,8,1),(-384633356674428048,7,1),(-717398351772251604,6,1),(-895864482126119086,5,1),(-747008199910992040,4,1),(-408138716230452530,3,1),(-139611588448485324,2,1),(-27021597764222977,1,1),(-2251799813685248,0,1),(52,17,0),(292077,16,0),(175456320,15,0),(28647973368,14,0),(1820797698048,13,0),(54566406546171,12,0),(867782162517296,11,0),(7923620711463288,10,0),(43869443792611112,9,0),(152960760046625652,8,0),(344334056318009472,7,0),(507050782287190932,6,0),(488614171287921952,5,0),(303148549917652551,4,0),(115967690404768016,3,0),(24769797950539056,2,0),(2251799813685196,1,0),(1,0,0)]
private def rs52 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1983),1639),((13,8155),3565),((17,57131),77779),((19,384991),484975),((23,7751839),7815919),((29,536705447),198630133),((31,2069625215),798915061),((37,20366145279),94414993387),((41,2157452414711),955193924077),((53,7750972255146463),8379085754943727)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes52 : NoRoots 52 := by
  exact exclusionByData 52 14 16 false 1343 ts52 rs52 114
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes52

private def ts56 : List TermN := [(1213587,17,2),(1879991784,16,2),(599366430552,15,2),(66823171325280,14,2),(3332631593208645,13,2),(85815474385475016,12,2),(1252572478629776304,11,2),(11055626083821324720,10,2),(61801281419027713420,9,2),(226189104797576368800,8,2),(554603516689118722452,7,2),(923777440770601215792,6,2),(1050149642585451880857,5,2),(809626178761208626440,4,2),(414196057729266080440,3,2),(134040635709427986096,2,2),(24751783552028249151,1,2),(1981583836043018184,0,2),(-1577,18,1),(-17801784,17,1),(-14834233014,16,1),(-3226272244080,15,1),(-271804683896820,14,1),(-10861156187120736,13,1),(-232916214875576869,12,1),(-2911321002195781032,11,1),(-22480987308388610540,10,1),(-111849743205081279200,9,1),(-369578840680620720567,8,1),(-828091957582221054552,7,1),(-1273701713425723203314,6,1),(-1349327706481146025200,5,1),(-977209343020334848265,4,1),(-472925248669989556616,3,1),(-145673433546926060481,2,1),(-25742575470049755192,1,1),(-1981583836043018240,0,1),(-1,19,0),(58520,18,0),(201829989,17,0),(99678278040,16,0),(15124898839308,15,0),(958084875129312,14,0),(29991533785652845,13,0),(516027352543643512,12,0),(5245711436712646900,11,0),(33156660301761682400,10,0),(135148183668152572324,9,0),(364344552464202436320,8,0),(659906120197129401134,7,0),(807902144530816299440,6,0),(665127903241849180573,5,0),(360664020758546002232,4,0),(122903233830939275655,3,0),(23760991634006823192,2,0),(1981583836043015105,1,0),(56,0,0)]
private def rs56 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1915),1639),((13,6991),3565),((17,6127),77779),((19,431407),484975),((23,5636063),7815919),((29,397260267),198630133),((31,1802722231),798915061),((37,32413477119),94414993387),((41,1850811066203),955193924077),((43,4105381533431),6518811278203),((47,47373823513003),30679889668057),((97,88778447443770536785717624463),152460013283806363887767381215)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes56 : NoRoots 56 := by
  exact exclusionByData 56 22 17 true 1213587 ts56 rs56 443
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes56

private def ts58 : List TermN := [(1672,18,2),(5147442,17,2),(2671398309,16,2),(442825449552,15,2),(31213674823680,14,2),(1100976419017566,13,2),(21571934281897454,12,2),(252285110341213248,11,2),(1854231863624563456,10,2),(8892696127738860360,9,2),(28595328754758323877,8,2),(62805370816298766744,7,2),(95214962584335179488,6,2),(99836359489507345110,5,2),(71790192810052380250,4,2),(34578637938950699376,3,2),(10619487921339627912,2,2),(1873497444986126394,1,2),(144115188075855871,0,2),(-1,19,1),(-31958,18,1),(-48396021,17,1),(-16491577668,16,1),(-2022048986340,15,1),(-112625204552568,14,1),(-3275570118672089,13,1),(-54537588720510142,12,1),(-554467780744180316,11,1),(-3607097276794000616,10,1),(-15540750237005622596,9,1),(-45457966845869522058,8,1),(-91803696972921982522,7,1),(-129177451799304913676,6,1),(-126753530037366333473,5,1),(-85915733041300342358,4,1),(-39257877951788615289,3,1),(-11502193448304246726,2,1),(-1945555039024054273,1,1),(-144115188075855872,0,1),(58,19,0),(454195,18,0),(383347230,17,0),(88705514871,16,0),(8067671432328,15,0),(349740726208659,14,0),(8144832709179950,13,0),(110442471827503400,12,0),(923074692435151256,11,0),(4955386829868522300,10,0),(17601795762476506328,9,0),(42222302040017137545,8,0),(69221029959792682420,7,0),(77810098137006668419,6,0),(59524639224904529678,5,0),(30295714693321757484,4,0),(9772811191393945290,3,0),(1801439850948200055,2,0),(144115188075855814,1,0),(1,0,0)]
private def rs58 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1791),1639),((13,5887),3565),((17,52835),77779),((19,457695),484975),((23,6158303),7815919),((29,510307135),198630133),((31,1274016255),798915061),((37,67888473971),94414993387),((41,2128662717871),955193924077),((43,3527583694707),6518811278203),((47,69851159635883),30679889668057),((53,4978519645321115),8379085754943727),((61,1727974605982771851),1866440461186357735),((67,138314454388894004787),129105974307698434039)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes58 : NoRoots 58 := by
  exact exclusionByData 58 16 18 false 1672 ts58 rs58 170
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes58

private def ts62 : List TermN := [(1825845,19,2),(3868906578,18,2),(1698376713957,17,2),(262629359279694,16,2),(18313489850410509,15,2),(665255497238514810,14,2),(13835455346120684136,13,2),(175974423296309841840,12,2),(1436197132321125237156,11,2),(7794132198689425857576,10,2),(28879105496972712250555,9,2),(74453391312535075732866,8,2),(135203456970474529754637,7,2),(173903506406005311848682,6,2),(158115825475038354150612,5,2),(100432523490175710912600,4,2),(43409440203486815058993,3,2),(12125131348762133673354,2,2),(1968037008363887791875,1,2),(140656423562035331010,0,2),(-1932,20,1),(-29703828,19,1),(-33907206599,18,1),(-10166232493026,17,1),(-1188970366089936,16,1),(-66461335792053456,15,1),(-2010704625661777566,14,1),(-35793648813487153008,13,1),(-397899734558361263312,12,1),(-2885827169187510165744,11,1),(-14109511201675935029963,10,1),(-47649337465900252031846,9,1),(-113092783172308271248488,8,1),(-190728867356626840240392,7,1),(-229597110194199505060338,6,1),(-196712692095118911072984,5,1),(-118458955617862061651148,4,1),(-48804320211512439458484,3,1),(-13056403694108314431741,2,1),(-2038365220144905453630,1,1),(-140656423562035331072,0,1),(-1,21,0),(79422,20,0),(374050250,19,0),(253993023416,18,0),(53392678161207,17,0),(4725068179896138,16,0),(208579383282787702,15,0),(5113892570601729120,14,0),(74959800681946942412,13,0),(692565193387140222968,12,0),(4193203071464172759400,11,0),(17122333174439758752032,10,0),(48137408247952558477995,9,0),(94450737193701797213082,8,0),(130202189036539273898046,7,0),(125964726814435785279696,6,0),(84591814362441483748707,5,0),(38436241235771175359670,4,0),(11229023109306459624146,3,0),(1897708796582870239800,2,0),(140656423562035327229,1,0),(62,0,0)]
private def rs62 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1983),1639),((13,6831),3565),((17,431),77779),((19,389499),484975),((23,5475947),7815919),((29,370634727),198630133),((31,2067257791),798915061),((37,46622788319),94414993387),((41,2169480672703),955193924077),((43,1618109527535),6518811278203),((47,7958497144795),30679889668057),((53,4529010496716275),8379085754943727),((59,479738483085466131),573885949705303807),((61,2160494856231514079),1866440461186357735),((79,399925122615464676920687),547372244334650454480847)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes62 : NoRoots 62 := by
  exact exclusionByData 62 24 19 true 1825845 ts62 rs62 575
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes62

private def ts64 : List TermN := [(2037,20,2),(8471232,19,2),(5974088395,18,2),(1354497259968,17,2),(131528036763357,16,2),(6441860644371648,15,2),(176801674615473144,14,2),(2924920149766272000,13,2),(30750977184535008772,12,2),(213712498428656318208,11,2),(1011344657665674719101,10,2),(3331501091897044981824,9,2),(7759572679464947846505,8,2),(12902934529607093763264,7,2),(15371181844982631973116,6,2),(13070346838554661367040,5,2),(7828913477032793745057,4,2),(3213768694091585987520,3,2),(857773599427494148125,2,2),(133738894534394249280,1,2),(9223372036854775807,0,2),(-1,21,1),(-43008,20,1),(-88106788,19,1),(-40848230720,18,1),(-6856933542843,17,1),(-526470648692736,16,1),(-21266325383326544,15,1),(-495891009757021056,14,1),(-7127040284346247300,13,1),(-66247076344688110592,12,1),(-412923228095248163696,11,1),(-1773748800101352057152,10,1),(-5358773523918301830291,9,1),(-11550419963438275307520,8,1),(-17915103144897799434264,7,1),(-20047314374077763235456,6,1),(-16112654487632990560581,5,1),(-9173436124186491706368,4,1),(-3597115094373362567140,3,1),(-921184282180870733760,2,1),(-138350580552821637121,1,1),(-9223372036854775808,0,1),(64,21,0),(675906,20,0),(774083200,19,0),(244701229102,18,0),(30631448380224,17,0),(1842826521244230,16,0),(60106398032855936,15,0),(1153280197195105200,14,0),(13799344500281659648,13,0),(107491921381379954536,12,0),(562940698841687648768,11,0),(2030022302035201294626,10,0),(5127363656851547242560,9,0),(9169184726143303076226,8,0),(11660927320769871526272,7,0),(10515797043519130097112,6,0),(6641044039317544531776,5,0),(2859245331424981143930,4,0),(796668759683331218560,3,0),(129127208515966863330,2,0),(9223372036854775744,1,0),(1,0,0)]
private def rs64 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1051),1639),((13,8155),3565),((17,24487),77779),((19,483323),484975),((23,6197171),7815919),((29,333275087),198630133),((31,1792397303),798915061),((43,4388919443039),6518811278203),((47,33692809543039),30679889668057),((59,539539834059259311),573885949705303807)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes64 : NoRoots 64 := by
  exact exclusionByData 64 17 20 false 2037 ts64 rs64 204
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes64

private def ts68 : List TermN := [(2644862,21,2),(7441624608,20,2),(4360781629578,19,2),(905416513258656,18,2),(85311541452868650,17,2),(4216719743960923440,16,2),(120240768515961961360,15,2),(2114808564347140100352,14,2),(24096522960212028499224,13,2),(184581421382568873536640,12,2),(977817887002912078129734,11,2),(3660210960850340203054176,10,2),(9836178265796202548894094,9,2),(19182614898200155495999488,8,2),(27306286509627795186045000,7,2),(28380847398330949169486976,6,2),(21401171145790360310834694,5,2),(11529239833880818751106720,4,2),(4308753587248929650786150,3,2),(1058105240067979880538720,2,2),(153181762788084116623887,1,2),(9887454823508319666108,0,2),(-2323,22,1),(-47259388,21,1),(-71720553597,20,1),(-28735203752700,19,1),(-4515964279028819,18,1),(-341279986770354060,17,1),(-14051829874282604240,16,1),(-342927346998462744800,15,1),(-5268724690096790478300,14,1),(-53298817931985226551216,13,1),(-367330268001476258914851,12,1),(-1770507931339209113564292,11,1),(-6088368539816687935195671,10,1),(-15157582537916076451946940,9,1),(-27589715636497220137824972,8,1),(-36898625637701233260663024,7,1),(-36245144396628104975393895,6,1),(-25968235354994572592312268,5,1),(-13355307241088924062035595,4,1),(-4785306773649142203964900,3,1),(-1130988325903206319123953,2,1),(-158125490199838276452420,1,1),(-9887454823508319666176,0,1),(-1,23,0),(104788,22,0),(654391078,21,0),(592445993304,20,0),(167048437821419,19,0),(19960352637893780,18,0),(1198332013769394910,17,0),(40278401432564716760,16,0),(816617026783811701740,15,0),(10540276862798224939536,14,0),(90174546763648397468568,13,0),(527239015043818820966496,12,0),(2156288348874290092383831,11,0),(6275445711576953461015620,10,0),(13151094886926161618754642,9,0),(19977599804768143639034472,8,0),(22021115413503870008234739,7,0),(17513256101461900530586884,6,0),(9900840818637556737867134,5,0),(3865552114133984016184120,4,0),(987694017938630518756009,3,0),(148238035376329956941148,2,0),(9887454823508319661553,1,0),(68,0,0)]
private def rs68 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1791),1639),((13,6991),3565),((17,57131),77779),((19,316763),484975),((23,7143023),7815919),((29,466967207),198630133),((31,1541795647),798915061),((37,41233906271),94414993387),((41,2160207067015),955193924077),((43,4393415834367),6518811278203),((47,61245493075007),30679889668057),((53,9007179152211335),8379085754943727),((59,576436696191336379),573885949705303807),((61,2095862160102418427),1866440461186357735),((67,142618382098739469247),129105974307698434039),((71,1148220797393978348779),585493773327787539961)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes68 : NoRoots 68 := by
  exact exclusionByData 68 26 21 true 2644862 ts68 rs68 732
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes68

private def ts70 : List TermN := [(2438,22,2),(13325004,21,2),(12409876941,20,2),(3735382461300,19,2),(484312561905850,18,2),(31870058661517860,17,2),(1183290715042218850,16,2),(26682362378406277920,15,2),(385582025825599950360,14,2),(3718338007882086272880,13,2),(24683670953809939987461,12,2),(115531898463990089265132,11,2),(388284621479526898808682,10,2),(949618569076284986043660,9,2),(1704951895263636988229490,8,2),(2256513245026458239727504,7,2),(2199222990195473743895646,6,2),(1566571293715709973870108,5,2),(802341133485996946608935,4,2),(286662402905446432167660,3,2),(67625763774219216221838,2,2),(9444732965739290427462,1,2),(590295810358705651711,0,2),(-1,23,1),(-56350,22,1),(-151900694,21,1),(-93101282274,20,1),(-20765598782425,19,1),(-2130139987129070,18,1),(-115648918767374150,17,1),(-3648267953819109680,16,1),(-71447383918965784500,15,1),(-912234384454710527640,14,1),(-7881755987938958986392,13,1),(-47427231047166833277870,12,1),(-203229109992793594257093,11,1),(-630749547696819381475062,10,1),(-1435446202836659430532170,9,1),(-2414468003764420292921928,8,1),(-3011960953637233399819485,7,1),(-2781923641912205764555302,6,1),(-1887194152460855679006286,5,1),(-924550812974322726938830,4,1),(-317228657835583159142771,3,1),(-72126769328204346818490,2,1),(-9739880870918643253249,1,1),(-590295810358705651712,0,1),(70,23,0),(970278,22,0),(1465706924,21,0),(614479345095,20,0),(102619975077550,19,0),(8290198249639750,18,0),(365689589573765660,17,0),(9564259527078789150,16,0),(157360895167654151928,15,0),(1702212922398376393560,14,0),(12519872477706946227120,13,0),(64248744394894737941991,12,0),(234608285762811549007302,11,0),(618455931620025294070506,10,0),(1188396944339519554953060,9,0),(1672725172158109198698750,8,0),(1723929082308666868624974,7,0),(1291917721202248584094686,6,0),(692896600896678165422428,5,0),(258162183311565175792485,4,0),(63272332172823761987930,3,0),(9149585060559937603953,2,0),(590295810358705651642,1,0),(1,0,0)]
private def rs70 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1231),1639),((13,5887),3565),((17,21767),77779),((19,384991),484975),((23,7289855),7815919),((29,397110763),198630133),((31,1246691299),798915061),((37,58476263387),94414993387),((41,1580274808959),955193924077),((43,4371669505151),6518811278203),((47,67619352706047),30679889668057),((53,5872334300565051),8379085754943727),((61,1867515395069749887),1866440461186357735)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes70 : NoRoots 70 := by
  exact exclusionByData 70 19 22 false 2438 ts70 rs70 285
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes70

private def ts74 : List TermN := [(3712650,23,2),(13534116780,22,2),(10320657311965,21,2),(2801765071526610,20,2),(346946379014165850,19,2),(22663153014612234300,18,2),(859254996673511337690,17,2),(20227878965566157132052,16,2),(310763645800373048181480,15,2),(3236137766974934309277360,14,2),(23524144520794079315143725,13,2),(122144242581328637694715938,12,2),(461166638071056639436787670,11,2),(1283311465073395844224537476,10,2),(2657326449337593276222274650,9,2),(4117820211072938787689050740,8,2),(4782811722385964613670900818,7,2),(4150450897625519302663252188,6,2),(2665910928193278351978551271,5,2),(1244869115974811498848354230,4,2),(409457213115790278550715695,3,2),(89683052171987790958752426,2,2),(11716191243999589775185251,1,2),(689465506498968201199542,0,2),(-2750,24,1),(-72278760,23,1),(-142266484475,22,1),(-74241534267290,21,1),(-15266574424932090,20,1),(-1517064059503454400,19,1),(-82574819250231498630,18,1),(-2679539393071051562700,17,1),(-55089455210477006539320,16,1),(-751004178877384173624672,15,1),(-7030306301868059655253275,14,1),(-46443512324512801771481106,13,1),(-221206813664145050996597850,12,1),(-772370914663378684569988944,11,1),(-2001964329554786939179954470,10,1),(-3885974775434542642576676220,9,1),(-5677310971107001429482314646,8,1),(-6249174528462389091336585960,7,1),(-5163293269526117701078084289,6,1),(-3171063817478161680151383678,5,1),(-1421259096416911076628000110,4,1),(-450249900238533811960483232,3,1),(-95282598229050472771087005,2,1),(-12060923997249073875779658,1,1),(-689465506498968201199616,0,1),(-1,25,0),(135050,24,0),(1091427400,23,0),(1284502361480,22,0),(473133188646690,21,0),(74246302351665360,20,0),(5887926289429344600,19,0),(263072910986115073800,18,0),(7139108449556104138290,17,0),(124284226759454982702132,16,0),(1446405584533397005203360,15,0),(11615841588486323745027360,14,0),(65981513147041495864735350,13,0),(270222850425839757007904808,12,0),(809573119286560247661992520,11,0),(1792799428305939933446698296,10,0),(2953373503586851199387776425,9,0),(3627064674649116407953264590,8,0),(3311835053575311637931774888,7,0),(2228435010844162869599124008,6,0),(1085720495561668994696302606,5,0),(371248841050797158560592480,4,0),(84255872491549851192301620,3,0),(11371458490750105674779916,2,0),(689465506498968201194141,1,0),(74,0,0)]
private def rs74 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1051),1639),((13,6831),3565),((17,52835),77779),((19,431407),484975),((23,7751839),7815919),((29,470806391),198630133),((31,2058483647),798915061),((37,66769053947),94414993387),((43,2470450911219),6518811278203),((47,48901934886643),30679889668057)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes74 : NoRoots 74 := by
  exact exclusionByData 74 28 23 true 3712650 ts74 rs74 914
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes74

private def ts76 : List TermN := [(2875,24,2),(20184840,23,2),(24244790245,22,2),(9452820529620,21,2),(1595005047226800,20,2),(137286880548741000,19,2),(6703960376006694570,18,2),(200010762191666160360,17,2),(3849290442305949068478,16,2),(49796564536134806722848,15,2),(447078299590560284347365,14,2),(2856483817832301543577044,13,2),(13247109897054563772399612,12,2),(45281413486251462889358136,11,2),(115406940513828949275657354,10,2),(221059658966145969568907880,9,2),(319630474642526324580363489,8,2),(349018891128498664673416872,7,2),(286618444314318782023459423,6,2),(175228204500337350156508476,5,2),(78276913802379111326037160,4,2),(24740478003754071274623948,3,2),(5227659696536697251558619,2,2),(661131307601750329917516,1,2),(37778931862957161709567,0,2),(-1,25,1),(-72200,24,1),(-250267940,23,1),(-198010914140,22,1),(-57251147386680,21,1),(-7647392150200440,20,1),(-543281994142248900,19,1),(-22544212308692858520,18,1),(-584099173138065927570,17,1),(-9928597619098921022496,16,1),(-115004541785064248675088,15,1),(-935064443529149367616380,14,1),(-5462975681935056186716244,13,1),(-23361169465250584767038904,12,1),(-74176373227177358136956316,11,1),(-176762580461036746142962008,10,1),(-318438810363678711113504955,9,1),(-435328084537951176650902824,8,1),(-451590388236882137886100084,7,1),(-353841534112152992654200340,6,1),(-207217146120414852625454720,5,1),(-88986355541811928613448680,4,1),(-27125273077603242107472678,3,1),(-5544058250888963480879028,2,1),(-680020773533228910772225,1,1),(-37778931862957161709568,0,1),(76,25,0),(1351675,24,0),(2630688320,23,0),(1427299618680,22,0),(309976254106200,21,0),(32736351357191790,20,0),(1898554215471513600,19,0),(65690987291835884760,18,0),(1439643405857721270408,17,0),(20900165699644865667738,16,0),(208054942161376831937280,15,0),(1458974686113778185005040,14,0),(7361134079336464675988712,13,0),(27164979117805178153254422,12,0),(74237396209486051683333504,11,0),(151547118397051555378876104,10,0),(232242640155165628767953460,9,0),(267444345121782883666284717,8,0),(230576331927929550356213824,7,0),(147385795800124575727893496,6,0),(68581009969332191626311464,5,0),(22502076290873859444555825,4,0),(4920705875150170312600704,3,0),(642241841670271749065508,2,0),(37778931862957161709492,1,0),(1,0,0)]
private def rs76 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1915),1639),((13,8155),3565),((17,54251),77779),((19,457695),484975),((23,6631387),7815919),((29,440253163),198630133),((31,2071820287),798915061),((37,34091009655),94414993387),((41,2107049369555),955193924077),((43,1370092462951),6518811278203),((47,33325339297055),30679889668057),((53,6311011774442487),8379085754943727),((61,2287520060236084827),1866440461186357735),((67,93771634701279689703),129105974307698434039),((73,6965893676339839008123),4721235761827347447805),((89,410651895594453470484020339),574085026097466684954897775)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes76 : NoRoots 76 := by
  exact exclusionByData 76 21 24 false 2875 ts76 rs76 385
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes76

private def ts80 : List TermN := [(5075109,25,2),(23480917200,24,2),(22808970522000,23,2),(7918725947205600,22,2),(1259370826782527250,21,2),(106136045048490478560,20,2),(5217426241227891192600,19,2),(160101521678258657197632,18,2),(3224892510513182062244070,17,2),(44313335089789409510984928,16,2),(428094979762434196711091832,15,2),(2977916209297867945274352480,14,2),(15202626603768961747821508266,13,2),(57822469006771761805726668000,12,2),(165765738347479688743322158824,11,2),(361244867156209536995064727872,10,2),(601703168150331345082070960115,9,2),(767747275115452628869042930224,8,2),(749432725205928741871555419360,7,2),(556478787546486377254817071776,6,2),(310725037146615877384825805775,5,2),(127907161523285074122687860880,4,2),(37547120337046056565324685988,3,2),(7420160007203416131375997920,2,2),(883120311228486612122867967,1,2),(47752569874777852400893872,0,2),(-3213,26,1),(-106923024,25,1),(-267348904875,24,1),(-177860605150800,23,1),(-46804438506267000,22,1),(-5976387243437022720,21,1),(-419836872243338570790,20,1),(-17666391421414939341600,19,1),(-473410858183494182311650,18,1),(-8459104995194344880517792,17,1),(-104435286847290216150967899,16,1),(-916175893491769262579118288,15,1),(-5840105545770503964188866380,14,1),(-27537262029969006333911296320,13,1),(-97411090647082091881686905766,12,1),(-261337360693020016733440149024,11,1),(-535938100924409190722488928583,10,1),(-844267432983988175018145672240,9,1),(-1023475883059841278735670063985,8,1),(-953130340286065202266748273904,7,1),(-677747471170857050826012489360,6,1),(-363655722009975400152688528512,5,1),(-144300549814745660955215742045,4,1),(-40949906508874471077660843120,3,1),(-7843812949114617742787340033,2,1),(-906996596165875538323308624,1,1),(-47752569874777852400893952,0,1),(-1,27,0),(170640,26,0),(1748531655,25,0),(2619011444400,24,0),(1232743180617000,23,0),(248286558875938560,22,0),(25391200659449573850,21,0),(1470480123092300733600,20,0),(52011190265045604148950,19,0),(1187310686290312241966496,18,0),(18239795144698605933591882,17,0),(194790032330028633010059552,16,0),(1483642324769167130218475460,15,0),(8225032473730477550928260160,14,0),(33726279241704678853064022858,13,0),(103566879586296338065624965792,12,0),(240365465845331615757508870941,11,0),(424160231615979917028340758960,10,0),(570670899212085995912365059305,9,0),(584852933236930750582653129552,8,0),(454151370672136502174541902640,7,0),(264244868780532146517596705664,6,0),(112974259513981582463693994195,5,0),(34341237958087374779933315760,4,0),(7008445207760908983058789979,3,0),(859244026291097685922667472,2,0),(47752569874777852400887553,1,0),(80,0,0)]
private def rs80 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1231),1639),((13,6991),3565),((17,24487),77779),((19,389499),484975),((23,6158303),7815919),((29,536705447),198630133),((31,1530837419),798915061),((37,46619544287),94414993387),((41,1910387848155),955193924077),((43,3023489204179),6518811278203),((47,67473373495271),30679889668057),((53,8998010101363943),8379085754943727),((59,510052176794205563),573885949705303807),((61,1785668368965956527),1866440461186357735),((73,6286636556409347685499),4721235761827347447805)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes80 : NoRoots 80 := by
  exact exclusionByData 80 29 25 true 5075109 ts80 rs80 1016
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes80

private def ts82 : List TermN := [(3348,26,2),(29616678,25,2),(44973694350,24,2),(22248842896800,23,2),(4781980805104800,22,2),(526494607607170620,21,2),(33034843349204336640,20,2),(1272568411892402888400,19,2),(31789543342890012717576,18,2),(536881475924616814499412,17,2),(6332772782715173997189723,16,2),(53536271670689490564991056,15,2),(331148766185960788994969520,14,2),(1523736546260074365890368908,13,2),(5284414186438532436176295696,12,2),(13952336790952396238118955056,11,2),(28247840520177029682463699452,10,2),(44045910450929732629951872810,9,2),(52965166144571399130829131942,8,2),(49014002506723888447343147904,7,2),(34683435981127178597974718208,6,2),(18541644750549300006242253234,5,2),(7337565817418026036586942160,4,2),(2078294599644999379966843704,3,2),(397585478925761169831490308,2,2),(45939181145355908638834770,1,2),(2417851639229258349412351,0,2),(-1,27,1),(-90774,26,1),(-396806319,25,1),(-397224459450,24,1),(-145825099781400,23,1),(-24825576625500240,22,1),(-2256851808684975810,21,1),(-120361510260388098900,20,1),(-4026647361060965854650,19,1),(-88828021417383096421020,18,1),(-1342727917855685340837354,17,1),(-14334546413026035441212634,16,1),(-110717662377585196400388780,15,1),(-630825311009641749742863720,14,1),(-2692867191625334254699880610,13,1),(-8719136021078549453651542356,12,1),(-21615279349860672338482917843,11,1),(-41301073836945002133647884290,10,1),(-61060734593653574283351500785,9,1),(-69914041978193364674251437390,8,1),(-61842698881786685336302543152,7,1),(-41977492274955285158721628704,6,1),(-21595802216779862960657595951,5,1),(-8248604759293237991214851190,4,1),(-2261069071997986128317648125,3,1),(-419648375133728152269881262,2,1),(-47148106964970537813540865,1,1),(-2417851639229258349412352,0,1),(82,27,0),(1835757,26,0),(4512912066,25,0),(3104330006700,24,0),(858207679830000,23,0),(115873875793564830,22,0),(8631687579362167980,21,0),(385553655485692816860,20,0),(10967682939349338919668,19,0),(207913527230445475768398,18,0),(2720431561928535188796492,17,0),(25258651962716947244704407,16,0),(170134113191517097174387704,15,0),(846141053218718521829661774,14,0),(3150834026109610334779757004,13,0),(8879850672065351606547854844,12,0),(19088014270029211376907386934,11,0),(31448498891894506435507252803,10,0),(39782581233092549143961876446,9,0),(38573284080519716562998192376,8,0),(28494248161463668576352040672,7,0),(15848653872928607518077238737,6,0),(6505333727408942721260905002,5,0),(1905795996758736979602629682,4,0),(376127045627601501980370202,3,0),(44730255325741279464131835,2,0),(2417851639229258349412270,1,0),(1,0,0)]
private def rs82 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1983),1639),((13,5887),3565),((17,39627),77779),((19,483323),484975),((23,5832359),7815919),((29,467110567),198630133),((31,2069625215),798915061),((37,63609894911),94414993387),((41,2152841340287),955193924077),((43,3008841612927),6518811278203),((47,26102796538843),30679889668057),((53,7880800809176943),8379085754943727),((59,472560107385366519),573885949705303807),((61,2268397079094606843),1866440461186357735),((71,627186883952551895039),585493773327787539961)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes82 : NoRoots 82 := by
  exact exclusionByData 82 22 26 false 3348 ts82 rs82 443
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes82

private def ts86 : List TermN := [(6782027,27,2),(39130852518,26,2),(47549874374964,25,2),(20719728484133400,24,2),(4150634600852863650,23,2),(442294570163004112980,22,2),(27603695536418575756500,21,2),(1080128778876521621046072,20,2),(27875541183787810767417570,19,2),(493296012824779239252342660,18,2),(6172056544453871789764595637,17,2),(55954317802080026918962507590,16,2),(374899858276642672917439506642,15,2),(1886389913335481313798320103060,14,2),(7220538422970909003008659304820,13,2),(21238395494496985595759016427704,12,2),(48370773422667315831803683684965,11,2),(85740293671587209163401875561626,10,2),(118594045865480949187243856659640,9,2),(127981704169713022073183467610640,8,2),(107388080554428746091648783710127,7,2),(69537874698888772842441454759542,6,2),(34297534080782486320514102750646,5,2),(12613977336577276357478107769700,4,2),(3342141919244721158079841218845,3,2),(601588084208270999175636398970,2,2),(65746221773921993037220682979,1,2),(3288278229351791355200798634,0,2),(-3712,28,1),(-153735148,27,1),(-479745210294,26,1),(-399534601251240,25,1),(-132040139414882400,24,1),(-21247047481189646880,23,1),(-1887903475211528160600,22,1),(-100878076006531874691960,21,1),(-3447256223624298630048000,20,1),(-78909465377372122403701560,19,1),(-1254232215973664590343831997,18,1),(-14243063035046315107859083530,17,1),(-118241163111524709336282005664,16,1),(-731057572381682378913385429200,15,1),(-3417451546294210417122709654920,14,1),(-12225946790949859868432503699224,13,1),(-33792195459975278843458087211520,12,1),(-72673260678910362945719089494468,11,1),(-122178889792596363858828423870550,10,1),(-160934239579318711331647854810640,9,1),(-166002152130318015158358073060512,8,1),(-133590133794439029866835925651392,7,1),(-83222957043767004502953560935044,6,1),(-39603013541253596866677724537380,5,1),(-14089628459773481166999882641920,4,1),(-3619925267298311805956293709020,3,1),(-633228090759225073936046744349,2,1),(-67390360888597888714821075030,1,1),(-3288278229351791355200798720,0,1),(-1,29,0),(211990,28,0),(2706614834,27,0),(5067470013120,26,0),(2991660781523076,25,0),(758529132316355160,24,0),(98037147481018149300,23,0),(7205925819469416342960,22,0),(324956300016749176384050,21,0),(9504356350189142426372388,20,0),(188072366712497829851193564,19,0),(2602278608316369428185833120,18,0),(25846385501964201647800077519,17,0),(188201769918928522404682725570,16,0),(1021925994017059911825744053508,15,0),(4194905987924928702108113667408,14,0),(13158526183538546231453854814265,13,0),(31798414767279904714989023020938,12,0),(59531786689039256800014840436190,11,0),(86605825817394219291700578462304,10,0),(97923058141206085900926111320264,9,0),(85786013159868960528480738722160,8,0),(57809687642880999799612967953014,7,0),(29584938438618421443503826117000,6,0),(11259087022428196470844229844269,5,0),(3079150987519935112785259939690,4,0),(570770147214654872254018055110,3,0),(64102082659246097359620590640,2,0),(3288278229351791355200791325,1,0),(86,0,0)]
private def rs86 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1915),1639),((13,6831),3565),((17,21767),77779),((19,316763),484975),((23,6197171),7815919),((29,510307135),198630133),((31,1802722231),798915061),((37,36938676863),94414993387),((41,1528951569759),955193924077),((47,41635407064439),30679889668057),((59,375892040966176487),573885949705303807),((61,2259639640706674635),1866440461186357735),((79,453171216434584782544891),547372244334650454480847)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes86 : NoRoots 86 := by
  exact exclusionByData 86 31 27 true 6782027 ts86 rs86 1241
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes86

private def ts88 : List TermN := [(3857,28,2),(42284088,27,2),(79804528236,26,2),(49220342776800,25,2),(13232601124195500,24,2),(1828778855005849680,23,2),(144578809003831264140,22,2),(7045800406689272136480,21,2),(223631681933142793453374,20,2),(4821277466229620021516880,19,2),(72967025403893323229440287,18,2),(795905080536073604267371176,17,2),(6391686824324019475542330837,16,2),(38451657069168860485634221008,15,2),(175741273201088811899574791820,14,2),(617165181569443880784184218144,13,2),(1680099429873032927595398504007,12,2),(3568678214552950504489236732744,11,2),(5939631001141623618586331350520,10,2),(7760550396897949004162665084800,9,2),(7953329352580030926303733111032,8,2),(6367857025496142594891739730904,7,2),(3951288812140132626169761108858,6,2),(1874605106149769739578900470128,5,2),(665435083519578409779391635515,4,2),(170690654323028722435114511880,3,2),(29826617821532130998350770441,2,2),(3172221350668786954429005912,1,2),(154742504910672534362390527,0,2),(-1,29,1),(-112288,28,1),(-608782384,27,1),(-757967289552,26,1),(-347119746029316,25,1),(-73954828566426240,24,1),(-8442469885399902120,23,1),(-567455664111007825920,22,1),(-24018991872627326456310,21,1),(-673198291059497308429632,20,1),(-12987482260929625657019856,19,1),(-177829118821568710353682248,18,1),(-1771212265137754523946485283,17,1),(-13092335145727679981468699904,16,1),(-73001652614811986277149081496,15,1),(-311160588109325659413258913152,14,1),(-1024709003592089773103661938031,13,1),(-2628954292856398179781041045216,12,1),(-5286471559359129031013972220928,11,1),(-8364073352418265862263318818064,10,1),(-10427705102418207419279663031976,9,1),(-10232598561951624670557227484288,8,1),(-7869587852051711444107230181692,7,1),(-4704235920121429716305597855616,6,1),(-2155856862379834758557556010687,5,1),(-741054602462293079286439891360,4,1),(-184491751479749329093560110840,3,1),(-31354700057525022275179380648,2,1),(-3249592603124123221610201089,1,1),(-154742504910672534362390528,0,1),(88,29,0),(2439480,28,0),(7447884400,27,0),(6382815846408,26,0),(2205858817312416,25,0),(373670054304855570,24,0),(35059402000260300000,23,0),(1980665038436368775400,22,0),(71582578643339928395088,21,0),(1732397460015889609144488,20,0),(29091437601623421185222688,19,0),(348666974567517461858621850,18,0),(3051021756302011445320342200,17,0),(19854775766547268693471876617,16,0),(97533705118410718237728705888,15,0),(366035986120768028573745583656,14,0),(1059390837934660804581690388200,13,0),(2381184889605556393358194379280,12,0),(4175940637511065844235271474192,11,0),(5726612878192706720953474554384,10,0),(6137697069343374141069242473408,9,0),(5122327501030949129924488040985,8,0),(3303019568564717239693246506000,7,0),(1623925874971939077799868100300,6,0),(595838433010183822820694414664,5,0),(157605241251519976248097099980,4,0),(28337221211766907855112655440,3,0),(3094850098213450687247814390,2,0),(154742504910672534362390440,1,0),(1,0,0)]
private def rs88 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1791),1639),((13,8155),3565),((17,6127),77779),((19,384991),484975),((23,7243231),7815919),((29,405667455),198630133),((31,1274016255),798915061),((37,20366145279),94414993387),((41,1884406267791),955193924077),((43,2473478447483),6518811278203),((47,30099057925931),30679889668057),((53,4845663398345939),8379085754943727),((67,138344775127043061631),129105974307698434039),((71,256805961296070136423),585493773327787539961),((73,6966329391060555296075),4721235761827347447805),((109,76249462302184438161267050330063),486137958931412528767722574445563)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes88 : NoRoots 88 := by
  exact exclusionByData 88 24 28 false 3857 ts88 rs88 575
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes88

private def ts92 : List TermN := [(8887080,29,2),(62983299912,28,2),(94258766669144,27,2),(50729370994580544,26,2),(12589553056712582574,25,2),(1667364939069697740600,24,2),(129779053399892513106360,23,2),(6356640913429136167611072,22,2),(206158146445657957410704856,21,2),(4604163894111594629965324176,20,2),(73035356023136552139640292670,19,2),(843673275389884350388820688144,18,2),(7242589238472761737434437957607,17,2),(46981213651607533942731853936500,16,2),(233452400025139135526141664996600,15,2),(898557909049959237599492007115200,14,2),(2702859567360090109106023967632848,13,2),(6397182413761314182846979124811736,12,2),(11971026283410630970629266643481776,11,2),(17760521054748881536839055674185856,10,2),(20903170252484070985334508532648295,9,2),(19478805053025326145149523020067756,8,2),(14300393123928159526214361616568676,7,2),(8198016265238903019981425841699744,6,2),(3617741386326507484478841567884724,5,2),(1201816997296065663062734508527560,4,2),(290088965285821730577661589241394,3,2),(47936133171228137694781337378544,2,2),(4842821433684407635405373972751,1,2),(225305087149939210031640608676,0,2),(-4247,30,1),(-215671092,29,1),(-827245131916,28,1),(-849010190623504,27,1),(-346738199359788756,26,1),(-69152728225306720176,25,1),(-7639477865135982549060,24,1),(-509212533513652718377680,23,1),(-21783917051678920782452370,22,1),(-626617707547877030725283544,21,1),(-12567255554254087502803541169,20,1),(-180876741504942746261548589364,19,1),(-1912379071969250978504549128347,18,1),(-15139595789897956887694167036468,17,1),(-91165464188873673257944953231300,16,1),(-422991041890144739158143527265360,15,1),(-1528207879987707665798090749406193,14,1),(-4335312061541144762177097766127724,13,1),(-9718889643585325687624168452369296,12,1),(-17294174454097221289160655519465504,11,1),(-24486847281690196678354912615776136,10,1),(-27595636366619892903847391264260576,9,1),(-24698504488948954584146864969232798,8,1),(-17464747019894503479211665315929112,7,1),(-9668530956396539436494651124230381,6,1),(-4130199920251376904067601187197532,5,1),(-1331122020137305496025496149762239,4,1),(-312353626377379116166791051993452,3,1),(-50273054480389114308722159509233,2,1),(-4955473977259377240421194268764,1,1),(-225305087149939210031640608768,0,1),(-1,31,0),(259532,30,0),(4067100800,29,0),(9371710308064,28,0),(6829317036958052,27,0),(2144016890486584848,26,0),(344256502557021885402,25,0),(31547063148874754746200,24,0),(1780412163104971834652370,23,0),(65435343319899698335001448,22,0),(1634223992629368600345276072,21,0),(28674587370594965919272663328,20,0),(363032938964811920227559592015,19,0),(3388782220337897233254504014268,18,0),(23738885383566087434180391296625,17,0),(126612235781230461497177326966620,16,0),(520235699762933790578620863109785,15,0),(1662346377220617949436203954540500,14,0),(4160956228763132381018054762569496,13,0),(8201100686680204601524271399052608,12,0),(12767596538472305571611204145655976,11,0),(15713918545371464973790173348261280,10,0),(15264286642722867698610990741325445,9,0),(11647511162361000772402333187814732,8,0),(6921356734086869746883863071541277,7,0),(3158153569311962639033203738005380,6,0),(1082296381725953882115836337736348,5,0),(268922357009110477292367885373040,4,0),(45655538133854645883348414587613,3,0),(4730168890109438030389554045108,2,0),(225305087149939210031640600305,1,0),(92,0,0)]
private def rs92 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1983),1639),((13,6991),3565),((17,54251),77779),((19,431407),484975),((23,7289855),7815919),((29,333275087),198630133),((31,2067257791),798915061),((37,32413477119),94414993387),((41,2157452414711),955193924077),((43,3289298888959),6518811278203),((47,61359779336115),30679889668057),((53,7599235826057123),8379085754943727),((59,395995657749349611),573885949705303807),((61,2161604538331490271),1866440461186357735),((67,146328592288305445883),129105974307698434039),((71,1099009466176051033975),585493773327787539961),((83,6871624552427581900496639),8386668890647431246839671),((97,127270858628103616898979812779),152460013283806363887767381215),((101,2511775303737373860643351678395),2293719013732043041799788934095)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes92 : NoRoots 92 := by
  exact exclusionByData 92 33 29 true 8887080 ts92 rs92 1497
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes92

private def ts94 : List TermN := [(4402,30,2),(58956048,29,2),(136273566500,28,2),(103208145224688,27,2),(34168516668833832,26,2),(5832539008616965788,25,2),(571351901850929008290,24,2),(34618580237018271639600,23,2),(1371101347973105904867852,22,2),(37029380287078650245412528,21,2),(704986608765042388342389447,20,2),(9717661637751854713228868556,19,2),(99111541273440096783387709950,18,2),(761413417031116510456561980750,17,2),(4471411376381380135699757643675,16,2),(20316882607145549604817108144560,15,2),(72133758460445800050738480412782,14,2),(201692282187825673470412331937120,13,2),(446769444906121671985041154732072,12,2),(787196619221726251090518637752288,11,2),(1105631649748374541770425258789264,10,2),(1237855321995182050338932011175214,9,2),(1102065670321256495777897692943325,8,2),(776023255693567517099463306989928,7,2),(428195889295330610279714223321742,6,2),(182453947432580682488541841842024,5,2),(58691743088801798204440831926901,4,2),(13753513836460574854129270263060,3,2),(2211579880183331861107285421802,2,2),(217877446914226928382245863518,1,2),(9903520314283042199192993791,0,2),(-1,31,1),(-136958,30,1),(-907739272,29,1),(-1385000946280,28,1),(-779294409127948,27,1),(-204551502337389096,26,1),(-28852523671700361594,25,1),(-2403626212999353437160,24,1),(-126514044873618693222750,23,1),(-4424864763409931012714052,22,1),(-106927285794797245960699704,21,1),(-1841341739057569542689435106,20,1),(-23167736652200116587118551069,19,1),(-217374882100321013030425668150,18,1),(-1546778926555194277566100944225,17,1),(-8464255164894096585846761915880,16,1),(-36030616263889023695982701665815,15,1),(-120427823065061848436570730392658,14,1),(-318390474714359835693636308124400,13,1),(-669544129989709480157219681935952,12,1),(-1124090954910805009136666201659960,11,1),(-1509456558600836438701013880427024,10,1),(-1620789742625953154206954692976501,9,1),(-1387911423246035380571478584370060,8,1),(-942502502076015815414707306536523,7,1),(-502773802587568593748350875734634,6,1),(-207584168915700129737127601565348,5,1),(-64839972293912639339727335322254,4,1),(-14782551494116547207639167144215,3,1),(-2316804783522589184473710985122,2,1),(-222829207071368449481842360321,1,1),(-9903520314283042199192993792,0,1),(94,31,0),(3181096,30,0),(11886439120,29,0),(12501169342332,28,0),(5317334511464584,27,0),(1112047719976472130,26,0),(129237132040036183956,25,0),(9075394388036204032350,24,0),(409225134669731204969508,23,0),(12406507870067079283990296,22,0),(262117325476866171211107120,21,0),(3971083723473507295362290289,20,0),(44150761988992083655360193550,19,0),(367119238089266240285588140725,18,0),(2318893350565610964274878370050,17,0),(11269836525313032840352405351845,16,0),(42583621264250062300287327251730,15,0),(126142063648584441340171325955120,14,0),(294793262443230522894795898035808,13,0),(545918742682830587859064987426456,12,0),(803055625863137389841463623571664,11,0),(938627725423420455420059931402105,10,0),(869809422913518815965595646126490,9,0),(635750735715275987186328098302947,8,0),(363196914241918976452403044592314,7,0),(159850980539662339071163368508852,6,0),(52997218908089048939904808005224,5,0),(12773993780376017711615341153395,4,0),(2108830856922645298290657981258,3,0),(212925686757085407282649370901,2,0),(9903520314283042199192993698,1,0),(1,0,0)]
private def rs94 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1051),1639),((13,5887),3565),((17,431),77779),((19,457695),484975),((23,6994935),7815919),((29,469216687),198630133),((31,1792397303),798915061),((37,67888473971),94414993387),((41,1459752005887),955193924077),((43,4093489667955),6518811278203),((47,37241602635531),30679889668057),((53,7599226594262447),8379085754943727),((59,360789141265674111),573885949705303807),((61,1907997370707820247),1866440461186357735)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes94 : NoRoots 94 := by
  exact exclusionByData 94 25 30 false 4402 ts94 rs94 650
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes94

private def ts98 : List TermN := [(11447832,31,2),(98346653328,30,2),(178827130435668,29,2),(117224569548861096,28,2),(35526478681520927870,27,2),(5761810161301589764740,26,2),(550802984107730537014650,25,2),(33238330306677807779177892,24,2),(1332527255904071145082895784,23,2),(36917611607810993045922054000,22,2),(729255817066565266377995876715,21,2),(10533544114639915890149997801510,20,2),(113578237229881268596799114142075,19,2),(929961385848132523271406351812250,18,2),(5864759067811643423621904114586575,17,2),(28825003628877215415050886163611510,16,2),(111490790894362787652196514098986960,15,2),(342035854138365839099733459112104672,14,2),(837404747612906832223148752087686024,13,2),(1643537237575019526518604786958866960,12,2),(2593143714148482437071126316369308167,11,2),(3292518917546142774630275443307413458,10,2),(3361060499334141220117527303418210553,9,2),(2749486191890409109598170435498558026,8,2),(1791351603837316471886409741036210540,7,2),(920333676180299553437977437723224136,6,2),(367221505453897588059102981550731009,5,2),(111190179242872237078955129921936082,4,2),(24640587415476165964771817324540859,3,2),(3762991096216556129216365885711290,2,2),(353436832976133210004799562458499,1,2),(15370263527767281493147526365086,0,2),(-4818,32,1),(-296130912,31,1),(-1377715886140,30,1),(-1718919361989480,29,1),(-855468085058995144,28,1),(-208436891998142708320,27,1),(-28207223479948280089014,26,1),(-2309748249362048146468908,25,1),(-121754087547669224772345900,24,1),(-4329418290873443769679374816,23,1),(-107705921122492528316288864985,22,1),(-1930002515583061103559656369550,21,1),(-25507017511806880894568513736870,20,1),(-253513919929439520442476599722200,19,1),(-1925756822617311822841122999470625,18,1),(-11331869815319929370896570516483290,17,1),(-52234587038101492870386000939769518,16,1),(-190357756514207896477762578017486016,15,1),(-552546210019168606011765332362054680,14,1),(-1284883913588581561038149081060426256,13,1),(-2403640592347349839694716204636454608,12,1),(-3626502426172911551920375538685427392,11,1),(-4416351154439758060533917486573061295,10,1),(-4336017912242921496075310477099724110,9,1),(-3420288023765341911599986046152878654,8,1),(-2153892698433843042083568090184635984,7,1),(-1071966656915760462947359202854317243,6,1),(-415190997085879339074806950905643674,5,1),(-122263461286717056519787453911656130,4,1),(-26397229282982277716374774180420776,3,1),(-3933945663881710003658835345005181,2,1),(-361121964740016850751373325631586,1,1),(-15370263527767281493147526365184,0,1),(-1,33,0),(313698,32,0),(5955133888,31,0),(16662502232992,30,0),(14781165239006144,29,0),(5664139096125511120,28,0),(1113266301631124582480,27,0),(125256790393059209046120,26,0),(8707352223989843480209608,25,0),(395540268132175738750649016,24,0),(12254477009983118468328934080,23,0),(267789906436362029999396984160,22,0),(4240346496213212463246696564960,21,0),(49734950449352522310399177656460,20,0),(439984489705865646352064924320200,19,0),(2980172963336032081267854804096420,18,0),(15648475189278888627698556115106490,17,0),(64353942368495499119512350794406840,16,0),(209004434042960643571287257463896576,15,0),(539566064803479445465595246041814976,14,0),(1112584856284431275169788984338413184,13,0),(1838094615203557030227772971909875488,12,0),(2436190443083631248971976574807318248,11,0),(2588539581868809533615797624098441172,10,0),(2198215945359132458574410624644468204,9,0),(1483092766700156477571335191974185532,8,0),(787239660240773004397359331823293344,7,0),(323847838983081947035596055192401744,6,0),(100896056659753635983144308689915840,5,0),(22964619624450203874923486922393636,4,0),(3595879094433344075147183294001608,3,0),(345751701212249569258225799732196,2,0),(15370263527767281493147526355581,1,0),(98,0,0)]
private def rs98 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1791),1639),((13,6831),3565),((17,39627),77779),((19,389499),484975),((23,6631387),7815919),((29,397110763),198630133),((31,1541795647),798915061),((37,46622788319),94414993387),((41,2128662717871),955193924077),((43,4105381533431),6518811278203),((47,43889177919071),30679889668057),((53,8988077942370239),8379085754943727),((59,409721806715254399),573885949705303807),((61,1583576773620558399),1866440461186357735),((67,133095185930700839911),129105974307698434039),((71,1128301377465581894759),585493773327787539961),((73,6067589699812302309563),4721235761827347447805),((79,450981377099625722912567),547372244334650454480847),((109,278838400547287613201193430203839),486137958931412528767722574445563)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes98 : NoRoots 98 := by
  exact exclusionByData 98 35 31 true 11447832 ts98 rs98 1786
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes98

private def ts100 : List TermN := [(4983,32,2),(80514720,31,2),(225013499876,30,2),(206520345356400,29,2),(83059406374007720,28,2),(17268670853208782280,27,2),(2066021364713264934066,26,2),(153332126144465508709560,25,2),(7461522012131926975196100,24,2),(248408594798891392350914400,23,2),(5850467248860646043960448135,22,2),(100138795427455817124219381540,21,2),(1273418911260856239469137417870,20,2),(12252077528959471945683017330100,19,2),(90553504504936685937477987761475,18,2),(520661252468723438057965180493940,17,2),(2353602467566236437178729024680892,16,2),(8437310149984507623491275136287680,15,2),(24154694701642406000338034253432360,14,2),(55522820878749746947427189427727200,13,2),(102869318873340469163222490220108688,12,2),(153966522736696168989785423040017220,11,2),(186266000291590184117043436036296101,10,2),(181891857493643442615227133568061100,9,2),(142850203893560169524183194447093890,8,2),(89642911522235955250066296101887824,7,2),(44490542782929127177112525439092373,6,2),(17194946293652635600799763876520428,5,2),(5055289082626957451986310650907130,4,2),(1090179516196277285287164756785460,3,2),(162338504991727627729171554233511,2,2),(14894894552681695467586262663268,1,2),(633825300114114700748351602687,0,2),(-1,33,1),(-165000,32,1),(-1320151184,31,1),(-2436695675920,30,1),(-1662335621070760,29,1),(-530297419311532960,28,1),(-91136700624008808580,27,1),(-9275236066341014784840,26,1),(-598093671228219006360156,25,1),(-25704053348059039715521200,24,1),(-765674186753208152536135920,23,1),(-16308818491374239584305095100,22,1),(-254738790378204875051498333430,21,1),(-2978979601317795588139266218040,20,1),(-26534793813521026246319346301050,19,1),(-182634061216874448379929293962380,18,1),(-983069786392862712945082311159900,17,1),(-4179918119038255153129319417558520,16,1),(-14154865838379735270939521659350112,15,1),(-38429887642407452344534527846237600,14,1),(-84074267430067139155479913282627856,13,1),(-148742974539070215341389086470132800,12,1),(-213236504469805334043991173004898194,11,1),(-247788302735226839526073247697627220,10,1),(-233029265863799485332172903989650270,9,1),(-176678783557238093402304900538142328,8,1),(-107277064396031582169182023720020360,7,1),(-51624687551852483550758156683568052,6,1),(-19383675038650798627412686296336738,5,1),(-5546429413813039222249789199320680,4,1),(-1166080095884942520701779861050202,3,1),(-169548267780525682450184053718940,2,1),(-15211807202738752817960438464513,1,1),(-633825300114114700748351602688,0,1),(100,33,0),(4080153,32,0),(18422222720,31,0),(23466902759696,30,0),(12119977507854400,29,0),(3085945503168559770,28,0),(437858484376488256480,27,0),(37652480960357489165856,26,0),(2085710432623945008021504,25,0),(77943078220537277458640100,24,0),(2037204985683247744085942400,23,0),(38331049505918464116727188660,22,0),(531508889271028381403921870640,21,0),(5537320636403204611144459418295,20,0),(44043036617595706139525291991600,19,0),(271043083334162976912920395206600,18,0),(1304966040333684171075153657212040,17,0),(4960516232871566107399584001491372,16,0),(14997724969801054426355689207179520,15,0),(36273288719353310386708867558217760,14,0),(70471114720971026908825890337884800,13,0),(110253581555205404339593740473203433,12,0),(139018830948033316764117228408484720,11,0),(141107860717078131760626426955129056,10,0),(114901291395906660805050211594301600,9,0),(74585016166641514476303970003399290,8,0),(38207798084694507157120264648603584,7,0),(15210987686432745896218456459959468,6,0),(4597909852192266572579880949962768,5,0),(1017685747495725416389072046006955,4,0),(155287198527958101683346142496560,3,0),(14577981902624638117212086866776,2,0),(633825300114114700748351602588,1,0),(1,0,0)]
private def rs100 : List (Row×Nat) := [((5,7),19),((7,63),91),((11,1231),1639),((13,8155),3565),((17,57131),77779),((19,483323),484975),((23,5636063),7815919),((29,509900607),198630133),((31,1246691299),798915061),((37,68449187551),94414993387),((41,2184846461907),955193924077),((43,3527583694707),6518811278203),((47,50540955300863),30679889668057),((53,6742733510407371),8379085754943727),((59,353309210309025727),573885949705303807),((67,147279749661933434623),129105974307698434039),((83,5660398910309677140519651),8386668890647431246839671),((89,454548717943604691034038199),574085026097466684954897775),((109,229260302314514033902149765396383),486137958931412528767722574445563)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes100 : NoRoots 100 := by
  exact exclusionByData 100 27 32 false 4983 ts100 rs100 820
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes100

private def ts104 : List TermN := [(14525735,33,2),(149520677592,32,2),(326426321845008,31,2),(257463303852469824,30,2),(94098355350571033830,29,2),(18448716072779824326480,28,2),(2137391977325054921951312,27,2),(156738146571786001869289440,26,2),(7657649606059525346166417564,25,2),(259328370783169451912072652000,24,2),(6281933238857517480978453152100,23,2),(111656605777166272432161802601520,22,2),(1487021086268810544869805372872745,21,2),(15099131209125087898304415785956440,20,2),(118609561227240288654239185873732800,19,2),(729689377761561467905929155789514000,18,2),(3551951027500178007175075566139597524,17,2),(13798104051091480250793569129812268448,16,2),(43076145906460388904191734681240740128,15,2),(108676730276247106397794834536482432640,14,2),(222501929338238981071544184592954043415,13,2),(370714081384178832191774885005873818312,12,2),(503303103232515627510596739840735701688,11,2),(556658308562784048809004085487585391024,10,2),(500500111979715485399914712713676461510,9,2),(364256903842030392526153179587205797040,8,2),(213071074000566395484028713671293458012,7,2),(99100168611914787206337723130547052816,6,2),(36067462272742068573523577819863667829,5,2),(10029795744261526985736336010443714360,4,2),(2054139062127829769067302775106408400,3,2),(291568511606694359950052214158360400,2,2),(25586259715006582239809457497319999,1,2),(1044544094588061026833283441229720,0,2),(-5425,34,1),(-398989864,33,1),(-2225354637660,32,1),(-3335186896513056,31,1),(-1998047937235395768,30,1),(-587322738552246978240,29,1),(-96112136146138134854974,28,1),(-9540471221246748304233040,27,1),(-611234922984360943124781036,26,1),(-26489401296728327404133712480,25,1),(-805513677800384069506197552825,24,1),(-17698608363912736267106291757240,23,1),(-287768744983493701153668273629850,22,1),(-3531489626146115502123899242655760,21,1),(-33253378185679029337505777869573845,20,1),(-243604061910583224030155964474372600,19,1),(-1404623756260566054413251673445488028,18,1),(-6437341322365996829472224994280542240,17,1),(-23640483726572962821352490468869428952,16,1),(-70032128254033799760898799481794989888,15,1),(-168234142141510158528868564531716321840,14,1),(-329007566017408917159766764156333273984,13,1),(-525146140535598833561492306226303374355,12,1),(-684891453088627362749525429521941263496,11,1),(-729508165477884526923677955526349636918,10,1),(-633164639345974457742369954871675788080,9,1),(-445802457968271266998516203971373247179,8,1),(-252794307203948044258890358272772634280,7,1),(-114195934722181916590695634364076301566,6,1),(-40438420339847658837513189612114219696,5,1),(-10959463360752843007597548369065428465,4,1),(-2190850742585343511215816977326571800,3,1),(-303969937428727128184894461617100225,2,1),(-26108531762300612753226099217924200,1,1),(-1044544094588061026833283441229824,0,1),(-1,35,0),(374920,34,0),(8523019785,33,0),(28616620721832,32,0),(30529410065008008,31,0),(14102208988433317824,30,0),(3349397665910113315430,29,0),(456579768079629084514480,28,0),(38561092510668960662860052,27,0),(2134392688055561608714122720,26,0),(80826030718927784266710191796,25,0),(2166034922250670946121760058400,24,0),(42211543645649711267419875727350,23,0),(611662772889765059968553718739920,22,0),(6712876519683282170728915072651845,21,0),(56662963141657115016585473303010600,20,0),(372632764140599524134777461313228900,19,0),(1929935038037904430413647722713876000,18,0),(7943053235581367253284816525908630604,17,0),(26170849750609750960071568826421653728,16,0),(69436733840206429396435557812467162704,15,0),(149017573814223002663533912961729535360,14,0),(259465386976022910374641757779542222015,13,0),(367102584019208263939276798932716279352,12,0),(422017992145014601780971470468146240138,11,0),(393438149297998554985498348422204563696,10,0),(296229312174663243024957473935534279570,9,0),(178886506148176997454823980575228287440,8,0),(85724998209353223527833013690915014002,7,0),(32087352101582872054164411623877233136,6,0),(9161255348907491385316020981288832985,5,0),(1923301674551773641965324295982813000,4,0),(279428221808308606971918287542065775,3,0),(25063987667712551726392815777251400,2,0),(1044544094588061026833283441219009,1,0),(104,0,0)]
private def rs104 : List (Row×Nat) := [((5,7),19),((7,43),91),((11,1051),1639),((13,6991),3565),((17,6127),77779),((19,316763),484975),((23,5832359),7815919),((29,440253163),198630133),((31,2058483647),798915061),((37,41233906271),94414993387),((41,1756553001915),955193924077),((43,1618109527535),6518811278203),((73,6730781556922004798591),4721235761827347447805)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes104 : NoRoots 104 := by
  exact exclusionByData 104 36 33 true 14525735 ts104 rs104 1943
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes104

private def ts106 : List TermN := [(5600,34,2),(107963226,33,2),(360697801563,32,2),(396561930614496,31,2),(191460276709917888,30,2),(47892823698153603780,29,2),(6910385377903187906396,28,2),(620081293608174271795488,27,2),(36580152202943035525300224,26,2),(1480507324354608595203788136,25,2),(42516767207691962192140470675,24,2),(890193962345717213667553295160,23,2),(13894832815366084279466200751280,22,2),(164700918043311646247074241787270,21,2),(1505703392098087672652862339708390,20,2),(10755924955423383704462940845397600,19,2),(60701082843703166184008501300045472,18,2),(273147635026898773996233821140015416,17,2),(987616350562770756335409496264560860,16,2),(2887299979259841750974396327155882944,15,2),(6858867406939847987600903301233550720,14,2),(13287648165411259458520711910120764026,13,2),(21041782706949267609797706693608058798,12,2),(27261532807622935313636106013420292976,11,2),(28878376290837748389847845221109460288,10,2),(24951314834300338233994293408847821060,9,2),(17503083694326614997411092101464407331,8,2),(9895658899857564320295274418715663048,7,2),(4459631494242155138853707685620939088,6,2),(1576305932731725094078204669230582030,5,2),(426606417902931753702565206897706550,4,2),(85193726238938385156987435620692800,3,2),(11811968292926641563146280467688000,2,2),(1014120480182583521197362564300906,1,2),(40564819207303340847894502572031,0,2),(-1,35,1),(-196630,34,1),(-1878124521,33,1),(-4146200010216,32,1),(-3389804282183448,31,1),(-1298637307222411344,30,1),(-268613810892225453550,29,1),(-32978606784466539387796,28,1),(-2571635627437557151501996,27,1),(-133997001938220195928959624,26,1),(-4852629208375804133883514260,25,1),(-126024770182186079024308482150,24,1),(-2407545232764371457836177150610,23,1),(-34549138386987757924271006930460,22,1),(-378997531991276944979396842167225,21,1),(-3225170846935768467691822715601390,20,1),(-21556184947785355760578085911910700,19,1),(-114351309662969808084874754020849032,18,1),(-485716107483755569028899751812693132,17,1),(-1664075152589521554518899587729280912,16,1),(-4625915681828735374720591885673203440,15,1),(-10482891672006658193633232230162230560,14,1),(-19431031515452276848890383374442601891,13,1),(-29522373663960235973150314738167450306,12,1),(-36792307205484690316939216202210298998,11,1),(-37580036867790126093313472545309250372,10,1),(-31377927941192047025879705413934611490,9,1),(-21315474441187643226590830859911986546,8,1),(-11692764966804586297037381967381758406,7,1),(-5122116631407854792554472691453723252,6,1),(-1762796430012463576743729754735923085,5,1),(-465247577324388756433688462360382550,4,1),(-90739697614936888788535512144025025,3,1),(-12303816725815194570927001311379350,2,1),(-1034402889786235191621309815586817,1,1),(-40564819207303340847894502572032,0,1),(106,35,0),(5157495,34,0),(27823238598,33,0),(42434789341725,32,0),(26297732997262128,31,0),(8053023864807461226,30,0),(1377589916687606583940,29,0),(143191502284467899081208,28,0),(9613965969630239837033848,27,0),(436726928089014887503696716,26,0),(13918396320128295382588399224,25,0),(320372151213693840277427994375,24,0),(5453733971142711938123826493380,23,0),(70018225861700127866145557201235,22,0),(689136735727986297860542181286990,21,0),(5271558389059079808266180292021600,20,0),(31705157295846073851383614881132600,19,0),(151387750484914962002233246830900276,18,0),(578532321297115974351537064910261128,17,0),(1781178555738693945003156096133211604,16,0),(4441184653280294699120141295369056736,15,0),(9003044679553087898316439982827804425,14,0),(14875783394105083422398860968376935498,13,0),(20056363234427786702150305905284127300,12,0),(22055011067685624756851013867219001148,11,0),(19736099302285618478477807905096933614,10,0),(14308160206935787596857607011372918540,9,0),(8343448271664571125019875390474072123,8,0),(3870970208169296823750555788477945772,7,0),(1406125028073523010892336168701436255,6,0),(390451121308522308827776986328263430,5,0),(79881002573381875735314752491758600,4,0),(11330261064839914390577533249457450,3,0),(993838070578931850773415313020351,2,0),(40564819207303340847894502571926,1,0),(1,0,0)]
private def rs106 : List (Row×Nat) := [((5,11),19),((7,63),91),((11,1915),1639),((13,5887),3565),((17,52835),77779),((19,384991),484975),((23,5475947),7815919),((29,536841923),198630133),((31,2071820287),798915061),((37,58476263387),94414993387),((41,1563247901983),955193924077),((43,4388919443039),6518811278203),((47,7949878017143),30679889668057),((53,7836945078744559),8379085754943727),((59,543525540214066879),573885949705303807),((73,7044156736703701645803),4721235761827347447805),((83,8065480969276635149423967),8386668890647431246839671)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes106 : NoRoots 106 := by
  exact exclusionByData 106 29 34 false 5600 ts106 rs106 1016
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes106

private def ts110 : List TermN := [(18186129,35,2),(222004430010,34,2),(575817038343447,33,2),(540601599309911370,32,2),(235653954120926217558,31,2),(55220943153662924869836,30,2),(7663544602001929206542280,29,2),(674749655283833044938244464,28,2),(39678600253043837784830918420,27,2),(1621568661503821538043032072136,26,2),(47533809974299639184600442343125,25,2),(1025401652264038857129037593557550,24,2),(16626132083543894439237588638647485,23,2),(206232429245126048884353355226357850,22,2),(1986287657827393062872319485664756240,21,2),(15042059856812844765377278687743752160,20,2),(90528208557302381574756253112794619820,19,2),(436910305538925279317252780084687888376,18,2),(1703831863359560517144684821665841689980,17,2),(5402752518882500972599564278413469207144,16,2),(14000920954619990825605973791205447105655,15,2),(29767411527362306717194222772186617172190,14,2),(52065401002568518061814799494021626934972,13,2),(75029804865673860195698711489699388199560,12,2),(89100073291331670666409172956267725526338,11,2),(87081364152642315144148684635488933706708,10,2),(69834346776357753385190823499725265579825,9,2),(45717977038188421005624592351500613300470,8,2),(24242883953768169622996683368810785100625,7,2),(10294181770358951051955685443482891007330,6,2),(3442751349477904864189236712918447215240,5,2),(884976775220480326834135799933930233200,4,2),(168453585569397394494062772672654927049,3,2),(22333975335061036887329515753595858730,2,2),(1839046643582304260680145168605654851,1,2),(70745044697537026438728012485623698,0,2),(-6068,36,1),(-528629508,35,1),(-3498301043265,34,1),(-6231763568351190,33,1),(-4445643777874355232,32,1),(-1559159877386900096352,31,1),(-305047884969722931285260,30,1),(-36280442780169338628279600,29,1),(-2791323585640424754766982320,28,1),(-145617379483216095896468137264,27,1),(-5343818577988770314568134233245,26,1),(-142075845368979632650400218755930,25,1),(-2803281604458367073072984894767800,24,1),(-41874458291185816617021321718552200,23,1),(-481529157116749670975062257542258310,22,1),(-4323285896487196457161179661406149920,21,1),(-30670581600963791553294895026723512688,20,1),(-173685316596687189750548050717102130160,19,1),(-791914120031926744602556758793204980980,18,1),(-2928258452776575761223117010736162285016,17,1),(-8833941353741267726951915417660807288640,16,1),(-21847378273527536681888955246319212932544,15,1),(-44456344356732192421249206960101341030230,14,1),(-74619017583877145085213923549450773603560,13,1),(-103447333082524049673595982481623771075992,12,1),(-118454999900992189633019768200272880035096,11,1),(-111873782910925090635105892254365367608597,10,1),(-86871286863842517397641838679908085883650,9,1),(-55171839188367589610862160574060762821800,8,1),(-28431779102066467813593620919269825455320,7,1),(-11752148209864242805481265130198720166630,6,1),(-3831834154784384219690514741432438437040,5,1),(-961689817531843839036758171374822157300,4,1),(-178966303267933317353191840117445759300,3,1),(-23226969265090612632755065333217218749,2,1),(-1874419165931072773899509174848454766,1,1),(-70745044697537026438728012485623808,0,1),(-1,37,0),(443630,36,0),(11953899690,35,0),(47661071410920,34,0),(60497017594913361,33,0),(33316571105190603846,32,0),(9454392574597911934532,31,0),(1543350775988799588372320,30,0),(156465991294334235553094060,29,0),(10422394697808673402537639672,28,0),(476245051490305595904821458280,27,0),(15444163966158086896665706032864,26,0),(365310675730558381771205071442265,25,0),(6445809488712034228526553685864350,24,0),(86439839981425508266434154305816630,23,0),(894892920041587393474151493652815360,22,0),(7247515226994341389590874219601131860,21,0),(46433147495009046243830597341499423400,20,0),(237573438670770915818321054501259960440,19,0),(978480817328133515856233216189221878368,18,0),(3265543476061203249661479652151068862100,17,0),(8878192980933319529548195483332959937336,16,0),(19744804165046081691365049772212669856410,15,0),(36025730932684256128063454709153127211280,14,0),(54018154876658798438707585252039655187166,13,0),(66587342296882476875181947964766118351788,12,0),(67403175878696328009264204856558094956612,11,0),(55867943316710282382334247015313925535600,10,0),(37728938308449585580846889949472669734025,9,0),(20600409697159559784002079843612422356110,8,0),(8991836028605953143731429955713197708190,7,0),(3086283774346625595571539181783933485920,6,0),(812997343074465059733406357722101477575,5,0),(158365257009408279186884377514363261150,4,0),(21458667666205845398513648177073441402,3,0),(1803674121233535747460781162363490408,2,0),(70745044697537026438728012485611709,1,0),(110,0,0)]
private def rs110 : List (Row×Nat) := [((5,11),19),((7,43),91),((11,1231),1639),((13,6831),3565),((17,431),77779),((19,431407),484975),((23,7243231),7815919),((29,467110567),198630133),((31,1530837419),798915061),((37,66769053947),94414993387),((41,1580274808959),955193924077),((43,4393415834367),6518811278203),((47,33692809543039),30679889668057),((53,4978519645321115),8379085754943727),((59,320859264945815511),573885949705303807),((61,1757510802903661295),1866440461186357735),((103,9453478892054407293764383783511),9800138994852846557891742633439)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem excludes110 : NoRoots 110 := by
  exact exclusionByData 110 38 35 true 18186129 ts110 rs110 2286
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms excludes110
theorem excludesEvenRange (p q m : Nat) (lo : 14≤m) (hi : m≤110)
    (res : m%6=2∨m%6=4)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^m+p := by
  have h : m=14∨m=16∨m=20∨m=22∨m=26∨m=28∨m=32∨m=34∨m=38∨m=40∨m=44∨m=46∨m=50∨m=52∨m=56∨m=58∨m=62∨m=64∨m=68∨m=70∨m=74∨m=76∨m=80∨m=82∨m=86∨m=88∨m=92∨m=94∨m=98∨m=100∨m=104∨m=106∨m=110 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes14 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes16 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes20 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes22 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes26 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes28 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes32 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes34 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes38 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes40 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes44 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes46 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes50 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes52 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes56 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes58 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes62 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes64 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes68 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes70 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes74 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes76 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes80 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes82 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes86 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes88 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes92 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes94 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes98 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes100 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes104 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes106 p q q3 qp pOdd qOdd q3Prime primeQ pq
  · exact excludes110 p q q3 qp pOdd qOdd q3Prime primeQ pq
#print axioms excludesEvenRange

end CubicFinite
