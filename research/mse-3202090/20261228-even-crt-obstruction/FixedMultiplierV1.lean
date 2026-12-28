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

namespace CubicFixedMix
open CubicRemainder CubicEven CubicScreen


def rows92 : List Row := [(5,7),(7,43),(11,1983),(13,6991),(17,54251),(19,431407),(23,7289855),(29,333275087),(31,2067257791),(37,32413477119),(41,2157452414711),(43,3289298888959),(47,61359779336115),(53,7599235826057123),(59,395995657749349611),(61,2161604538331490271),(67,146328592288305445883),(71,1099009466176051033975),(83,6871624552427581900496639),(97,127270858628103616898979812779),(101,2511775303737373860643351678395)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rows92_valid : rows92.all (valid 92)=true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem slab92 : slab rows92 0 1497=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem high92 (p q : Nat) (e : Int) (hp : 3≤p) (hqp : q<p) (hq : 35937≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1) (eq : p^3+q=q^92+p) : False := by
  exact signedHigh p q e 33 92 29 true 8887080 hp hqp (by decide) hq hs hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) eq

theorem excludes92 (p q : Nat)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^92+p := by
  intro eq
  by_cases h : 35937≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q 92 (by decide) primeQ pq eq
    exact high92 p q e (by omega) qp h he hd eq
  · have h24 : q%24=1 := even_requires_q_one_mod24_of_prime p q 46 pOdd qOdd q3Prime eq
    obtain ⟨k,hk,hq⟩ := qParam q 35937 1497 q3 h24 (by omega) (by decide)
    exact screenedRejects p q 92 k rows92 rows92_valid (actualSlab rows92 0 1497 k slab92 (by omega) (by omega)) hq eq

#print axioms rows92_valid
#print axioms slab92
#print axioms high92
#print axioms excludes92


def rows98 : List Row := [(5,11),(7,43),(11,1791),(13,6831),(17,39627),(19,389499),(23,6631387),(29,397110763),(31,1541795647),(37,46622788319),(41,2128662717871),(43,4105381533431),(47,43889177919071),(53,8988077942370239),(59,409721806715254399),(61,1583576773620558399),(67,133095185930700839911),(71,1128301377465581894759),(73,6067589699812302309563),(79,450981377099625722912567),(109,278838400547287613201193430203839)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rows98_valid : rows98.all (valid 98)=true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem slab98 : slab rows98 0 1786=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem high98 (p q : Nat) (e : Int) (hp : 3≤p) (hqp : q<p) (hq : 42875≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1) (eq : p^3+q=q^98+p) : False := by
  exact signedHigh p q e 35 98 31 true 11447832 hp hqp (by decide) hq hs hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) eq

theorem excludes98 (p q : Nat)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^98+p := by
  intro eq
  by_cases h : 42875≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q 98 (by decide) primeQ pq eq
    exact high98 p q e (by omega) qp h he hd eq
  · have h24 : q%24=1 := even_requires_q_one_mod24_of_prime p q 49 pOdd qOdd q3Prime eq
    obtain ⟨k,hk,hq⟩ := qParam q 42875 1786 q3 h24 (by omega) (by decide)
    exact screenedRejects p q 98 k rows98 rows98_valid (actualSlab rows98 0 1786 k slab98 (by omega) (by omega)) hq eq

#print axioms rows98_valid
#print axioms slab98
#print axioms high98
#print axioms excludes98

end CubicFixedMix
