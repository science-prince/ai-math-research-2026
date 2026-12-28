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

def certTerms (m : Nat) : List TermN := (terms (remainder m)).reverse

def certTail (m : Nat) : List TermN := (certTerms m).tail

theorem certHeadVal (X Y : Int) (m b : Nat) (c : Int)
    (head : (certTerms m).head?=some (c,b,2)) :
    value X Y (remainder m) =
      termEv X Y (c,b,2)+((certTail m).map (termEv X Y)).sum := by
  have H : ((certTerms m).map (termEv X Y)).sum=value X Y (remainder m) := by
    simp [certTerms,List.sum_reverse,evAll]
  unfold certTail
  generalize h : certTerms m=L at *
  cases L with
  | nil => contradiction
  | cons t L =>
    simp only [List.head?_cons,Option.some.injEq] at head
    subst t
    simpa using H.symm

theorem signedHigh (p q : Nat) (e : Int) (T m b : Nat) (c : Int)
    (hp : 3≤p) (hqp : q<p) (hT : 0<T) (hq : T^3≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1)
    (head : (certTerms m).head?=some (c,b,2))
    (hw : (certTail m).all (fun t => decide (t.2.2≤2 ∧ wt m t≤3*b+2*m))=true)
    (lead : ((certTail m).map (abswt m T)).sum < c.natAbs*T^(3*b+2*m))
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
  have H := highReject X Y T b m c (certTail m) hT (by rw [yAbs]; omega)
    (by rwa [xAbs]) hlo hup (fun t ht => of_decide_eq_true (List.all_eq_true.mp hw t ht))
    lead hdeg bound
  have h0 := remainder_dvd X Y X m hd' hshift
  rw [certHeadVal X Y m b c head] at h0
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
namespace CubicFixedHigh
open CubicRemainder

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem high88 (p q : Nat) (e : Int)
    (hp : 3≤p) (hqp : q<p) (hq : 13824≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1)
    (eq : p^3+q=q^88+p) : False := by
  exact signedHigh p q e 24 88 28 3857 hp hqp (by decide) hq hs hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) eq

#print axioms high88

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem high94 (p q : Nat) (e : Int)
    (hp : 3≤p) (hqp : q<p) (hq : 15625≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1)
    (eq : p^3+q=q^94+p) : False := by
  exact signedHigh p q e 25 94 30 4402 hp hqp (by decide) hq hs hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) eq

#print axioms high94

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem high100 (p q : Nat) (e : Int)
    (hp : 3≤p) (hqp : q<p) (hq : 19683≤q)
    (hs : e=1∨e= -1) (hd : (q:Int)∣e*p-1)
    (eq : p^3+q=q^100+p) : False := by
  exact signedHigh p q e 27 100 32 4983 hp hqp (by decide) hq hs hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) eq

#print axioms high100

end CubicFixedHigh

namespace CubicFixedLow
open CubicScreen


def rows88 : List Row := [(5,7),(7,63),(11,1791),(13,8155),(17,6127),(19,384991),(23,7243231),(29,405667455),(31,1274016255),(37,20366145279),(41,1884406267791),(43,2473478447483),(47,30099057925931),(53,4845663398345939),(67,138344775127043061631),(71,256805961296070136423),(73,6966329391060555296075),(109,76249462302184438161267050330063)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rows88_valid : rows88.all (valid 88)=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem slab88 : slab rows88 0 575=true := by decide +kernel

theorem low88 (p q : Nat) (q3 : 3≤q) (q24 : q%24=1) (qlt : q<13824) (eq : p^3+q=q^88+p) : False := by
  obtain ⟨k,hk,hq⟩ := qParam q 13824 575 q3 q24 qlt (by decide)
  exact screenedRejects p q 88 k rows88 rows88_valid (actualSlab rows88 0 575 k slab88 (by omega) (by omega)) hq eq

#print axioms rows88_valid
#print axioms slab88
#print axioms low88


def rows94 : List Row := [(5,11),(7,63),(11,1051),(13,5887),(17,431),(19,457695),(23,6994935),(29,469216687),(31,1792397303),(37,67888473971),(41,1459752005887),(43,4093489667955),(47,37241602635531),(53,7599226594262447),(59,360789141265674111),(61,1907997370707820247)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rows94_valid : rows94.all (valid 94)=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem slab94 : slab rows94 0 650=true := by decide +kernel

theorem low94 (p q : Nat) (q3 : 3≤q) (q24 : q%24=1) (qlt : q<15625) (eq : p^3+q=q^94+p) : False := by
  obtain ⟨k,hk,hq⟩ := qParam q 15625 650 q3 q24 qlt (by decide)
  exact screenedRejects p q 94 k rows94 rows94_valid (actualSlab rows94 0 650 k slab94 (by omega) (by omega)) hq eq

#print axioms rows94_valid
#print axioms slab94
#print axioms low94


def rows100 : List Row := [(5,7),(7,63),(11,1231),(13,8155),(17,57131),(19,483323),(23,5636063),(29,509900607),(31,1246691299),(37,68449187551),(41,2184846461907),(43,3527583694707),(47,50540955300863),(53,6742733510407371),(59,353309210309025727),(67,147279749661933434623),(83,5660398910309677140519651),(89,454548717943604691034038199),(109,229260302314514033902149765396383)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem rows100_valid : rows100.all (valid 100)=true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem slab100 : slab rows100 0 820=true := by decide +kernel

theorem low100 (p q : Nat) (q3 : 3≤q) (q24 : q%24=1) (qlt : q<19683) (eq : p^3+q=q^100+p) : False := by
  obtain ⟨k,hk,hq⟩ := qParam q 19683 820 q3 q24 qlt (by decide)
  exact screenedRejects p q 100 k rows100 rows100_valid (actualSlab rows100 0 820 k slab100 (by omega) (by omega)) hq eq

#print axioms rows100_valid
#print axioms slab100
#print axioms low100

end CubicFixedLow

namespace CubicFixed
open CubicRemainder CubicEven CubicFixedHigh CubicFixedLow

theorem excludes88 (p q : Nat)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^88+p := by
  intro eq
  by_cases h : 13824≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q 88 (by decide) primeQ pq eq
    exact high88 p q e (by omega) qp h he hd eq
  · have hm : q%24=1 := even_requires_q_one_mod24_of_prime p q 44 pOdd qOdd q3Prime eq
    exact low88 p q q3 hm (by omega) eq

#print axioms excludes88


theorem excludes94 (p q : Nat)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^94+p := by
  intro eq
  by_cases h : 15625≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q 94 (by decide) primeQ pq eq
    exact high94 p q e (by omega) qp h he hd eq
  · have hm : q%24=1 := even_requires_q_one_mod24_of_prime p q 47 pOdd qOdd q3Prime eq
    exact low94 p q q3 hm (by omega) eq

#print axioms excludes94


theorem excludes100 (p q : Nat)
    (q3 : 3≤q) (qp : q<p) (pOdd : p%2=1) (qOdd : q%2=1)
    (q3Prime : 3∣q → q=3)
    (primeQ : ∀ a b : Int, (q:Int) ∣ a*b → (q:Int)∣a ∨ (q:Int)∣b)
    (pq : ¬ (q:Int)∣(p:Int)) : p^3+q≠q^100+p := by
  intro eq
  by_cases h : 19683≤q
  · obtain ⟨e,he,hd⟩ := hasSign p q 100 (by decide) primeQ pq eq
    exact high100 p q e (by omega) qp h he hd eq
  · have hm : q%24=1 := even_requires_q_one_mod24_of_prime p q 50 pOdd qOdd q3Prime eq
    exact low100 p q q3 hm (by omega) eq

#print axioms excludes100

end CubicFixed
