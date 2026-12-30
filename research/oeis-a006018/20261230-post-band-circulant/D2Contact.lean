
import Lean

namespace WiderD2

def width (m : Nat) : Int := (m : Int) + m

def predecessor (m : Nat) (b : Int → Bool) (x : Int) : Int :=
  x - 1 - if b x then width m else 0

def iter (f : Int → Int) : Nat → Int → Int
  | 0,x => x
  | n+1,x => iter f n (f x)

def visits (b : Int → Bool) : Nat → Int → Nat
  | 0,_ => 0
  | n+1,x => (if b x then 1 else 0) + visits b n (x-1)

theorem iter_add (f : Int → Int) (a n : Nat) (x : Int) :
    iter f (a+n) x = iter f n (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ i ih => rw [Nat.succ_add,iter,iter,ih]

theorem b_period (m : Nat) (b : Int → Bool) (hb : ∀ x, b (x-m) = !b x) (x : Int) :
    b (x-width m) = b x := by
  have e : x-width m = x-m-m := by unfold width; omega
  simp only [e,hb,Bool.not_not]

theorem visits_translate (b : Int → Bool) (T : Int) (bb : ∀ x,b (x-T)=b x) (n : Nat) (x : Int) :
    visits b n (x-T)=visits b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [visits,bb,show x-T-1=(x-1)-T by omega,ih]

theorem visits_concat (b : Int → Bool) (a c : Nat) (x : Int) :
    visits b (a+c) x = visits b a x + visits b c (x-(a:Int)) := by
  induction a generalizing x with
  | zero => simp [visits]
  | succ a ih =>
    simp only [Nat.succ_add, visits,ih,Int.natCast_succ,Nat.add_assoc]
    rw [show x-1-(a:Int)=x-((a:Int)+1) by omega]

theorem visits_neg (b : Int → Bool) (m : Nat) (hb : ∀ x,b (x-m)= !b x) (n : Nat) (x : Int) :
    visits b n (x-m) + visits b n x = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have t := ih (x-1)
    simp only [visits,hb,show x-(m:Int)-1=(x-1)-(m:Int) by omega]
    cases h : b x <;> simp <;> omega

theorem visits_width (b : Int → Bool) (m : Nat) (hb : ∀ x,b (x-m)= !b x) (x : Int) :
    visits b (m+m) x = m := by
  have t := visits_neg b m hb m x
  simp only [visits_concat]
  omega

theorem iter_visits (m : Nat) (b : Int → Bool) (hb : ∀ x,b (x-m)= !b x) (n : Nat) (x : Int) :
    iter (predecessor m b) n x = x - (n:Int) - width m * (visits b n x : Int) := by
  induction n generalizing x with
  | zero => simp [iter,visits]
  | succ n ih =>
    simp only [iter, ih, predecessor, visits]
    cases h : b x
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Nat.zero_add, Int.natCast_succ]
      omega
    · simp only [↓reduceIte, Int.natCast_add, Int.cast_ofNat_Int, Int.natCast_succ]
      rw [visits_translate b (width m) (b_period m b hb)]
      rw [Int.mul_add,Int.mul_one]
      omega

def pBound (m : Nat) : Int := width m * ((m:Int)+1)

theorem iter_block (m : Nat) (b : Int → Bool) (hb : ∀ x,b (x-m)= !b x) (x : Int) :
    iter (predecessor m b) (m+m) x = x-pBound m := by
  rw [iter_visits m b hb, visits_width b m hb]
  simp only [pBound,Int.natCast_add,Int.mul_add,Int.mul_one,width]
  omega

theorem iter_blocks (m : Nat) (b : Int → Bool) (hb : ∀ x,b (x-m)= !b x) (k : Nat) (x : Int) :
    iter (predecessor m b) ((m+m)*k) x = x-pBound m*(k:Int) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.mul_succ,iter_add,ih,iter_block m b hb]
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem ulong_past (m : Nat) (b r u : Int → Bool)
    (bFlip : ∀ t,b (t-m)= !b t)
    (rDef : ∀ t, r t = (((!r (t-m)) && !(b (t-m) || u (t-m-1))) || u (t-m-1)))
    (uDef : ∀ t, u t = ((!r t) && (b t || u (t-1)))) (t : Int) :
    u t = ((!(u (t-m-1))) && u (predecessor m b t)) := by
  have rest (x : Int) : r x = (u (x-m-1) || ((!r (x-m)) && b x)) := by
    rw [rDef,bFlip]
    cases h : b x <;> cases j : r (x-m) <;> cases k : u (x-m-1) <;> simp
  cases hv : b t
  · rw [uDef,rest,predecessor,hv]
    simp
  · have bv : b (t-m) = false := by simp [bFlip,hv]
    have ev : r (t-m)=u (t-1-width m) := by
      have e := rest (t-m)
      rw [bv] at e
      simpa [show t-(m:Int)-(m:Int)-1=t-1-width m by unfold width; omega] using e
    rw [uDef,rest,predecessor,hv,ev]
    cases h : u (t-1-width m) <;> cases e : u (t-m-1) <;> simp <;> assumption

theorem propagate (f : Int → Int) (u : Int → Bool)
    (h : ∀ x,u x=true → u (f x)=true) (n : Nat) (x : Int) :
    u x=true → u (iter f n x)=true := by
  induction n generalizing x with
  | zero => exact id
  | succ n ih => intro t; exact ih (f x) (h x t)

theorem period_repeat (u : Int → Bool) (p : Int) (hp : ∀ x,u (x-p)=u x) (k : Nat) (x : Int) :
    u (x-(k:Int)*p)=u x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
    rw [show x-((k:Int)*p+p)=(x-(k:Int)*p)-p by omega, hp,ih]

theorem invariant_pred (m p : Nat) (hm : 0<m) (hp : 0<p) (b u : Int → Bool)
    (bf : ∀ x,b (x-m)= !b x)
    (up : ∀ x,u (x-p)=u x)
    (uh : ∀ x,u x=true → u (predecessor m b x)=true) (x : Int) :
    u (predecessor m b x)=u x := by
  have ret : u (iter (predecessor m b) ((m+m)*p) x)=u x := by
    rw [iter_blocks _ _ bf]
    simpa [pBound,width] using period_repeat u (p:Int) up ((m+m)*(m+1)) x
  cases h : u x with
  | false =>
    cases g : u (predecessor m b x) with
    | false => rfl
    | true =>
      have npos : 0<(m+m)*p := Nat.mul_pos (by omega) hp
      have k : (m+m)*p=((m+m)*p-1)+1 := by omega
      rw [k,iter] at ret
      have z := propagate (predecessor m b) u uh ((m+m)*p-1) (predecessor m b x) g
      rw [z,h] at ret
      contradiction
  | true => exact uh x h

theorem longFlag_period (m p : Nat) (hm : 0<m) (hp : 0<p) (b r u : Int → Bool)
    (bFlip : ∀ t,b (t-m)= !b t)
    (rDef : ∀ t, r t = (((!r (t-m)) && !(b (t-m) || u (t-m-1))) || u (t-m-1)))
    (uDef : ∀ t, u t = ((!r t) && (b t || u (t-1))))
    (cycle : ∀ x, u (x-p)=u x) (x : Int) :
    u (x-pBound m)=u x := by
  have one (t : Int) : u t=true → u (predecessor m b t)=true := by
    intro ht
    have e := ulong_past m b r u bFlip rDef uDef t
    rw [ht] at e
    exact (Bool.and_eq_true_iff.mp e.symm).2
  have eq := invariant_pred m p hm hp b u bFlip cycle one
  have all (n : Nat) (y : Int) : u (iter (predecessor m b) n y)=u y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => simp only [iter,ih,eq]
  rw [← iter_block m b bFlip]
  exact all (m+m) x


theorem closeExpand (m : Nat) (b r u : Int → Bool)
    (bFlip : ∀ t,b (t-m)= !b t)
    (rDef : ∀ t, r t = (((!r (t-m)) && !(b (t-m) || u (t-m-1))) || u (t-m-1)))
    (x : Int) :
    r x = (u (x-m-1) || (b x && !(u (x-width m-1)))) := by
  have rest (t : Int) : r t = (u (t-m-1) || ((!r (t-m)) && b t)) := by
    rw [rDef,bFlip]
    cases h : b t <;> cases j : r (t-m) <;> cases k : u (t-m-1) <;> simp
  cases bt : b x
  · rw [rest,bt]
    simp
  · have e := rest (x-m)
    have b' : b (x-m) = false := by simp [bFlip,bt]
    rw [b'] at e
    have ez : r (x-m)=u (x-width m-1) := by
      simpa [show x-(m:Int)-(m:Int)-1=x-width m-1 by unfold width; omega] using e
    rw [rest,bt,ez]
    simp

theorem flags_period (m p : Nat) (hm : 0<m) (hp : 0<p) (b r u : Int → Bool)
    (bFlip : ∀ t,b (t-m)= !b t)
    (rDef : ∀ t, r t = (((!r (t-m)) && !(b (t-m) || u (t-m-1))) || u (t-m-1)))
    (uDef : ∀ t, u t = ((!r t) && (b t || u (t-1))))
    (cycle : ∀ x, u (x-p)=u x) (x : Int) :
    (b (x-pBound m),r (x-pBound m),u (x-pBound m)) = (b x,r x,u x) := by
  have bp : b (x-pBound m)=b x := by
    simpa only [pBound,Int.natCast_succ,Int.mul_comm ((m:Int)+1) (width m)] using
      period_repeat b (width m) (b_period m b bFlip) (m+1) x
  have l := longFlag_period m p hm hp b r u bFlip rDef uDef cycle
  have rp : r (x-pBound m)=r x := by
    rw [closeExpand m b r u bFlip rDef (x-pBound m),closeExpand m b r u bFlip rDef x,bp]
    rw [show x-pBound m-(m:Int)-1=(x-(m:Int)-1)-pBound m by omega, l]
    rw [show x-pBound m-width m-1=(x-width m-1)-pBound m by omega, l]
  rw [bp,rp,l]


#print axioms WiderD2.flags_period
#print axioms WiderD2.iter_blocks
#print axioms WiderD2.ulong_past
#print axioms WiderD2.invariant_pred
#print axioms WiderD2.longFlag_period

end WiderD2

namespace WiderD2

def laneCount (m : Nat) : Int := (m:Int)+1

theorem slide_increase (b : Int → Bool) (n : Nat) (x : Int) :
    visits b (n+1) (x+1) ≤ visits b (n+1) x + 1 := by
  have y := visits_concat b n 1 x
  have yz : visits b 1 (x-(n:Int)) = (if b (x-n) then 1 else 0) := by simp [visits]
  rw [yz] at y
  change (if b (x+1) then 1 else 0) + visits b n (x+1-1) ≤
    visits b (n+1) x + 1
  rw [show x+1-1=x by omega,y]
  cases b (x+1) <;> cases b (x-n) <;> simp <;> omega

theorem visit_between (f : Int → Nat)
    (inc : ∀ x, f (x+1) ≤ f x+1) (d : Nat) (x : Int) (k : Nat)
    (lo : f x≤k) (hi : k≤f (x+d)) :
    ∃ t≤d, f (x+t)=k := by
  induction d with
  | zero =>
    have hi' : k≤f x := by simpa using hi
    exact ⟨0,by omega,by simpa using (show f x=k by omega)⟩
  | succ d ih =>
    by_cases h : k≤f (x+d)
    · obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,by omega,he⟩
    · refine ⟨d+1,by omega,?_⟩
      have q := inc (x+d)
      have e : x+((d+1:Nat):Int)=x+d+1 := by omega
      rw [e] at hi ⊢
      omega

theorem window_range (m : Nat) (b : Int → Bool) (h : ∀ x, b (x-m)= !b x)
    (a : Nat) (x0 : Int)
    (first : visits b (m+1) x0 = a)
    (low : ∀ x,a ≤ visits b (m+1) x) (v : Nat) :
    (∃ x,visits b (m+1) x=v) ↔ a≤v ∧ v+a≤m+1 := by
  constructor
  · rintro ⟨x,hx⟩
    have y := visits_neg b m h (m+1) x
    have l := low (x-m)
    rw [hx] at y
    exact ⟨by simpa only [hx] using low x,by omega⟩
  · rintro ⟨l,u⟩
    have y := visits_neg b m h (m+1) (x0+m)
    rw [show x0+(m:Int)-(m:Int)=x0 by omega,first] at y
    obtain ⟨t,_,ht⟩ :=
      visit_between (visits b (m+1)) (slide_increase b m) m x0 v
        (by rwa [first]) (by omega)
    exact ⟨x0+t,ht⟩

theorem lane_translate (m : Nat) (L : Int → Int)
    (norm : ∀ x,L x % laneCount m = L x)
    (slide : ∀ x,L (x-width m) = (L x-1)%laneCount m)
    (n : Nat) (x : Int) :
    L (x-width m*(n:Int)) = (L x-(n:Int)) % laneCount m := by
  induction n with
  | zero =>
    simpa using (norm x).symm
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one,
        show x - (width m * (n:Int) + width m) =
             (x - width m * (n:Int)) - width m by omega]
    rw [slide,ih,Int.emod_sub_emod]
    congr 1
    omega

theorem label_contact_jump (m : Nat) (b : Int → Bool)
    (h : ∀ x,b (x-m)= !b x)
    (L : Int → Int)
    (norm : ∀ x,L x % laneCount m = L x)
    (slide : ∀ x,L (x-width m) = (L x-1)%laneCount m)
    (same : ∀ x,L (predecessor m b x) = L x) (x : Int) :
    (L (x-m-1)-L x)%laneCount m = (visits b (m+1) x : Int)%laneCount m := by
  have invariance (n : Nat) (y : Int) : L (iter (predecessor m b) n y) = L y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih => simp only [iter,ih,same]
  have cy := invariance (m+1) x
  rw [iter_visits m b h] at cy
  simp only [Int.natCast_succ] at cy
  rw [show x - ((m:Int)+1) - width m * (visits b (m+1) x:Int) =
      (x - (m:Int) - 1) - width m * (visits b (m+1) x:Int) by omega,
      lane_translate m L norm slide] at cy
  rw [← cy,Int.sub_emod_emod]
  congr 1
  omega

end WiderD2

#print axioms WiderD2.slide_increase
#print axioms WiderD2.visit_between
#print axioms WiderD2.window_range
#print axioms WiderD2.lane_translate
#print axioms WiderD2.label_contact_jump
