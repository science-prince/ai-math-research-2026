import Lean

namespace WiderPureGap

def val (b : Bool) : Nat := if b then 1 else 0

def window (n : Nat → Bool) (r : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => window n r l + val (n (r+l))

theorem val_complement (b : Bool) : val b + val (!b) = 1 := by
  cases b <;> decide

theorem slide (n : Nat → Bool) (r l : Nat) :
    window n (r+1) l + val (n r) = window n r l + val (n (r+l)) := by
  induction l with
  | zero => simp [window]
  | succ l ih =>
    simp only [window]
    rw [show r+1+l=r+(l+1) by omega]
    omega

theorem half_complement (n : Nat → Bool) (d r l : Nat)
    (anti : ∀ x, n (x+d)=!n x) :
    window n r l + window n (r+d) l=l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [window]
    rw [show r+d+l=r+l+d by omega,anti]
    have v := val_complement (n (r+l))
    omega

theorem step (n : Nat → Bool) (d r : Nat)
    (anti : ∀ x, n (x+d)=!n x) :
    window n (r+1) (d+1) + val (n r) + val (n (r+1))
      = window n r (d+1)+1 := by
  have e := slide n r (d+1)
  rw [show r+(d+1)=r+1+d by omega,anti] at e
  have h := val_complement (n (r+1))
  omega

theorem first_rise (b : Nat → Nat)
    (small : ∀ x, b (x+1)≤b x+1) (r len t : Nat)
    (lo : b r≤t) (hi : t<b (r+len)) :
    ∃ z, r≤z ∧ z<r+len ∧ b z=t ∧ b (z+1)=t+1 := by
  induction len with
  | zero => simp at hi; omega
  | succ l ih =>
    by_cases e : t<b (r+l)
    · obtain ⟨z,hz,j,e,f⟩ := ih e
      exact ⟨z,hz,by omega,e,f⟩
    have a := small (r+l)
    have eq : r+(l+1)=r+l+1 := by omega
    rw [eq] at hi
    exact ⟨r+l,by omega,by omega,by omega,by omega⟩

/-- Every level between the two complementary extrema occurs at a positive
residue, i.e. one at which the negative indicator n is false. -/
theorem contact_levels (n : Nat → Bool) (d a r t : Nat)
    (anti : ∀ x,n (x+d)=!n x)
    (at_min : window n r (d+1)=a)
    (lo : a≤t) (hi : t≤d+1-a) :
    ∃ x, n x=false ∧ window n x (d+1)=t := by
  let b := fun x => window n x (d+1)
  have e := half_complement n d r (d+1) anti
  change b r + b (r+d)=d+1 at e
  have v : b r=a := at_min
  have maxeq : b (r+d)=d+1-a := by omega
  have up (x : Nat) : b (x+1)≤b x+1 := by
    have st := step n d x anti
    change b (x+1)+val (n x)+val (n (x+1))=b x+1 at st
    omega
  have pos (x : Nat) (hx : b (x+1)=b x+1) : n x=false ∧ n (x+1)=false := by
    have st := step n d x anti
    change b (x+1)+val (n x)+val (n (x+1))=b x+1 at st
    rw [hx] at st
    cases h0 : n x <;> cases h1 : n (x+1) <;> simp [h0,h1,val] at st ⊢ <;> omega
  by_cases cm : a=d+1-a
  · by_cases h : n r=false
    · exact ⟨r,h,by change b r=t; omega⟩
    have h1 : n r=true := by
      cases e : n r
      · exact False.elim (h e)
      · rfl
    have w : n (r+d)=false := by rw [anti,h1]; rfl
    exact ⟨r+d,w,by change b (r+d)=t; omega⟩
  by_cases tt : t=d+1-a
  · obtain ⟨z,_,_,a1,a2⟩ := first_rise b up r d (t-1) (by omega) (by omega)
    have x := pos z (by omega)
    exact ⟨z+1,x.2,by change b (z+1)=t; omega⟩
  obtain ⟨z,_,_,a1,a2⟩ := first_rise b up r d t (by omega) (by omega)
  exact ⟨z,(pos z (by omega)).1,a1⟩

theorem negative_run_bound (n : Nat → Bool) (d a : Nat)
    (anti : ∀ x,n (x+d)=!n x) (least : ∀ x,a≤window n x (d+1))
    (g : Nat) (ge : g+2*a=d+2) :
    ∀ r, ¬ (∀ i≤g, n (r+i)=true) := by
  intro r run
  have upper : window n r (d+1)≤d+1-a := by
    have p := half_complement n d r (d+1) anti
    have q := least (r+d)
    omega
  have dec : ∀ i≤g, window n (r+i) (d+1)+i=window n r (d+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have t := step n d (r+i) anti
      have p := run i (by omega)
      have q := run (i+1) hi
      rw [show r+i+1=r+(i+1) by omega,p,q] at t
      simp [val] at t
      omega
  have h := dec g (by omega)
  have z := least (r+g)
  omega

theorem label_representative (z c d : Int) :
    (z-1)-(c+d)=(z-c)-(d+1) := by omega

theorem label_move_one (z c c1 n1 : Int) (h : c1=c+n1) :
    z-c1=(z-c)-n1 := by omega

theorem label_move_two (z c c1 c2 n1 n2 : Int)
    (h : c1=c+n1) (h2 : c2=c1+n2) :
    (z+n2)-c2=(z-c)-n1 := by omega

end WiderPureGap

#print axioms WiderPureGap.slide
#print axioms WiderPureGap.half_complement
#print axioms WiderPureGap.step
#print axioms WiderPureGap.first_rise
#print axioms WiderPureGap.contact_levels
#print axioms WiderPureGap.negative_run_bound
#print axioms WiderPureGap.label_representative
#print axioms WiderPureGap.label_move_one
#print axioms WiderPureGap.label_move_two
