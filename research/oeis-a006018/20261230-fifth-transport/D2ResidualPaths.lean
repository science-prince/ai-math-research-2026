import Lean

namespace WiderLastLane

/-- The preferred edge is prescribed by a short-edge matching. A row edge
outside that matching, once the maximum gap has settled, has length s. -/
def optionalMate (f g : Int → Int) (s x : Int) : Prop :=
  g x = f x ∨ g x = x + s ∨ g x = x - s

def longStart (g : Int → Int) (s x : Int) : Prop := g x = x + s

/-- If extending at x bypasses f x, its mate was already assigned before x. -/
def noBypass (f g : Int → Int) (s x : Int) : Prop :=
  longStart g s x → x < f x → g (f x) < x

theorem scalar_recurrence (f g : Int → Int) (s x : Int)
    (hs : 0 < s)
    (fInv : f (f x) = x)
    (gInv : ∀ y, g (g y) = y)
    (short : x - s < f x ∧ f x < x + s) (ne : f x ≠ x)
    (atX : optionalMate f g s x) (atF : optionalMate f g s (f x))
    (chooseX : noBypass f g s x) (chooseF : noBypass f g s (f x)) :
    longStart g s x ↔
      longStart g s (f x - s) ∧ ¬ longStart g s (x-s) := by
  have left_iff (y : Int) : longStart g s (y-s) ↔ g y = y-s := by
    unfold longStart
    rw [show y - s + s = y by omega]
    constructor
    · intro h
      simpa only [h] using gInv (y-s)
    · intro h
      simpa only [h] using gInv y
  simp only [left_iff]
  constructor
  · intro hx
    have gx : g x = x+s := hx
    have ng : g x ≠ x-s := by omega
    have nf : g (f x) ≠ x := by
      intro h
      have h' := gInv (f x)
      rw [h,gx] at h'
      omega
    refine ⟨?_,ng⟩
    rcases atF with h | h | h
    · exact (nf (h.trans fInv)).elim
    · by_cases hy : x < f x
      · have := chooseX hx hy
        omega
      · have hy' : f x < f (f x) := by rw [fInv]; omega
        have hle := chooseF h hy'
        rw [fInv,gx] at hle
        omega
    · exact h
  · rintro ⟨hF,hU⟩
    rcases atX with h | h | h
    · have e := gInv x
      have ey : g (f x) = x := by simpa only [h] using e
      omega
    · exact h
    · exact (hU h).elim

end WiderLastLane

#print axioms WiderLastLane.scalar_recurrence

namespace WiderLastLane

abbrev Edge := Nat × Nat
abbrev Live := Nat → Bool

def both (a : Live) (ij : Edge) : Bool := a ij.1 && a ij.2

/-- Process one residual short edge; it extinguishes the two incident
strands precisely if both were carrying a long start. -/
def kill (a : Live) (ij : Edge) : Live :=
  fun x => if (x = ij.1 ∨ x = ij.2) ∧ both a ij = true then false else a x

def replay : List Edge → Live → Live
  | [], a => a
  | ij :: es, a => replay es (kill a ij)

theorem replay_append (es fs : List Edge) (a : Live) :
    replay (es ++ fs) a = replay fs (replay es a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simpa only [List.cons_append, replay] using ih (kill a e)

theorem kill_down (a : Live) (ij : Edge) (x : Nat) :
    kill a ij x = true → a x = true := by
  unfold kill
  split <;> simp

theorem kill_pair (a : Live) (ij : Edge) : both (kill a ij) ij = false := by
  rcases ij with ⟨i,j⟩
  cases hi : a i <;> cases hj : a j <;> simp [kill,both,hi,hj]

theorem kill_id_of_gap (a : Live) (ij : Edge) (h : both a ij = false) :
    kill a ij = a := by
  funext x
  simp [kill,h]

theorem replay_down (es : List Edge) (a : Live) (x : Nat) :
    replay es a x = true → a x = true := by
  induction es generalizing a with
  | nil => exact id
  | cons e es ih => exact fun h => kill_down a e x (ih (kill a e) h)

theorem replay_gap (es : List Edge) (a : Live) (ij : Edge) (h : both a ij = false) :
    both (replay es a) ij = false := by
  cases e : both (replay es a) ij with
  | false => rfl
  | true =>
    have z := Bool.and_eq_true_iff.mp e
    have t := Bool.and_eq_true_iff.mpr
      ⟨replay_down es a _ z.1,replay_down es a _ z.2⟩
    unfold both at h
    rw [h] at t
    contradiction

theorem replay_seen (es : List Edge) (a : Live) (ij : Edge) (h : ij ∈ es) :
    both (replay es a) ij = false := by
  induction es generalizing a with
  | nil => simp at h
  | cons e es ih =>
    rcases List.mem_cons.mp h with h | h
    · subst e
      exact replay_gap es (kill a ij) ij (kill_pair a ij)
    · exact ih (kill a e) h

/-- Only a first occurrence of an unordered collision needs to be retained
(the list may already canonically order each pair). -/
theorem duplicate_irrelevant (es fs : List Edge) (a : Live) (ij : Edge) (h : ij ∈ es) :
    replay (es ++ ij :: fs) a = replay (es ++ fs) a := by
  simp only [replay_append,replay,kill_id_of_gap _ _ (replay_seen es a ij h)]

theorem no_future_clears (es fs : List Edge) (a : Live)
    (covered : ∀ ij, ij ∈ fs → ij ∈ es) :
    replay fs (replay es a) = replay es a := by
  induction fs with
  | nil => rfl
  | cons e fs ih =>
    simp only [replay,kill_id_of_gap _ _ (replay_seen es a e (covered e (by simp)))]
    exact ih (fun ij h => covered ij (by simp [h]))

def changeAt (a : Live) (i : Nat) : Live := fun x => if x = i then !a x else a x

def parity (a : Live) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity a n) (a n)

theorem parity_congr (a b : Live) (n : Nat) (h : ∀ x<n, a x = b x) :
    parity a n = parity b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, ih (fun x hx => h x (by omega)),h n (by omega)]

theorem parity_zero (a : Live) (n : Nat) (h : ∀ x<n, a x = false) :
    parity a n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [parity, ih (fun x hx => h x (by omega)),h n (by omega)]

theorem flip_parity (a : Live) (n i : Nat) (hi : i<n) :
    parity (changeAt a i) n = !parity a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      have p : parity (changeAt a n) n = parity a n :=
        parity_congr _ _ _ (fun x hx => by simp [changeAt,show x ≠ n by omega])
      simp only [parity,p,changeAt]
      cases parity a n <;> cases a n <;> rfl
    · simp only [parity, ih (by omega), changeAt,if_neg (Ne.symm h)]
      cases parity a n <;> cases a n <;> rfl

theorem kill_parity (a : Live) (n i j : Nat) (hi : i<n) (hj : j<n) (hne : i≠j) :
    parity (kill a (i,j)) n = parity a n := by
  cases e : both a (i,j) with
  | false => rw [kill_id_of_gap _ _ e]
  | true =>
    have hc := Bool.and_eq_true_iff.mp e
    have hf : kill a (i,j) = changeAt (changeAt a i) j := by
      funext x
      by_cases hx : x = i
      · subst x
        simp [kill,e,changeAt,hne,hc.1]
      · by_cases hy : x = j
        · subst x
          simp [kill,e,changeAt,Ne.symm hne,hc.2]
        · simp [kill,e,changeAt,hx,hy]
    rw [hf,flip_parity _ _ _ hj,flip_parity _ _ _ hi,Bool.not_not]

theorem replay_parity (es : List Edge) (a : Live) (n : Nat)
    (valid : ∀ ij ∈ es, ij.1<n ∧ ij.2<n ∧ ij.1≠ij.2) :
    parity (replay es a) n = parity a n := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    have hh := valid e (by simp)
    rw [replay,ih (kill a e) (fun ij h => valid ij (by simp [h]))]
    exact kill_parity a n e.1 e.2 hh.1 hh.2.1 hh.2.2

theorem complete_even_dead (es : List Edge) (a : Live) (n : Nat)
    (valid : ∀ ij ∈ es, ij.1<n ∧ ij.2<n ∧ ij.1≠ij.2)
    (complete : ∀ i j, i<n → j<n → i≠j → (i,j) ∈ es ∨ (j,i) ∈ es)
    (even : parity a n = false) :
    ∀ i<n, replay es a i = false := by
  intro i hi
  cases h : replay es a i with
  | false => rfl
  | true =>
    have only (j : Nat) (hj : j<n) (hne : j≠i) : replay es a j = false := by
      cases e : replay es a j with
      | false => rfl
      | true =>
        rcases complete i j hi hj (Ne.symm hne) with mem | mem
        · have gap := replay_seen es a (i,j) mem
          simp [both,h,e] at gap
        · have gap := replay_seen es a (j,i) mem
          simp [both,h,e] at gap
    have fix : parity (changeAt (replay es a) i) n = false := by
      apply parity_zero
      intro j hj
      by_cases e : j=i
      · subst j
        simp [changeAt,h]
      · simp [changeAt,e,only j hj e]
    rw [flip_parity _ _ _ hi,replay_parity _ _ _ valid,even] at fix
    contradiction

end WiderLastLane

#print axioms WiderLastLane.replay_seen
#print axioms WiderLastLane.duplicate_irrelevant
#print axioms WiderLastLane.no_future_clears
#print axioms WiderLastLane.replay_parity
#print axioms WiderLastLane.complete_even_dead

namespace WiderLastLane

def succLane (f : Int → Int) (s x : Int) : Int := f (x + s)
def predLane (f : Int → Int) (s x : Int) : Int := f x - s
def eventTime (f : Int → Int) (x : Int) : Int := min x (f x)

theorem lane_inverse (f : Int → Int) (s : Int) (hf : ∀ x, f (f x) = x) (x : Int) :
    predLane f s (succLane f s x) = x ∧ succLane f s (predLane f s x) = x := by
  constructor
  · change f (f (x+s))-s=x
    rw [hf]
    omega
  · change f (f x-s+s)=x
    rw [show f x-s+s=f x by omega,hf]

theorem next_above (f : Int → Int) (s x : Int)
    (h : ∀ y, y-s < f y) : x < succLane f s x := by
  have t := h (x+s)
  unfold succLane
  omega

theorem prev_below (f : Int → Int) (s x : Int)
    (h : ∀ y, f y < y+s) : predLane f s x < x := by
  have t := h x
  unfold predLane
  omega

theorem event_translate (f : Int → Int) (s x : Int)
    (hf : ∀ y,f (f y)=y) :
    eventTime f (succLane f s x) = eventTime f (x+s) := by
  unfold eventTime succLane
  rw [hf]
  exact Int.min_comm _ _

theorem event_before_next_time (f : Int → Int) (s x : Int)
    (h : ∀ y, y-s < f y) (hs : 0<s) :
    x < eventTime f (x+s) := by
  unfold eventTime
  exact Int.lt_min.mpr ⟨by omega,next_above f s x h⟩

theorem event_order (f : Int → Int) (s x : Int)
    (hf : ∀ y,f (f y)=y) (h : ∀ y,y-s<f y) (hs : 0<s) :
    eventTime f x < eventTime f (succLane f s x) := by
  rw [event_translate f s x hf]
  exact Int.lt_of_le_of_lt (Int.min_le_left _ _) (event_before_next_time f s x h hs)

theorem gap_two (f : Int → Int) (s x : Int)
    (hf : f (f x)=x) (h : x < f x) (short : f x < x+s) :
    predLane f s (f x) = x-s ∧ predLane f s x < x ∧
       predLane f s (f x) < predLane f s x := by
  unfold predLane
  omega

/-- Local pair update. The two outputs take opposite predecessor slots and
are both extinguished exactly when both input strands were live. -/
theorem both_or_clear (a b : Bool) :
    (a && !b, b && !a) = (if a && b then (false,false) else (a,b)) := by
  cases a <;> cases b <;> rfl

end WiderLastLane

#print axioms WiderLastLane.lane_inverse
#print axioms WiderLastLane.event_order
#print axioms WiderLastLane.gap_two
#print axioms WiderLastLane.both_or_clear

namespace WiderLastLane

/-- Install precisely the long edges whose complete lanes were selected;
use the residual short involution elsewhere. -/
def represented (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int) : Int :=
  if on x then x+s else if on (x-s) then x-s else f x

theorem opp_bit (f : Int → Int) (s : Int) (on : Int → Bool)
    (hf : ∀ x,f (f x)=x) (go : ∀ x,on (f x-s)=on x) (x : Int) :
    on (x-s)=on (f x) := by simpa only [hf] using go (f x)

theorem represent_inv (f : Int → Int) (s : Int) (on : Int → Bool)
    (hf : ∀ x,f (f x)=x) (go : ∀ x,on (f x-s)=on x)
    (ind : ∀ x,(on x && on (f x)) = false) (x : Int) :
    represented f s on (represented f s on x) = x := by
  by_cases hx : on x = true
  · have aux : on (x+s-s) = true := by simpa only [show x+s-s=x by omega] using hx
    have h := ind (x+s)
    have oi := opp_bit f s on hf go (x+s)
    rw [aux] at oi
    rw [← oi] at h
    have h2 : on (x+s)=false := by simpa using h
    simp only [represented, hx, ↓reduceIte, h2, Bool.false_eq_true, aux]
    omega
  · have hh : on x=false := by cases h : on x <;> simp_all
    cases hls : on (x-s)
    · have hf1 : on (f x)=false := by rw [← opp_bit f s on hf go, hls]
      have hf2 : on (f x-s)=false := by rw [go,hh]
      simp [represented,hh,hls,hf1,hf2,hf]
    · simp only [represented,hh,Bool.false_eq_true, ↓reduceIte, hls]
      omega

theorem represent_optional (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int) :
    optionalMate f (represented f s on) s x := by
  unfold optionalMate represented
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

theorem represented_long (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int)
    (hs : 0<s) (short : f x < x+s) :
    longStart (represented f s on) s x ↔ on x=true := by
  unfold longStart represented
  cases hx : on x
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases on (x-s) <;> simp <;> omega
  · simp

theorem represent_no_bypass (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int)
    (hs : 0<s) (short : f x<x+s)
    (go : ∀ x,on (f x-s)=on x) (ind : ∀ x,(on x && on (f x)) = false) :
    noBypass f (represented f s on) s x := by
  intro hx _
  have ww := (represented_long f s on x hs short).1 hx
  have ff := ind x
  simp only [ww,Bool.true_and] at ff
  unfold represented
  simp only [ff,Bool.false_eq_true, ↓reduceIte,go,ww]
  omega

end WiderLastLane

#print axioms WiderLastLane.represent_inv
#print axioms WiderLastLane.represent_optional
#print axioms WiderLastLane.represented_long
#print axioms WiderLastLane.represent_no_bypass

namespace WiderLastLane

/-- Once the first one-hole row is removed, orient every remaining length-s
edge forward and every remaining short edge from a long start to a close. -/
def remainingNext (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int) : Int :=
  if on x then f x else x+s

def remainingPrev (f : Int → Int) (s : Int) (on : Int → Bool) (x : Int) : Int :=
  if on (x-s) then f x else x-s

theorem remaining_inverse (f : Int → Int) (s : Int) (on : Int → Bool)
    (hf : ∀ x,f (f x)=x) (go : ∀ x,on (f x-s)=on x) (x : Int) :
    remainingPrev f s on (remainingNext f s on x) = x ∧
    remainingNext f s on (remainingPrev f s on x) = x := by
  constructor
  · cases hx : on x
    · simp [remainingNext,remainingPrev,hx,show x+s-s=x by omega]
    · simp [remainingPrev,remainingNext,hx,go,hf]
  · cases hx : on (x-s)
    · simp [remainingPrev,remainingNext,hx,show x-s+s=x by omega]
    · have q := opp_bit f s on hf go x
      have hF : on (f x)=true := by rw [← q,hx]
      simp [remainingPrev,remainingNext,hx,hF,hf]

theorem remaining_two_forward (f : Int → Int) (s : Int) (on : Int → Bool)
    (hs : 0<s) (short : ∀ x,x-s<f x)
    (ind : ∀ x,(on x && on (f x)) = false) (x : Int) :
    x < remainingNext f s on (remainingNext f s on x) := by
  cases hx : on x
  · unfold remainingNext
    simp only [hx,Bool.false_eq_true,↓reduceIte]
    split
    · have e := short (x+s)
      omega
    · omega
  · have q : on (f x)=false := by simpa only [hx,Bool.true_and] using ind x
    have first : remainingNext f s on x=f x := by simp [remainingNext,hx]
    rw [first]
    have e := short x
    simp [remainingNext,q]
    omega

def alternate (P N : Int → Int) (phase : Int → Bool) (x : Int) : Int :=
  if phase x then N x else P x

theorem alternate_inv (P N : Int → Int) (phase : Int → Bool)
    (np : ∀ x,N (P x)=x) (pn : ∀ x,P (N x)=x)
    (hN : ∀ x,phase (N x)= !(phase x)) (x : Int) :
    alternate P N phase (alternate P N phase x) = x := by
  have hP : phase (P x)= !(phase x) := by
    have t := hN (P x)
    rw [np] at t
    have q := congrArg Bool.not t
    simp only [Bool.not_not] at q
    exact q.symm
  cases hc : phase x
  · simp [alternate,hc,hP,np]
  · simp [alternate,hc,hN,pn]

/-- At a vertex the predecessor is always the smaller eligible short mate.
If an alternating compact matching chooses the other, its smaller mate
was already assigned before this vertex. -/
theorem alternate_greedy (P N : Int → Int) (phase : Int → Bool)
    (np : ∀ x,N (P x)=x) (forward : ∀ x,x<N (N x))
    (hN : ∀ x,phase (N x)= !(phase x)) (x : Int) :
    P x < N x ∧
      (alternate P N phase x = N x → alternate P N phase (P x)<x) := by
  have sm := forward (P x)
  rw [np] at sm
  refine ⟨sm,?_⟩
  intro h
  have hp : P (P x)<x := by
    have t := forward (P (P x))
    rw [np,np] at t
    exact t
  have on : phase x=true := by
    cases hc : phase x
    · simp [alternate,hc] at h
      omega
    · rfl
  have hp0 : phase (P x)=false := by
    have t := hN (P x)
    rw [np] at t
    have q := congrArg Bool.not t
    simp only [on,Bool.not_true,Bool.not_not] at q
    exact q.symm
  simpa [alternate,hp0] using hp

end WiderLastLane

#print axioms WiderLastLane.remaining_inverse
#print axioms WiderLastLane.remaining_two_forward
#print axioms WiderLastLane.alternate_inv
#print axioms WiderLastLane.alternate_greedy

namespace WiderLastLane

/-- The propagation rule when two short mates remain and their oriented
paths have N(N x)>x. Greedy skipping N x of course requires it to have
already been used even if it lies before x in the ordinary order. -/
theorem long_to_predecessor
    (P N G : Int → Int) (s x : Int)
    (back : P (N x)=x) (double : x<N (N x))
    (short : x-s < N x ∧ N x < x+s)
    (inv : ∀ y,G (G y)=y)
    (menu : G (N x)=P (N x) ∨ G (N x)=N (N x) ∨ G (N x)=N x+s ∨ G (N x)=N x-s)
    (greedy : G x=x+s → N x<G x → G (N x)<x)
    (e : G x=x+s) :
    G (N x-s) = (N x-s)+s := by
  have ne : N x < G x := by simpa only [e] using short.2
  have z := greedy e ne
  have hy : G (N x)=N x-s := by
    rw [back] at menu
    rcases menu with h|h|h|h <;> omega
  have t := inv (N x)
  rw [hy] at t
  omega

end WiderLastLane

#print axioms WiderLastLane.long_to_predecessor
