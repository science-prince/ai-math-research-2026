
import Lean

namespace WiderTripodCoupling

def point (a b : Nat → Bool) (i : Nat) : Nat := if a i = b i then 0 else 1

def distance : Nat → (Nat → Bool) → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | n+1, a, b => distance n a b + point a b n

def edit (a : Nat → Bool) (k : Nat) (v : Bool) : Nat → Bool :=
  fun i => if i=k then v else a i

theorem point_sym (a b : Nat → Bool) (i : Nat) :
    point a b i = point b a i := by
  unfold point
  by_cases h : a i=b i
  · simp [h]
  · have h' : b i≠a i := fun e => h e.symm
    simp [h,h']

theorem dist_sym (n : Nat) (a b : Nat → Bool) :
    distance n a b = distance n b a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [distance,ih,point_sym b a]

theorem dist_eq_of (n : Nat) (a b u v : Nat → Bool)
    (h : ∀ i<n, a i=u i ∧ b i=v i) : distance n a b=distance n u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨ha,hb⟩ := h n (by omega)
    simp only [distance, ih (fun i hi => h i (by omega)), point,ha,hb]

theorem left_edit (a b : Nat → Bool) (n k : Nat) (v : Bool) (hk : k<n) :
    distance n (edit a k v) b + point a b k =
      distance n a b + point (edit a k v) b k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k=n
    · subst k
      have e : distance n (edit a n v) b = distance n a b := by
        apply dist_eq_of
        exact fun i hi => ⟨by simp [edit, show i≠n by omega],rfl⟩
      simp only [distance,e]
      omega
    · have ep : point (edit a k v) b n = point a b n := by
        simp [point,edit,show n≠k by omega]
      simp only [distance,ep]
      have t := ih (by omega)
      omega

theorem right_edit (a b : Nat → Bool) (n k : Nat) (v : Bool) (hk : k<n) :
    distance n a (edit b k v) + point a b k =
      distance n a b + point a (edit b k v) k := by
  simpa only [dist_sym n (edit b k v) a, dist_sym n b a,
    point_sym b a, point_sym (edit b k v) a] using left_edit b a n k v hk

theorem both_edit (a b : Nat → Bool) (n k : Nat) (v : Bool) (hk : k<n) :
    distance n (edit a k v) (edit b k v) + point a b k = distance n a b := by
  have l := left_edit a b n k v hk
  have r := right_edit (edit a k v) b n k v hk
  simp [point,edit] at l r
  simp only [point]
  omega

def Fresh (common own : Nat → Bool) (k : Nat) : Prop :=
  0<k ∧ own k=false ∧ common k=false ∧ ∀ j<k, own j=true ∨ common j=true

def post (a : Nat → Bool) (k : Nat) : Nat → Bool :=
  if a 0 then edit a 0 false else edit a k true

private theorem close_open (common a b : Nat → Bool) (n y : Nat)
    (h0 : 0<n) (hy : y<n) (ac : a 0=true) (bo : b 0=false) (bf : Fresh common b y) :
    distance n (edit a 0 false) (edit b y true) = distance n a b ∨
      distance n (edit a 0 false) (edit b y true) + 2 = distance n a b := by
  have l : distance n (edit a 0 false) b+1=distance n a b := by
    simpa [point,edit,ac,bo] using left_edit a b n 0 false h0
  have e : 0<y := bf.1
  have r := right_edit (edit a 0 false) b n y true hy
  cases h : a y <;>
    simp [point,edit,show y≠0 by omega,bf.2.1,h] at r <;> omega

private theorem open_open_lt (common a b : Nat → Bool) (n x y : Nat)
    (hx : x<n) (hy : y<n) (hl : x<y) (af : Fresh common a x) (bf : Fresh common b y) :
    distance n (edit a x true) (edit b y true) = distance n a b ∨
      distance n (edit a x true) (edit b y true) + 2 = distance n a b := by
  have btx : b x=true := (bf.2.2.2 x hl).resolve_right (by simp [af.2.2.1])
  have l : distance n (edit a x true) b+1=distance n a b := by
    simpa [point,edit,af.2.1,btx] using left_edit a b n x true hx
  have r := right_edit (edit a x true) b n y true hy
  cases h : a y <;> simp [point,edit,show y≠x by omega,bf.2.1,h] at r <;> omega

theorem exact_delta (common a b : Nat → Bool) (n x y : Nat)
    (h0 : 0<n) (hx : x<n) (hy : y<n)
    (af : a 0=false → Fresh common a x) (bf : b 0=false → Fresh common b y) :
    distance n (post a x) (post b y) = distance n a b ∨
      distance n (post a x) (post b y) + 2 = distance n a b := by
  cases ac : a 0 <;> cases bc : b 0
  · simp only [post,ac,bc, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.lt_trichotomy x y with lt|rfl|gt
    · exact open_open_lt common a b n x y hx hy lt (af ac) (bf bc)
    · have t := both_edit a b n x true hx
      have e : point a b x=0 := by simp [point,(af ac).2.1,(bf bc).2.1]
      exact Or.inl (by omega)
    · simpa only [dist_sym n (edit b y true) (edit a x true),dist_sym n b a] using
        open_open_lt common b a n y x hy hx gt (bf bc) (af ac)
  · simp only [post,ac,bc, Bool.false_eq_true, ↓reduceIte]
    simpa only [dist_sym n (edit b 0 false) (edit a x true),dist_sym n b a] using
      close_open common b a n x h0 hx bc ac (af ac)
  · simp only [post,ac,bc, Bool.false_eq_true, ↓reduceIte]
    exact close_open common a b n y h0 hy ac bc (bf bc)
  · simp only [post,ac,bc, ↓reduceIte]
    have t := both_edit a b n 0 false h0
    have e : point a b 0=0 := by simp [point,ac,bc]
    exact Or.inl (by omega)

theorem distance_tail (n : Nat) (a b : Nat → Bool) :
    distance (n+1) a b = point a b 0 + distance n (fun i => a (i+1)) (fun i => b (i+1)) := by
  induction n with
  | zero => simp [distance]
  | succ n ih =>
    simp only [distance, point] at *
    omega

theorem shifted_delta (common a b : Nat → Bool) (n x y : Nat)
    (hx : x<n+1) (hy : y<n+1)
    (af : a 0=false → Fresh common a x) (bf : b 0=false → Fresh common b y) :
    let u := fun i => post a x (i+1)
    let v := fun i => post b y (i+1)
    distance n u v = distance (n+1) a b ∨
      distance n u v + 2 = distance (n+1) a b := by
  have qt (u : Nat → Bool) (i : Nat) (hf : u 0=false → Fresh common u i) :
      post u i 0=false := by
    cases c : u 0
    · have z := (hf c).1
      simp [post,edit,c,show (0:Nat)≠i by omega]
    · simp [post,edit,c]
  have d := exact_delta common a b (n+1) x y (by omega) hx hy af bf
  have e : point (post a x) (post b y) 0=0 := by simp [point,qt a x af,qt b y bf]
  simpa only [distance_tail n (post a x) (post b y),e, Nat.zero_add] using d

#print axioms WiderTripodCoupling.exact_delta
#print axioms WiderTripodCoupling.shifted_delta


def firstZero : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, w => if w.testBit 0 then firstZero n (w >>> 1) + 1 else 0

theorem firstZero_spec (fuel w : Nat) (h : ∃ i, i < fuel ∧ w.testBit i = false) :
    firstZero fuel w < fuel ∧ w.testBit (firstZero fuel w) = false ∧
      ∀ i < firstZero fuel w, w.testBit i = true := by
  induction fuel generalizing w with
  | zero =>
    obtain ⟨i, hi, _⟩ := h
    omega
  | succ n ih =>
    cases hb : w.testBit 0 with
    | false =>
      simp [firstZero, hb]
    | true =>
      obtain ⟨i, hi, hbit⟩ := h
      have ip : i ≠ 0 := by intro hz; simp [hz, hb] at hbit
      have hz : (w >>> 1).testBit (i-1) = false := by
        rw [Nat.testBit_shiftRight, show 1+(i-1)=i by omega, hbit]
      obtain ⟨hl, he, ht⟩ := ih (w >>> 1) ⟨i-1, by omega, hz⟩
      rw [firstZero, hb, if_pos rfl]
      refine ⟨by omega, ?_, ?_⟩
      · rw [Nat.testBit_shiftRight, Nat.add_comm] at he
        exact he
      · intro t ht'
        by_cases t0 : t = 0
        · simpa [t0] using hb
        · have q := ht (t-1) (by omega)
          rw [Nat.testBit_shiftRight, show 1+(t-1)=t by omega] at q
          exact q

-- One column of the reflected matching process, omitting row zero.
-- The input masks record forward endpoints reserved by earlier origins;
-- all masks and the block mask use the current column as origin.

def wordStep (fuel w block : Nat) : Nat :=
  if w.testBit 0 then w >>> 1 else (w ||| (1 <<< firstZero fuel (w ||| block))) >>> 1

theorem wordStep_bits (fuel w b i : Nat) :
    (wordStep fuel w b).testBit i = post w.testBit (firstZero fuel (w ||| b)) (i+1) := by
  cases h : w.testBit 0
  · simp only [wordStep, post,h, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow, Nat.add_comm 1 i]
    by_cases hh : i+1 = firstZero fuel (w ||| b)
    · simp [edit,hh]
    · have h' : firstZero fuel (w ||| b) ≠ i+1 := fun e => hh e.symm
      simp [edit,hh,h']
  · simp [wordStep,post,edit,h,Nat.add_comm 1 i]

theorem good_first (fuel w b : Nat) (hb : b.testBit 0=true)
    (ex : ∃ i<fuel, (w ||| b).testBit i=false) :
    Fresh b.testBit w.testBit (firstZero fuel (w ||| b)) := by
  obtain ⟨_, z, g⟩ := firstZero_spec fuel (w ||| b) ex
  have z2 := Bool.or_eq_false_iff.mp ((Nat.testBit_or w b _).symm ▸ z)
  refine ⟨?_,z2.1,z2.2,?_⟩
  · apply Nat.pos_of_ne_zero
    intro e
    rw [e, hb] at z2
    simp at z2
  · intro j hj
    exact Bool.or_eq_true_iff.mp ((Nat.testBit_or w b j).symm ▸ g j hj)

theorem word_delta (n u v b : Nat) (b0 : b.testBit 0=true)
    (eU : ∃ i<n+1, (u ||| b).testBit i=false)
    (eV : ∃ i<n+1, (v ||| b).testBit i=false) :
    distance n (wordStep (n+1) u b).testBit (wordStep (n+1) v b).testBit =
      distance (n+1) u.testBit v.testBit ∨
    distance n (wordStep (n+1) u b).testBit (wordStep (n+1) v b).testBit + 2 =
      distance (n+1) u.testBit v.testBit := by
  have d := shifted_delta b.testBit u.testBit v.testBit n _ _
    (firstZero_spec _ _ eU).1 (firstZero_spec _ _ eV).1
    (fun _ => good_first _ _ _ b0 eU) (fun _ => good_first _ _ _ b0 eV)
  change distance n (fun i => post u.testBit (firstZero (n+1) (u ||| b)) (i+1))
    (fun i => post v.testBit (firstZero (n+1) (v ||| b)) (i+1)) = _ ∨ _ at d
  simpa only [← wordStep_bits] using d

#print axioms WiderTripodCoupling.word_delta

end WiderTripodCoupling
