import Lean

namespace WiderTripodBand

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
def stepRows (h : Nat) : List Nat → Nat → List Nat × Bool
  | [], _ => ([], true)
  | w::ws, block =>
    if w.testBit 0 then
      let (tail, ok) := stepRows h ws block
      (w >>> 1 :: tail, ok)
    else
      let d := firstZero 64 (w ||| block)
      let b := 1 <<< d
      let (tail, ok) := stepRows h ws (block ||| b)
      ((w ||| b) >>> 1 :: tail, decide (d ≤ h) && ok)

def step (h j : Nat) (s : List Nat) : List Nat × Bool :=
  stepRows h s (if j = 2 then 0 else 1)

def advance (h : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, w => w
  | n+1, j, w => advance h n (j+1) (step h j w).1

def good (h : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, j, w => (step h j w).2 && good h n (j+1) (step h j w).1

theorem advance_concat (h n m j : Nat) (w : List Nat) :
    advance h (n+m) j w = advance h m (j+n) (advance h n j w) := by
  induction n generalizing j w with
  | zero => simp [advance]
  | succ n ih =>
    rw [Nat.succ_add, advance, advance, ih]
    rw [show j+1+n=j+(n+1) by omega]

theorem stepRows_state_independent (h a : Nat) (ws : List Nat) (b : Nat) :
    (stepRows h ws b).1 = (stepRows a ws b).1 := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    unfold stepRows
    split <;> simp only [ih]

def genesis (n : Nat) : List Nat :=
  (List.range n).map fun i => if i=1 then 0 else 2^i

end WiderTripodBand

#print axioms WiderTripodBand.firstZero_spec
#print axioms WiderTripodBand.advance_concat
#print axioms WiderTripodBand.stepRows_state_independent

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace TripodCleanStrip

private theorem greatestBounded (p : Nat → Prop) (n : Nat) :
    (∃ x, x ≤ n ∧ p x) →
    ∃ x, x ≤ n ∧ p x ∧ ∀ y, y ≤ n → p y → y ≤ x := by
  classical
  induction n with
  | zero =>
    rintro ⟨x, hx, hpx⟩
    exact ⟨x, hx, hpx, fun y hy _ => by omega⟩
  | succ n ih =>
    intro hex
    by_cases h : p (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, h, fun _ hy _ => hy⟩
    · obtain ⟨x, hx, hpx⟩ := hex
      have reduce : ∀ y, y ≤ n + 1 → p y → y ≤ n := by
        intro y hy hpy
        apply Classical.byContradiction
        intro hnot
        have e : y = n + 1 := by omega
        rw [e] at hpy
        exact h hpy
      obtain ⟨z, hz, hpz, hzmax⟩ := ih ⟨x, reduce x hx hpx, hpx⟩
      exact ⟨z, Nat.le_trans hz (Nat.le_succ _), hpz,
        fun y hy hpy => hzmax y (reduce y hy hpy) hpy⟩

private theorem injMapNodup (f : Nat → Nat) (I : List Nat)
    (hnd : I.Nodup)
    (hinj : ∀ {i j}, i ∈ I → j ∈ I → f i = f j → i = j) :
    (I.map f).Nodup := by
  change (I.map f).Pairwise (fun x y => x ≠ y)
  exact List.pairwise_map.2
    (List.Pairwise.imp_of_mem (fun hi hj hne heq => hne (hinj hi hj heq)) hnd)

/-- The least-choice consequence needed from the coloring recurrence.
It counts colors, not distinct geometric endpoints, and includes x = y. -/
def ShortChoice (C : Nat → Nat → Nat) (d H : Nat) : Prop :=
  ∀ x y, H ≤ x → x - H ≤ y → y ≤ x + H →
    (∀ a, a < d → C a x ≠ y) → ∀ a, a < d → C a x < y ∨ C a y < x

/-- A new upper displacement beyond H needs a preceding upper displacement
beyond H in a look-back strip of width L + H. No periodicity is assumed. -/
theorem no_birth (C : Nat → Nat → Nat) (d H L : Nat)
    (hdegree : d ≤ 2 * H + 1)
    (hcol : ∀ x a b, a < d → b < d → C a x = C b x → a = b)
    (hinv : ∀ a, a < d → ∀ x, C a (C a x) = x)
    (hbound : ∀ a, a < d → ∀ x, C a x ≤ x + L)
    (hchoice : ShortChoice C d H)
    {x : Nat} (hx : H ≤ x)
    (hprev : ∀ t, x - (L + H) ≤ t → t < x → ∀ a, a < d → C a t ≤ t + H) :
    ∀ a, a < d → C a x ≤ x + H := by
  classical
  intro a ha
  apply Classical.byContradiction
  intro hfail
  have hlong : x + H < C a x := by omega
  let I := List.range d
  let A := I.map (fun b => C b x)
  let B := List.range' (x - H) (2 * H + 1)
  have hA_len : A.length = d := by simp [A, I]
  have hA_mem (z : Nat) : z ∈ A ↔ ∃ b, b < d ∧ C b x = z := by
    simp only [A, I, List.mem_map, List.mem_range]
  have hB_mem (z : Nat) : z ∈ B ↔ x - H ≤ z ∧ z ≤ x + H := by
    simp only [B, List.mem_range'_1]
    omega
  have hex : ∃ y, y ≤ x + H ∧ (x - H ≤ y ∧ y ∉ A) := by
    apply Classical.byContradiction
    intro hnone
    have hBA : B ⊆ A := by
      intro z hz
      obtain ⟨hzlo, hzhi⟩ := (hB_mem z).1 hz
      apply Classical.byContradiction
      intro hzA
      exact hnone ⟨z, hzhi, hzlo, hzA⟩
    have hnodup : (C a x :: B).Nodup :=
      List.nodup_cons.2 ⟨fun h => by have := ((hB_mem _).1 h).2; omega,
        List.nodup_range' _⟩
    have hsub : C a x :: B ⊆ A := by
      intro z hz
      rcases List.mem_cons.1 hz with hz | hz
      · exact (hA_mem z).2 ⟨a, ha, hz.symm⟩
      · exact hBA hz
    have hlength := hnodup.length_le_of_subset hsub
    simp only [List.length_cons, B, List.length_range', hA_len] at hlength
    omega
  obtain ⟨y, hyhi, ⟨hylo, hyA⟩, hymax⟩ :=
    greatestBounded (fun z => x - H ≤ z ∧ z ∉ A) (x + H) hex
  have hyMiss (b : Nat) (hb : b < d) : C b x ≠ y :=
    fun he => hyA ((hA_mem y).2 ⟨b, hb, he⟩)
  let P := I.filter (fun b => decide (C b x < y))
  let Q := I.filter (fun b => decide (C b y < x))
  have hP_mem (b : Nat) : b ∈ P ↔ b < d ∧ C b x < y := by
    simp [P, I]
  have hQ_mem (b : Nat) : b ∈ Q ↔ b < d ∧ C b y < x := by
    simp [Q, I]
  have hI_nd : I.Nodup := List.nodup_range
  have hP_nd : P.Nodup := List.filter_sublist.nodup hI_nd
  have hQ_nd : Q.Nodup := List.filter_sublist.nodup hI_nd
  have hcoverage : I ⊆ P ++ Q := by
    intro b hb
    have hb' : b < d := List.mem_range.1 hb
    rcases hchoice x y hx hylo hyhi hyMiss b hb' with hp | hq
    · exact List.mem_append.2 (Or.inl ((hP_mem b).2 ⟨hb', hp⟩))
    · exact List.mem_append.2 (Or.inr ((hQ_mem b).2 ⟨hb', hq⟩))
  have hlower : d ≤ P.length + Q.length := by
    simpa only [I, List.length_range, List.length_append] using
      hI_nd.length_le_of_subset hcoverage
  let PM := P.map (fun b => C b x)
  let QM := Q.map (fun b => C b y)
  have hPM_nd : PM.Nodup := by
    apply injMapNodup (fun b => C b x) P hP_nd
    intro b b' hb hb' he
    exact hcol x b b' ((hP_mem b).1 hb).1 ((hP_mem b').1 hb').1 he
  have hQM_nd : QM.Nodup := by
    apply injMapNodup (fun b => C b y) Q hQ_nd
    intro b b' hb hb' he
    exact hcol y b b' ((hQ_mem b).1 hb).1 ((hQ_mem b').1 hb').1 he
  let U := List.range' (y + 1) (x + H - y)
  let E := C a x :: U
  have hU_mem (z : Nat) : z ∈ U ↔ y < z ∧ z ≤ x + H := by
    simp only [U, List.mem_range'_1]
    omega
  have hU_sub : U ⊆ A := by
    intro z hz
    have hz' := (hU_mem z).1 hz
    apply Classical.byContradiction
    intro hmiss
    have hzy : z ≤ y := hymax z hz'.2 ⟨by omega, hmiss⟩
    omega
  have hE_nd : E.Nodup :=
    List.nodup_cons.2 ⟨fun h => by have := ((hU_mem _).1 h).2; omega,
      List.nodup_range' _⟩
  have hPM_small (z : Nat) (hz : z ∈ PM) : z < y := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    exact ((hP_mem b).1 hb).2
  have hE_large (z : Nat) (hz : z ∈ E) : y < z := by
    rcases List.mem_cons.1 hz with e | hu
    · omega
    · exact ((hU_mem z).1 hu).1
  have hcombined_nd : (PM ++ E).Nodup :=
    List.nodup_append.2 ⟨hPM_nd, hE_nd,
      fun z hz z' hz' he => by
        have h₁ := hPM_small z hz
        have h₂ := hE_large z' hz'
        omega⟩
  have hcombined_sub : PM ++ E ⊆ A := by
    intro z hz
    rcases List.mem_append.1 hz with hp | he
    · obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hp
      exact (hA_mem z).2 ⟨b, ((hP_mem b).1 hb).1, hbz⟩
    · rcases List.mem_cons.1 he with ha' | hu
      · exact (hA_mem z).2 ⟨a, ha, ha'.symm⟩
      · exact hU_sub hu
  have hP_upper : P.length + (x + H - y + 1) ≤ d := by
    simpa only [PM, E, U, List.length_append, List.length_map, List.length_cons,
      List.length_range', hA_len] using hcombined_nd.length_le_of_subset hcombined_sub
  let V := List.range' (y - H) (x - (y - H))
  have hQM_sub : QM ⊆ V := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hbd, hbx⟩ := (hQ_mem b).1 hb
    have hleft : y - H ≤ C b y := by
      apply Classical.byContradiction
      intro hshort
      have hin := hinv b hbd y
      have hby := hbound b hbd (C b y)
      rw [hin] at hby
      have hprior := hprev (C b y) (by omega) hbx b hbd
      rw [hin] at hprior
      omega
    apply List.mem_range'_1.2
    exact ⟨hleft, by omega⟩
  have hQ_upper : Q.length ≤ x - (y - H) := by
    simpa only [QM, V, List.length_map, List.length_range'] using
      hQM_nd.length_le_of_subset hQM_sub
  omega

/-- Every column after a clean strip also satisfies the upper bound. -/
theorem clean_strip (C : Nat → Nat → Nat) (d H L : Nat)
    (hdegree : d ≤ 2 * H + 1)
    (hcol : ∀ x a b, a < d → b < d → C a x = C b x → a = b)
    (hinv : ∀ a, a < d → ∀ x, C a (C a x) = x)
    (hbound : ∀ a, a < d → ∀ x, C a x ≤ x + L)
    (hchoice : ShortChoice C d H)
    {s : Nat} (hs : H ≤ s)
    (hclean : ∀ t, s ≤ t → t < s + (L + H) → ∀ a, a < d → C a t ≤ t + H) :
    ∀ x, s ≤ x → ∀ a, a < d → C a x ≤ x + H := by
  intro x
  refine Nat.strongRecOn (motive := fun t => s ≤ t → ∀ a, a < d → C a t ≤ t + H) x ?_
  intro t ih hst
  by_cases ht : t < s + (L + H)
  · exact hclean t hst ht
  · refine no_birth C d H L hdegree hcol hinv hbound hchoice (by omega) ?_
    intro u hu hut
    exact ih u hut (by omega)

def swapTwo (x : Nat) : Nat :=
  if x = 0 then 2 else if x = 2 then 0 else x

theorem swap_two_invol (x : Nat) : swapTwo (swapTwo x) = x := by
  by_cases h0 : x = 0
  · subst x
    decide
  by_cases h2 : x = 2
  · subst x
    decide
  · simp [swapTwo, h0, h2]

theorem swap_two_le_of_positive (x : Nat) (hx : 0 < x) : swapTwo x ≤ x := by
  have h0 : x ≠ 0 := by omega
  by_cases h2 : x = 2 <;> simp [swapTwo, h0, h2]

/-- All smaller entries are forbidden by an earlier color or an earlier
column of the same row; this is a direct consequence of literal mex. -/
def SmallerForbidden (C : Nat → Nat → Nat) : Prop :=
  ∀ a x z, 0 < a → 0 < x → z < C a x →
    (∃ b, b < a ∧ C b x = z) ∨ (∃ w, w < x ∧ C a w = z)

/-- At y = 0 the boundary and involution force a color at the edge. For
positive endpoints use row zero directly and genuine mex for all other rows. -/
theorem center_two_choice (C : Nat → Nat → Nat) (d H : Nat)
    (hpos : 0 < H) (hd : H < d)
    (hboundary : ∀ i, C 0 i = swapTwo i ∧ C i 0 = swapTwo i)
    (hinv : ∀ a, a < d → ∀ x, C a (C a x) = x)
    (hmin : SmallerForbidden C) : ShortChoice C d H := by
  intro x y hx hylo _ hmiss a ha
  have hxp : 0 < x := by omega
  by_cases hy0 : y = 0
  · subst y
    have heq : x = H := by omega
    have hgood : swapTwo x < d := Nat.lt_of_le_of_lt
      (swap_two_le_of_positive x hxp) (by omega)
    have hB : C (swapTwo x) 0 = x :=
      (hboundary (swapTwo x)).2.trans (swap_two_invol x)
    have hp := hinv (swapTwo x) hgood 0
    rw [hB] at hp
    exact False.elim (hmiss _ hgood hp)
  · by_cases ha0 : a = 0
    · subst a
      have h₁ : C 0 x ≤ x := by
        rw [(hboundary x).1]
        exact swap_two_le_of_positive x hxp
      have h₂ : C 0 y ≤ y := by
        rw [(hboundary y).1]
        exact swap_two_le_of_positive y (by omega)
      have hn := hmiss 0 ha
      omega
    · by_cases hsmall : C a x < y
      · exact Or.inl hsmall
      · have hne := hmiss a ha
        have hylt : y < C a x := by omega
        rcases hmin a x y (by omega) hxp hylt with ⟨b, hb, hby⟩ | ⟨w, hw, hwy⟩
        · exact False.elim (hmiss b (by omega) hby)
        · have hi := hinv a ha w
          rw [hwy] at hi
          have hlt : C a y < x := by simpa only [hi] using hw
          exact Or.inr hlt

/-- A center-two instance of the strip criterion with every boundary case
retained. The actual finite-strip computation is a separate obligation. -/
theorem center_two_clean_strip (C : Nat → Nat → Nat) (d H L : Nat)
    (hpos : 0 < H) (hd : H < d) (hdegree : d ≤ 2 * H + 1)
    (hboundary : ∀ i, C 0 i = swapTwo i ∧ C i 0 = swapTwo i)
    (hcol : ∀ x a b, a < d → b < d → C a x = C b x → a = b)
    (hinv : ∀ a, a < d → ∀ x, C a (C a x) = x)
    (hbound : ∀ a, a < d → ∀ x, C a x ≤ x + L)
    (hmin : SmallerForbidden C)
    {s : Nat} (hs : H ≤ s)
    (hclean : ∀ t, s ≤ t → t < s + (L + H) → ∀ a, a < d → C a t ≤ t + H) :
    ∀ x, s ≤ x → ∀ a, a < d → C a x ≤ x + H :=
  clean_strip C d H L hdegree hcol hinv hbound
    (center_two_choice C d H hpos hd hboundary hinv hmin) hs hclean

end TripodCleanStrip

#print axioms TripodCleanStrip.no_birth
#print axioms TripodCleanStrip.clean_strip
#print axioms TripodCleanStrip.swap_two_invol
#print axioms TripodCleanStrip.swap_two_le_of_positive
#print axioms TripodCleanStrip.center_two_choice
#print axioms TripodCleanStrip.center_two_clean_strip

namespace WiderTripodBand

def swapTwo (x : Nat) : Nat := if x=0 then 2 else if x=2 then 0 else x
structure Rules (C : Nat → Nat → Nat) : Prop where
  boundary : ∀ i, C 0 i = swapTwo i ∧ C i 0 = swapTwo i
  pair : ∀ i j, C i (C i j) = j
  col : ∀ i a j, a < i → C a j ≠ C i j
  lower : ∀ i j z, 0 < i → 0 < j → z < C i j →
    (∃ a, a < i ∧ C a j = z) ∨ (∃ b, b < j ∧ C i b = z)
  upper : ∀ i j, 0 < i → 0 < j → C i j ≤ j+i

def Encoded (C : Nat → Nat → Nat) (i j w : Nat) : Prop :=
  ∀ d, w.testBit d = true ↔ ∃ b < j, C i b = j+d

def Blocked (C : Nat → Nat → Nat) (i j w : Nat) : Prop :=
  ∀ d, w.testBit d = true ↔ ∃ a < i, C a j = j+d

def Encodes (C : Nat → Nat → Nat) (j i : Nat) : List Nat → Prop
  | [] => True
  | w::ws => Encoded C i j w ∧ Encodes C j (i+1) ws

theorem no_pending_iff (C : Nat → Nat → Nat) (h : Rules C)
    (i j w : Nat) (hw : Encoded C i j w) :
    w.testBit 0 = true ↔ C i j < j := by
  rw [hw 0, Nat.add_zero]
  constructor
  · rintro ⟨b,hb,he⟩
    have e := h.pair i b
    rw [he] at e
    omega
  · exact fun hlt => ⟨C i j,hlt,h.pair i j⟩

theorem no_birth_choice (C : Nat → Nat → Nat) (h : Rules C)
    (i j w b : Nat) (hi : 0 < i) (hj : 0 < j) (hil : i < 64)
    (hw : Encoded C i j w) (hb : Blocked C i j b) (h0 : w.testBit 0 = false) :
    firstZero 64 (w ||| b) = C i j-j := by
  let d := C i j - j
  have le : j ≤ C i j := by
    apply Classical.byContradiction
    intro hh
    have e := (no_pending_iff C h i j w hw).2 (by omega)
    simp [h0] at e
  have hd : j+d=C i j := by dsimp [d]; omega
  have dl : d<64 := by have u := h.upper i j hi hj; dsimp [d]; omega
  have hw0 : w.testBit d = false := by
    cases e : w.testBit d
    · rfl
    · exfalso
      obtain ⟨v,hv,he⟩ := (hw d).1 e
      rw [hd] at he
      have g := congrArg (C i) he
      rw [h.pair i v, h.pair i j] at g
      omega
  have hb0 : b.testBit d = false := by
    cases e : b.testBit d
    · rfl
    · exfalso
      obtain ⟨a,ha,he⟩ := (hb d).1 e
      rw [hd] at he
      exact h.col i a j ha he
  have hf : (w ||| b).testBit d = false := by simp [hw0, hb0]
  obtain ⟨_, hzero, hmin⟩ := firstZero_spec 64 (w ||| b) ⟨d,dl,hf⟩
  have hs : ∀ t<d, (w ||| b).testBit t = true := by
    intro t htd
    rcases h.lower i j (j+t) hi hj (by omega) with q|q
    · have e := (hb t).2 q
      simp [e]
    · have e := (hw t).2 q
      simp [e]
  have nlt : ¬ firstZero 64 (w ||| b) < d := by
    intro hlt
    have e := hs _ hlt
    rw [hzero] at e
    cases e
  have ngt : ¬ d < firstZero 64 (w ||| b) := by
    intro hlt
    have e := hmin _ hlt
    rw [hf] at e
    cases e
  omega

theorem encoded_shift_no_birth {C : Nat → Nat → Nat}
    {i j w : Nat} (hw : Encoded C i j w) (hback : C i j < j) :
    Encoded C i (j+1) (w >>> 1) := by
  intro d
  rw [Nat.testBit_shiftRight, hw]
  constructor
  · rintro ⟨b,hb,he⟩
    exact ⟨b,by omega,by omega⟩
  · rintro ⟨b,hb,he⟩
    have bn : b≠j := by intro e; subst b; omega
    exact ⟨b,by omega,by omega⟩

theorem encoded_shift_birth {C : Nat → Nat → Nat}
    {i j w t : Nat} (hw : Encoded C i j w) (he : C i j = j+t) :
    Encoded C i (j+1) ((w ||| (1 <<< t)) >>> 1) := by
  intro d
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true, hw,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (⟨b,hb,he'⟩ | eq)
    · exact ⟨b,by omega,by omega⟩
    · exact ⟨j,by omega,by omega⟩
  · rintro ⟨b,hb,he'⟩
    by_cases hn : b < j
    · exact Or.inl ⟨b,hn,by omega⟩
    · have eq : b=j := by omega
      rw [eq] at he'
      exact Or.inr (by omega)

theorem blocked_skip {C : Nat → Nat → Nat}
    {i j w : Nat} (hw : Blocked C i j w) (hback : C i j < j) :
    Blocked C (i+1) j w := by
  intro d
  rw [hw]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,by omega,he⟩
  · rintro ⟨a,ha,he⟩
    have an : a≠i := by intro eq; subst a; omega
    exact ⟨a,by omega,he⟩

theorem blocked_add {C : Nat → Nat → Nat}
    {i j w t : Nat} (hw : Blocked C i j w) (he : C i j = j+t) :
    Blocked C (i+1) j (w ||| (1 <<< t)) := by
  intro d
  rw [Nat.testBit_or, Bool.or_eq_true, hw, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (⟨a,ha,he'⟩ | eq)
    · exact ⟨a,by omega,he'⟩
    · exact ⟨i,by omega,by omega⟩
  · rintro ⟨a,ha,he'⟩
    by_cases hn : a < i
    · exact Or.inl ⟨a,hn,he'⟩
    · have eq : a=i := by omega
      rw [eq] at he'
      exact Or.inr (by omega)

theorem stepRows_sound {C : Nat → Nat → Nat} (h : Rules C)
    (rad : Nat) (w : List Nat) (i j b : Nat) (hi : 0 < i) (hj : 0 < j)
    (hsize : i+w.length ≤ 64) (hw : Encodes C j i w) (hb : Blocked C i j b) :
    Encodes C (j+1) i (stepRows rad w b).1 ∧
      ((stepRows rad w b).2 = true → ∀ a, i ≤ a → a < i+w.length → C a j ≤ j+rad) := by
  induction w generalizing i b with
  | nil =>
    exact ⟨True.intro, fun _ a hal har => by simp at har; omega⟩
  | cons s xs ih =>
    have hx := hw.2
    have hxs : i+1+xs.length ≤ 64 := by simp only [List.length_cons] at hsize; omega
    cases hs : s.testBit 0 with
    | true =>
      have back := (no_pending_iff C h i j s hw.1).1 hs
      have ht := ih (i+1) b (by omega) hxs hx (blocked_skip hb back)
      unfold stepRows
      simp only [hs, ↓reduceIte]
      constructor
      · exact ⟨encoded_shift_no_birth hw.1 back, ht.1⟩
      · intro ok a hal har
        by_cases he : a=i
        · subst a; omega
        · exact ht.2 ok a (by omega) (by simp only [List.length_cons] at har; omega)
    | false =>
      let d := firstZero 64 (s ||| b)
      have ed := no_birth_choice C h i j s b hi hj (by simp only [List.length_cons] at hsize; omega) hw.1 hb hs
      have hback : j ≤ C i j := by
        apply Classical.byContradiction
        intro hh
        have e := (no_pending_iff C h i j s hw.1).2 (by omega)
        simp [hs] at e
      have heq : C i j = j+d := by simp only [d]; omega
      have ht := ih (i+1) (b ||| (1 <<< d)) (by omega) hxs hx (blocked_add hb heq)
      unfold stepRows
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact ⟨encoded_shift_birth hw.1 heq, ht.1⟩
      · intro ok a hal har
        change (decide (d≤rad) && (stepRows rad xs (b ||| (1<<<d))).2) = true at ok
        have g := Bool.and_eq_true_iff.1 ok
        by_cases he : a=i
        · have gd := of_decide_eq_true g.1
          subst a; omega
        · exact ht.2 g.2 a (by omega) (by simp only [List.length_cons] at har; omega)

end WiderTripodBand

#print axioms WiderTripodBand.stepRows_sound

namespace WiderTripodBand

theorem length_stepRows (rad : Nat) (w : List Nat) (b : Nat) :
    (stepRows rad w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons z zs ih =>
    unfold stepRows
    split <;> simp only [List.length_cons, ih]

theorem initBlocked {C : Nat → Nat → Nat} (rule : Rules C) (j : Nat) (hj : 0 < j) :
    Blocked C 1 j (if j=2 then 0 else 1) := by
  have hh := (rule.boundary j).1
  intro d
  have e0 : j ≠ 0 := by omega
  by_cases e : j=2
  · subst j
    change (0 : Nat).testBit d = true ↔ _
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨a,ha,he⟩
    have aa : a=0 := by omega
    subst a
    simp [swapTwo] at hh
    omega
  · rw [if_neg e]
    rw [show (1:Nat) = 2^0 by decide, Nat.testBit_two_pow, decide_eq_true_eq]
    simp [swapTwo,e0,e] at hh
    constructor
    · intro hd
      exact ⟨0,by omega,by omega⟩
    · rintro ⟨a,ha,he⟩
      have ea : a=0 := by omega
      subst a
      omega

theorem length_step (rad j : Nat) (w : List Nat) :
    (step rad j w).1.length = w.length := length_stepRows rad w _

theorem step_sound {C : Nat → Nat → Nat} (rule : Rules C)
    (rad j : Nat) (w : List Nat) (hj : 0 < j) (hl : w.length+1 ≤ 64)
    (hw : Encodes C j 1 w) :
    Encodes C (j+1) 1 (step rad j w).1 ∧
      ((step rad j w).2 = true → ∀ a < w.length+1, C a j ≤ j+rad) := by
  have z := stepRows_sound rule rad w 1 j _ (by omega) hj (by omega) hw (initBlocked rule j hj)
  refine ⟨z.1,fun hb a ha => ?_⟩
  by_cases h0 : a=0
  · subst a
    rw [(rule.boundary j).1]
    have h1 : j≠0 := by omega
    unfold swapTwo
    split
    · omega
    · split <;> omega
  · exact z.2 hb a (by omega) (by omega)

theorem encode_initialOne {C : Nat → Nat → Nat} (rule : Rules C) (i : Nat) (hi : 0 < i) :
    Encoded C i 1 (if i=2 then 0 else 2^(i-1)) := by
  intro d
  have h0 : i≠0 := by omega
  have hh := (rule.boundary i).2
  simp only [swapTwo, if_neg h0] at hh
  by_cases e : i=2
  · subst i
    change (0 : Nat).testBit d = true ↔ _
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨b,hb,he⟩
    have eb : b=0 := by omega
    subst b
    simp at hh
    omega
  · rw [if_neg e, Nat.testBit_two_pow, decide_eq_true_eq]
    rw [if_neg e] at hh
    constructor
    · intro hd
      exact ⟨0,by omega,by omega⟩
    · rintro ⟨b,hb,he⟩
      have eb : b=0 := by omega
      subst b
      omega

theorem encode_range' {C : Nat → Nat → Nat} (rule : Rules C) (i n : Nat) (hi : 0 < i) :
    Encodes C 1 i ((List.range' i n).map fun a => if a=2 then 0 else 2^(a-1)) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [List.range'_succ, List.map_cons]
    exact ⟨encode_initialOne rule i hi, ih (i+1) (by omega)⟩

theorem encode_genesis {C : Nat → Nat → Nat} (rule : Rules C) (n : Nat) :
    Encodes C 1 1 (genesis n) := by
  have h := encode_range' rule 1 n (by omega)
  rw [List.range'_eq_map_range, List.map_map] at h
  unfold genesis
  have eql : List.map ((fun a => if a = 2 then 0 else 2^(a-1)) ∘ fun x => 1+x) (List.range n) =
      List.map (fun x => if x=1 then 0 else 2^x) (List.range n) := by
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp_apply, show 1+a=2 ↔ a=1 by omega, show 1+a-1=a by omega]
  rw [eql] at h
  exact h

theorem length_advance (rad n j : Nat) (w : List Nat) :
    (advance rad n j w).length = w.length := by
  induction n generalizing j w with
  | zero => rfl
  | succ n ih =>
    rw [advance, ih, length_step]

theorem advance_sound {C : Nat → Nat → Nat} (rule : Rules C) (rad n j : Nat)
    (w : List Nat) (hj : 0 < j) (hl : w.length+1 ≤ 64) (h : Encodes C j 1 w) :
    Encodes C (j+n) 1 (advance rad n j w) := by
  induction n generalizing j w with
  | zero => simpa [advance] using h
  | succ n ih =>
    rw [advance, show j+(n+1)=j+1+n by omega]
    have hn := (step_sound rule rad j w hj hl h).1
    exact ih _ _ (by omega) (by rwa [length_step]) hn

theorem good_sound {C : Nat → Nat → Nat} (rule : Rules C) (rad n j : Nat)
    (w : List Nat) (hj : 0 < j) (hl : w.length+1 ≤ 64) (h : Encodes C j 1 w)
    (ok : good rad n j w = true) :
    ∀ x, j ≤ x → x < j+n → ∀ a < w.length+1, C a x ≤ x+rad := by
  induction n generalizing j w with
  | zero => intro x h₁ h₂; omega
  | succ n ih =>
    rw [good] at ok
    have g := Bool.and_eq_true_iff.1 ok
    have z := step_sound rule rad j w hj hl h
    intro x hjx hxn a ha
    by_cases he : x=j
    · subst x; exact z.2 g.1 a ha
    · have len : (step rad j w).1.length+1 ≤ 64 := by rwa [length_step]
      exact ih _ _ (by omega) len z.1 g.2 x (by omega) (by omega) a (by rwa [length_step])

theorem finite_from_genesis {C : Nat → Nat → Nat} (rule : Rules C)
    (r n p q : Nat) (cap : n+1 ≤ 64)
    (proof : good r q (p+1) (advance r p 1 (genesis n)) = true) :
    ∀ x, p+1 ≤ x → x < p+1+q → ∀ a < n+1, C a x ≤ x+r := by
  have lens : (genesis n).length = n := by simp [genesis]
  have lens' : (genesis n).length+1 ≤ 64 := by rwa [lens]
  have enc := advance_sound rule r p 1 (genesis n) (by decide) lens' (encode_genesis rule n)
  rw [Nat.add_comm 1 p] at enc
  have len := length_advance r p 1 (genesis n)
  have bound : (advance r p 1 (genesis n)).length+1 ≤ 64 := by rwa [len,lens]
  have npos : 0 < p+1 := by omega
  have h := good_sound rule r q (p+1) (advance r p 1 (genesis n)) npos bound enc proof
  rw [len,lens] at h
  exact h

theorem k4_clean_of_certificate {C : Nat → Nat → Nat} (rule : Rules C)
    (proof : good 15 45 6252 (advance 15 6251 1 (genesis 30)) = true) :
    ∀ x, 6252 ≤ x → x < 6297 → ∀ a < 31, C a x ≤ x+15 :=
  finite_from_genesis rule 15 30 6251 45 (by decide) proof

end WiderTripodBand

#print axioms WiderTripodBand.finite_from_genesis
#print axioms WiderTripodBand.k4_clean_of_certificate

namespace WiderTripodBand

theorem column_injective {C : Nat → Nat → Nat} (rule : Rules C)
    (j a b : Nat) (h : C a j = C b j) : a=b := by
  by_cases eq : a=b
  · exact eq
  · by_cases ab : a<b
    · exact False.elim (rule.col b a j ab h)
    · exact False.elim (rule.col a b j (by omega) h.symm)

theorem upper_everywhere {C : Nat → Nat → Nat} (rule : Rules C) (a j : Nat) :
    C a j ≤ j+max 2 a := by
  by_cases ha : a=0
  · subst a
    rw [(rule.boundary j).1]
    unfold swapTwo
    split <;> first | omega | split <;> omega
  · by_cases hj : j=0
    · subst j
      rw [(rule.boundary a).2]
      unfold swapTwo
      split <;> first | omega | split <;> omega
    · have u := rule.upper a j (by omega) (by omega)
      omega

theorem clean_then_forward {C : Nat → Nat → Nat} (rule : Rules C)
    (d H s : Nat) (hd : 3 ≤ d) (hH : 0 < H) (hHd : H < d)
    (hdegree : d ≤ 2*H+1) (hs : H ≤ s)
    (hstrip : ∀ x, s ≤ x → x < s+(d-1+H) → ∀ a<d, C a x ≤ x+H) :
    ∀ x, s ≤ x → ∀ a<d, C a x ≤ x+H := by
  exact TripodCleanStrip.center_two_clean_strip C d H (d-1) hH hHd hdegree
    rule.boundary (fun x a b _ _ e => column_injective rule x a b e)
    (fun a _ x => rule.pair a x)
    (fun a had x => by have w := upper_everywhere rule a x; omega)
    rule.lower hs hstrip

theorem band_then_period {C : Nat → Nat → Nat} (rule : Rules C)
    (d m s : Nat) (hd : 3 ≤ d) (hdm : d+1 = 2*m)
    (band : ∀ x, s ≤ x → ∀ a<d, C a x < x+m) :
    ∃ J, ∀ j, J ≤ j → C d (j+2*m) = C d j + 2*m := by
  let N := s+d+m+1
  have low (x a : Nat) (hx : N ≤ x) (ha : a<d) : x < C a x+m := by
    have rect := upper_everywhere rule a (C a x)
    rw [rule.pair] at rect
    have hs : s ≤ C a x := by unfold N at hx; omega
    have w := band (C a x) hs a ha
    rwa [rule.pair] at w
  let X := N+d+2
  let J := min X (C d X)
  have hJ : N ≤ J := by
    have v := upper_everywhere rule d (C d X)
    rw [rule.pair] at v
    dsimp [J,X] at *
    omega
  have haJ : J ≤ C d J := by
    by_cases h : X ≤ C d X
    · simpa only [J, Nat.min_eq_left h] using h
    · have u : C d X ≤ X := by omega
      simp only [J, Nat.min_eq_right u, rule.pair]
      exact u
  have loRow (x : Nat) (hx : J ≤ x) : x ≤ C d x + m := by
    induction x using Nat.strongRecOn with
    | ind u ih =>
      by_cases eq : u=J
      · subst u
        have e := haJ
        omega
      · let prev := u-1
        have l := ih prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
        apply Classical.byContradiction
        intro hu
        have clash : C d u < C d prev := by
          have hneq : C d u ≠ C d prev := by
            intro e
            have z := congrArg (C d) e
            rw [rule.pair,rule.pair] at z
            dsimp [prev] at z
            unfold N at hJ
            omega
          dsimp [prev] at *
          omega
        have hp : 0 < prev := by dsimp [prev]; unfold N at hJ; omega
        rcases rule.lower d prev (C d u) (by omega) hp clash with z|z
        · obtain ⟨a,ha,hv⟩ := z
          have o := low prev a (by dsimp [prev]; omega) ha
          rw [hv] at o
          dsimp [prev] at *
          omega
        · obtain ⟨b,hb,hv⟩ := z
          have e := congrArg (C d) hv
          rw [rule.pair,rule.pair] at e
          dsimp [prev] at *
          omega
  have edge (x : Nat) (hx : J ≤ x) : C d x + m = x ∨ C d x = x+m := by
    have hlo := loRow x hx
    have hhi : C d x ≤ x+m := by
      apply Classical.byContradiction
      intro h
      have q := loRow (C d x) (by omega)
      rw [rule.pair] at q
      omega
    apply Classical.byContradiction
    intro h
    have ld : x < C d x + m := by omega
    have ud : C d x < x+m := by omega
    let A := (List.range (d+1)).map fun a => C a x
    let B := List.range' (x-m+1) (2*m-1)
    have hA : A.Nodup := by
      change ((List.range (d+1)).map (fun a => C a x)).Pairwise (fun a b => a≠b)
      exact List.pairwise_map.2 (List.Pairwise.imp_of_mem
        (fun _ _ hn eq => hn (column_injective rule x _ _ eq)) List.nodup_range)
    have sub : A ⊆ B := by
      intro v hv
      obtain ⟨a,ha,hr⟩ := List.mem_map.1 hv
      have ha' := List.mem_range.1 ha
      rw [← hr]
      apply List.mem_range'_1.2
      have hm : m ≤ x := by unfold N at hJ; omega
      by_cases ed : a=d
      · subst a; omega
      · have q := low x a (by omega) (by omega)
        have w := band x (by unfold N at hJ; omega) a (by omega)
        omega
    have count := hA.length_le_of_subset sub
    simp only [A,B,List.length_map,List.length_range,List.length_range'] at count
    omega
  refine ⟨J,fun j hj => ?_⟩
  have a := edge j hj
  have b := edge (j+m) (by omega)
  have c := edge (j+2*m) (by omega)
  rcases b with b|b
  · have hv : C d (j+m) = j := by omega
    have e := rule.pair d (j+m)
    rw [hv] at e
    have ned : C d (j+2*m) ≠ j+m := by
      intro h
      have p := rule.pair d (j+2*m)
      rw [h,hv] at p
      omega
    omega
  · have hv : C d (j+m) = j+2*m := by omega
    have e := rule.pair d (j+m)
    rw [hv] at e
    have ned : C d j ≠ j+m := by
      intro h
      have p := rule.pair d j
      rw [h,hv] at p
      omega
    omega

theorem period_from_clean {C : Nat → Nat → Nat} (rule : Rules C)
    (d m s : Nat) (hd : 3 ≤ d) (hdm : d+1 = 2*m) (hs : m-1 ≤ s)
    (strip : ∀ x, s ≤ x → x < s+(d-1+(m-1)) → ∀ a<d, C a x ≤ x+(m-1)) :
    ∃ J, ∀ j, J≤j → C d (j+2*m) = C d j+2*m := by
  apply band_then_period rule d m s hd hdm
  have fw := clean_then_forward rule d (m-1) s hd (by omega) (by omega) (by omega) hs strip
  intro x hx a ha
  have b := fw x hx a ha
  omega

end WiderTripodBand

#print axioms WiderTripodBand.clean_then_forward
#print axioms WiderTripodBand.band_then_period
#print axioms WiderTripodBand.period_from_clean

namespace WiderTripodBand

def Legal (C : Nat → Nat → Nat) (i j v : Nat) : Prop :=
  (∀ a<i, C a j ≠ v) ∧ (∀ b<j, C i b ≠ v)

/-- Portable expansion of the exact registered IsLeast condition. -/
def LiteralArray (C : Nat → Nat → Nat) : Prop :=
  (∀ i, C 0 i = swapTwo i ∧ C i 0 = swapTwo i) ∧
    ∀ i j, 0<i → 0<j → Legal C i j (C i j) ∧
      ∀ v, Legal C i j v → C i j ≤ v

theorem literal_column {C : Nat → Nat → Nat} (h : LiteralArray C)
    (i a j : Nat) (ha : a<i) : C a j ≠ C i j := by
  by_cases hj : j=0
  · subst j
    rw [(h.1 a).2, (h.1 i).2]
    intro e
    have p := congrArg TripodCleanStrip.swapTwo e
    change TripodCleanStrip.swapTwo (TripodCleanStrip.swapTwo a) =
      TripodCleanStrip.swapTwo (TripodCleanStrip.swapTwo i) at p
    rw [TripodCleanStrip.swap_two_invol, TripodCleanStrip.swap_two_invol] at p
    omega
  · exact (h.2 i j (by omega) (by omega)).1.1 a ha

theorem literal_pair {C : Nat → Nat → Nat} (h : LiteralArray C) :
    ∀ i x, C i (C i x) = x := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i prior =>
    by_cases hi : i=0
    · subst i
      intro x
      rw [(h.1 x).1, (h.1 _).1]
      exact TripodCleanStrip.swap_two_invol x
    have ip : 0<i := by omega
    have inj : ∀ u v, C i u = C i v → u=v := by
      intro u v he
      by_cases e : u=v
      · exact e
      · by_cases q : u<v
        · exact False.elim ((h.2 i v ip (by omega)).1.2 u q he)
        · exact False.elim ((h.2 i u ip (by omega)).1.2 v (by omega) he.symm)
    have back : ∀ n x y, x+y=n → C i x=y → C i y=x := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n smaller =>
        intro x y he hy
        have le : C i y ≤ x := by
          by_cases e0 : y=0
          · rw [e0] at hy ⊢
            apply Classical.byContradiction
            intro hc
            have xpos : 0<x := by
              by_cases x0 : x=0
              · have h := hy
                rw [x0] at h
                omega
              · omega
            let a := swapTwo x
            have hsw : a≤x := TripodCleanStrip.swap_two_le_of_positive x xpos
            have hsi : swapTwo i≤i := TripodCleanStrip.swap_two_le_of_positive i ip
            have eq := (h.1 i).2
            have ha : a<i := by omega
            have h0 : C a 0=x := (h.1 a).2.trans (TripodCleanStrip.swap_two_invol x)
            have z := prior a ha 0
            rw [h0] at z
            exact literal_column h i a x ha (z.trans hy.symm)
          · apply (h.2 i y ip (by omega)).2
            constructor
            · intro a ha co
              have z := prior a ha y
              rw [co] at z
              exact literal_column h i a x ha (z.trans hy.symm)
            · intro b hb co
              have z := smaller (b+x) (by omega) b x rfl co
              omega
        by_cases eq : C i y=x
        · exact eq
        · have hsmall := smaller (y+C i y) (by omega) y (C i y) rfl rfl
          exact False.elim (eq (inj _ _ (hsmall.trans hy.symm)))
    intro x
    exact back (x+C i x) x (C i x) rfl rfl

theorem literal_smaller {C : Nat → Nat → Nat} (h : LiteralArray C)
    (i j z : Nat) (hi : 0<i) (hj : 0<j) (hsmall : z<C i j) :
    (∃ a, a<i ∧ C a j=z) ∨ (∃ b, b<j ∧ C i b=z) := by
  apply Classical.byContradiction
  intro hh
  have leg : Legal C i j z :=
    ⟨fun a ha e => hh (Or.inl ⟨a,ha,e⟩),fun b hb e => hh (Or.inr ⟨b,hb,e⟩)⟩
  have le := (h.2 i j hi hj).2 z leg
  omega

theorem literal_upper {C : Nat → Nat → Nat} (h : LiteralArray C)
    (i j : Nat) (hi : 0<i) (hj : 0<j) : C i j ≤ j+i := by
  apply Classical.byContradiction
  intro hh
  let A := (List.range i).map (fun a => C a j)
  let B := (List.range j).map (fun b => C i b)
  have sub : List.range (j+i+1) ⊆ A++B := by
    intro v hv
    have q := List.mem_range.1 hv
    rcases literal_smaller h i j v hi hj (by omega) with ⟨a,ha,e⟩ | ⟨b,hb,e⟩
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨a,List.mem_range.2 ha,e⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨b,List.mem_range.2 hb,e⟩))
  have len := List.nodup_range.length_le_of_subset sub
  simp only [A,B,List.length_append,List.length_map,List.length_range] at len
  omega

theorem literal_rules {C : Nat → Nat → Nat} (h : LiteralArray C) : Rules C :=
  ⟨h.1,literal_pair h,literal_column h,literal_smaller h,literal_upper h⟩

theorem finite_period_from_strips {C : Nat → Nat → Nat} (h : LiteralArray C)
    (k s : Nat) (hk : 0<k) (hs : 4*k-1≤s)
    (hstrip : ∀ x, s≤x → x<s+(12*k-3) → ∀ a<8*k-1, C a x≤x+(4*k-1)) :
    ∃ J, ∀ j, J≤j → C (8*k-1) (j+8*k) = C (8*k-1) j+8*k := by
  have hm : 2*(4*k)=8*k := by omega
  have len : 8*k-1-1+(4*k-1)=12*k-3 := by omega
  have hc := period_from_clean (literal_rules h) (8*k-1) (4*k) s (by omega) (by omega) hs (by rwa [len])
  rwa [hm] at hc

theorem k4_period_of_certificate {C : Nat → Nat → Nat} (h : LiteralArray C)
    (proof : good 15 45 6252 (advance 15 6251 1 (genesis 30)) = true) :
    ∃ J, ∀ j, J≤j → C 31 (j+32) = C 31 j+32 :=
  finite_period_from_strips h 4 6252 (by decide) (by decide)
    (k4_clean_of_certificate (literal_rules h) proof)

end WiderTripodBand

#print axioms WiderTripodBand.literal_rules
#print axioms WiderTripodBand.finite_period_from_strips
#print axioms WiderTripodBand.k4_period_of_certificate

namespace WiderTripodBand
theorem choose_firstFreeFuel (C : Nat → Nat → Nat) (h : Rules C)
    (fuel i j w b : Nat) (hi : 0 < i) (hj : 0 < j) (hil : i < fuel)
    (hw : Encoded C i j w) (hb : Blocked C i j b) (h0 : w.testBit 0 = false) :
    firstZero fuel (w ||| b) = C i j-j := by
  let d := C i j - j
  have le : j ≤ C i j := by
    apply Classical.byContradiction
    intro hh
    have e := (no_pending_iff C h i j w hw).2 (by omega)
    simp [h0] at e
  have hd : j+d=C i j := by dsimp [d]; omega
  have dl : d<fuel := by have u := h.upper i j hi hj; dsimp [d]; omega
  have hw0 : w.testBit d = false := by
    cases e : w.testBit d
    · rfl
    · exfalso
      obtain ⟨v,hv,he⟩ := (hw d).1 e
      rw [hd] at he
      have g := congrArg (C i) he
      rw [h.pair i v, h.pair i j] at g
      omega
  have hb0 : b.testBit d = false := by
    cases e : b.testBit d
    · rfl
    · exfalso
      obtain ⟨a,ha,he⟩ := (hb d).1 e
      rw [hd] at he
      exact h.col i a j ha he
  have hf : (w ||| b).testBit d = false := by simp [hw0, hb0]
  obtain ⟨_, hzero, hmin⟩ := firstZero_spec fuel (w ||| b) ⟨d,dl,hf⟩
  have hs : ∀ t<d, (w ||| b).testBit t = true := by
    intro t htd
    rcases h.lower i j (j+t) hi hj (by omega) with q|q
    · have e := (hb t).2 q
      simp [e]
    · have e := (hw t).2 q
      simp [e]
  have nlt : ¬ firstZero fuel (w ||| b) < d := by
    intro hlt
    have e := hs _ hlt
    rw [hzero] at e
    cases e
  have ngt : ¬ d < firstZero fuel (w ||| b) := by
    intro hlt
    have e := hmin _ hlt
    rw [hf] at e
    cases e
  omega

def stepRowsFuel (fuel h : Nat) : List Nat → Nat → List Nat × Bool
  | [], _ => ([], true)
  | w::ws, block =>
    if w.testBit 0 then
      let (tail, ok) := stepRowsFuel fuel h ws block
      (w >>> 1 :: tail, ok)
    else
      let d := firstZero fuel (w ||| block)
      let b := 1 <<< d
      let (tail, ok) := stepRowsFuel fuel h ws (block ||| b)
      ((w ||| b) >>> 1 :: tail, decide (d ≤ h) && ok)

theorem stepRowsFuel_sound {C : Nat → Nat → Nat} (h : Rules C)
    (fuel rad : Nat) (w : List Nat) (i j b : Nat) (hi : 0 < i) (hj : 0 < j)
    (hsize : i+w.length ≤ fuel) (hw : Encodes C j i w) (hb : Blocked C i j b) :
    Encodes C (j+1) i (stepRowsFuel fuel rad w b).1 ∧
      ((stepRowsFuel fuel rad w b).2 = true → ∀ a, i ≤ a → a < i+w.length → C a j ≤ j+rad) := by
  induction w generalizing i b with
  | nil =>
    exact ⟨True.intro, fun _ a hal har => by simp at har; omega⟩
  | cons s xs ih =>
    have hx := hw.2
    have hxs : i+1+xs.length ≤ fuel := by simp only [List.length_cons] at hsize; omega
    cases hs : s.testBit 0 with
    | true =>
      have back := (no_pending_iff C h i j s hw.1).1 hs
      have ht := ih (i+1) b (by omega) hxs hx (blocked_skip hb back)
      unfold stepRowsFuel
      simp only [hs, ↓reduceIte]
      constructor
      · exact ⟨encoded_shift_no_birth hw.1 back, ht.1⟩
      · intro ok a hal har
        by_cases he : a=i
        · subst a; omega
        · exact ht.2 ok a (by omega) (by simp only [List.length_cons] at har; omega)
    | false =>
      let d := firstZero fuel (s ||| b)
      have ed := choose_firstFreeFuel C h fuel i j s b hi hj (by simp only [List.length_cons] at hsize; omega) hw.1 hb hs
      have hback : j ≤ C i j := by
        apply Classical.byContradiction
        intro hh
        have e := (no_pending_iff C h i j s hw.1).2 (by omega)
        simp [hs] at e
      have heq : C i j = j+d := by simp only [d]; omega
      have ht := ih (i+1) (b ||| (1 <<< d)) (by omega) hxs hx (blocked_add hb heq)
      unfold stepRowsFuel
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact ⟨encoded_shift_birth hw.1 heq, ht.1⟩
      · intro ok a hal har
        change (decide (d≤rad) && (stepRowsFuel fuel rad xs (b ||| (1<<<d))).2) = true at ok
        have g := Bool.and_eq_true_iff.1 ok
        by_cases he : a=i
        · have gd := of_decide_eq_true g.1
          subst a; omega
        · exact ht.2 g.2 a (by omega) (by simp only [List.length_cons] at har; omega)

/-- Complete count of the occupied diagonal band, in the exact same color
prefix used by the reduced matching process. -/
theorem blocked_of_band {C : Nat → Nat → Nat} (rule : Rules C)
    (d m s j : Nat) (hd : 3≤d) (hm : d+1=2*m) (hj : s+(d-1)≤j) (hjm : m≤j)
    (band : ∀ x, s≤x → ∀ a<d, C a x<x+m) :
    Blocked C d j ((1<<<m)-1) := by
  let A := (List.range d).map fun a => C a j
  let B := List.range' (j-(m-1)) d
  have an : A.Nodup := by
    change ((List.range d).map (fun a => C a j)).Pairwise (fun a b => a≠b)
    exact List.pairwise_map.2 (List.Pairwise.imp_of_mem
      (fun _ _ hn eq => hn (column_injective rule j _ _ eq)) List.nodup_range)
  have lr (a : Nat) (ha : a<d) : j < C a j+m ∧ C a j<j+m := by
    have b := upper_everywhere rule a (C a j)
    rw [rule.pair] at b
    have low := band (C a j) (by omega) a ha
    rw [rule.pair] at low
    exact ⟨low, band j (by omega) a ha⟩
  have incl : A ⊆ B := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hy
    have b := lr a (List.mem_range.1 ha)
    exact List.mem_range'_1.2 ⟨by omega,by omega⟩
  intro t
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor
  · intro ht
    have near : j+t ∈ B := List.mem_range'_1.2 ⟨by omega,by omega⟩
    apply Classical.byContradiction
    intro miss
    have outside : j+t ∉ A := by
      intro e
      obtain ⟨a,ha,he⟩ := List.mem_map.1 e
      exact miss ⟨a,List.mem_range.1 ha,he⟩
    have inB : ((j+t)::A) ⊆ B := by
      intro y hy
      rcases List.mem_cons.1 hy with eq|mem
      · simpa only [eq] using near
      · exact incl mem
    have hnd : ((j+t)::A).Nodup := List.nodup_cons.2 ⟨outside,an⟩
    have np := hnd.length_le_of_subset inB
    simp only [A,B,List.length_cons,List.length_map,List.length_range,List.length_range'] at np
    omega
  · rintro ⟨a,ha,he⟩
    have b := (lr a ha).2
    omega

theorem projected_transition {C : Nat → Nat → Nat} (rule : Rules C)
    (d m s j h fuel : Nat) (ws : List Nat)
    (hd : 3 ≤ d) (hm : d+1=2*m) (hj : s+(d-1)≤j) (hjm : m≤j)
    (cut : d+ws.length≤fuel) (encoded : Encodes C j d ws)
    (band : ∀ x, s≤x → ∀ a<d, C a x<x+m) :
    Encodes C (j+1) d (stepRowsFuel fuel h ws ((1<<<m)-1)).1 ∧
      ((stepRowsFuel fuel h ws ((1<<<m)-1)).2=true →
        ∀ a, d≤a → a<d+ws.length → C a j≤j+h) :=
  stepRowsFuel_sound rule fuel h ws d j _ (by omega) (by omega) cut encoded
    (blocked_of_band rule d m s j hd hm hj hjm band)

end WiderTripodBand

#print axioms WiderTripodBand.stepRowsFuel_sound
#print axioms WiderTripodBand.blocked_of_band
#print axioms WiderTripodBand.projected_transition

namespace WiderTripodBand

def projectedOne (fuel rad m : Nat) (ws : List Nat) : List Nat × Bool :=
  stepRowsFuel fuel rad ws ((1<<<m)-1)

def projectedEnd (fuel rad m : Nat) : Nat → List Nat → List Nat
  | 0,w => w
  | n+1,w => projectedEnd fuel rad m n (projectedOne fuel rad m w).1

def projectedAllGood (fuel rad m : Nat) : Nat → List Nat → Bool
  | 0,_ => true
  | n+1, w =>
    (projectedOne fuel rad m w).2 &&
    projectedAllGood fuel rad m n (projectedOne fuel rad m w).1

theorem length_fuel (fuel rad b : Nat) (w : List Nat) :
    (stepRowsFuel fuel rad w b).1.length = w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons x xs ih =>
    unfold stepRowsFuel
    split <;> simp only [List.length_cons, ih]

theorem projected_trace_sound {C : Nat → Nat → Nat} (rule : Rules C)
    (d m s j rad fuel n : Nat) (ws : List Nat)
    (hd : 3≤d) (hm : d+1=2*m) (hj : s+(d-1)≤j) (hjm : m≤j)
    (hwide : m-1≤rad) (cut : d+ws.length≤fuel) (encoded : Encodes C j d ws)
    (band : ∀ x, s≤x → ∀ a<d, C a x<x+m)
    (clean : projectedAllGood fuel rad m n ws = true) :
    Encodes C (j+n) d (projectedEnd fuel rad m n ws) ∧
      ∀ x, j≤x → x<j+n → ∀ a<d+ws.length, C a x≤x+rad := by
  induction n generalizing j ws with
  | zero =>
    constructor
    · simpa [projectedEnd] using encoded
    · intro x hx hlt
      omega
  | succ n ih =>
    rw [projectedAllGood] at clean
    have hclean := Bool.and_eq_true_iff.1 clean
    have P := projected_transition rule d m s j rad fuel ws hd hm hj hjm cut encoded band
    have le : (projectedOne fuel rad m ws).1.length=ws.length := length_fuel fuel rad _ ws
    have T := ih (j+1) (projectedOne fuel rad m ws).1
      (by omega) (by omega) (by rwa [le]) P.1 hclean.2
    constructor
    · rw [projectedEnd, show j+(n+1)=j+1+n by omega]
      exact T.1
    · intro x hxa hxb a ha
      by_cases hx : x=j
      · subst x
        by_cases hl : a<d
        · have v := band j (by omega) a hl
          omega
        · exact P.2 hclean.1 a (by omega) ha
      · exact T.2 x (by omega) (by omega) a (by rwa [le])

end WiderTripodBand

#print axioms WiderTripodBand.projected_trace_sound
