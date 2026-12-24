import Init

/- Queue #86, OEIS A384193. This is an independently stated edge-strip theorem,
not the official central-slice conjecture. See PROOF.md for scope and credit. -/

namespace A384193Edge

def one (a b c : Bool) : Bool :=
  decide (a.toNat + b.toNat + c.toNat = 1)

-- false denotes x+y+z=0, true denotes x+y+z=1, so z is implicit.
def live : Nat → Bool → Int → Int → Bool
  | 0, false, x, y => decide (x = 0 ∧ y = 0)
  | 0, true, _, _ => false
  | t+1, false, x, y =>
      live t false x y ^^ one (live t true (x+1) y)
        (live t true x (y+1)) (live t true x y)
  | t+1, true, x, y =>
      live t true x y ^^ one (live t false (x-1) y)
        (live t false x (y-1)) (live t false x y)

theorem phase (n : Nat) :
    (∀ x y, live (2*n) true x y = false) ∧
    (∀ x y, live (2*n+1) false x y = live (2*n) false x y) ∧
    (∀ x y, live (2*n+1) true x y =
      one (live (2*n) false (x-1) y) (live (2*n) false x (y-1)) (live (2*n) false x y)) := by
  have vanish (r : Nat) (hr : ∀ x y, live (2*r) true x y = false) :
      (∀ x y, live (2*r+1) false x y = live (2*r) false x y) ∧
      (∀ x y, live (2*r+1) true x y =
        one (live (2*r) false (x-1) y) (live (2*r) false x (y-1)) (live (2*r) false x y)) := by
    constructor <;> intro x y <;> simp [live, hr, one]
  induction n with
  | zero => exact ⟨fun _ _ => rfl, vanish 0 (fun _ _ => rfl)⟩
  | succ n ih =>
    have h : ∀ x y, live (2*(n+1)) true x y = false := by
      intro x y
      rw [show 2*(n+1) = (2*n+1)+1 by omega, live, ih.2.1, ih.2.1, ih.2.1, ih.2.2]
      simp
    exact ⟨h, vanish (n+1) h⟩

def C (n : Nat) (i j : Int) : Bool :=
  live (2*n) false ((n:Int)-j) (i-(n:Int))

def update (a b c d e f g : Bool) : Bool :=
  a ^^ one (one a b c) (one a d e) (one a f g)

theorem one_swap (a b c : Bool) :
    one a b c = one b a c := by cases a <;> cases b <;> cases c <;> decide

theorem one_rev (a b c : Bool) :
    one a b c = one c b a := by cases a <;> cases b <;> cases c <;> decide

theorem Cstep (n : Nat) (i j : Int) : C (n+1) i j =
    update (C n (i-1) (j-1)) (C n (i-2) (j-2)) (C n (i-1) (j-2))
      (C n i j) (C n i (j-1)) (C n (i-1) j) (C n (i-2) (j-1)) := by
  have h := phase n
  unfold C update
  rw [show 2*(n+1) = (2*n+1)+1 by omega, live, h.2.1, h.2.2, h.2.2, h.2.2]
  have x0 : ((↑(n+1):Int)-j) = n-(j-1) := by omega
  have y0 : i-(↑(n+1):Int) = (i-1)-n := by omega
  have x1 : ((↑(n+1):Int)-j)+1 = n-(j-2) := by omega
  have xm : ((↑(n+1):Int)-j)-1 = n-j := by omega
  have y1 : i-(↑(n+1):Int)+1 = i-n := by omega
  have ym : i-(↑(n+1):Int)-1 = (i-2)-n := by omega
  have xp : n - (j-2)-1 = n-(j-1) := by omega
  have yp : i-n-1 = (i-1)-n := by omega
  have yq : (i-1)-↑n-1 = (i-2)-↑n := by omega
  rw [x1, y1, xm, x0, y0, xp, yp, yq]
  congr 1
  generalize live (2*n) false (n-(j-1)) ((i-1)-n) = a
  generalize live (2*n) false (n-(j-2)) ((i-2)-n) = b
  generalize live (2*n) false (n-(j-2)) ((i-1)-n) = c
  generalize live (2*n) false (n-j) (i-n) = d
  generalize live (2*n) false (n-(j-1)) (i-n) = e
  generalize live (2*n) false (n-j) ((i-1)-n) = f
  generalize live (2*n) false (n-(j-1)) ((i-2)-n) = g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem Czero (n : Nat) (i j : Int) (h : i < 0 ∨ j < 0) : C n i j = false := by
  induction n generalizing i j with
  | zero =>
    change decide (0-j = 0 ∧ i-0 = 0) = false
    have hn : ¬ (0-j = 0 ∧ i-0 = 0) := by omega
    simpa only [decide_eq_false_iff_not] using hn
  | succ n ih =>
    rw [Cstep, ih (i-1) (j-1) (by omega), ih (i-2) (j-2) (by omega),
      ih (i-1) (j-2) (by omega), ih i j h, ih i (j-1) (by omega),
      ih (i-1) j (by omega), ih (i-2) (j-1) (by omega)]
    decide

def pascal : Nat → Int → Bool
  | 0, k => decide (k = 0)
  | n+1, k => pascal n k ^^ pascal n (k-1)

theorem south (n : Nat) (i : Int) : C n i 0 = pascal n i := by
  induction n generalizing i with
  | zero => simp [C, live, pascal]
  | succ n ih =>
    rw [Cstep, Czero n _ _ (by omega), Czero n _ _ (by omega), Czero n _ _ (by omega),
      Czero n i (0-1) (by omega), Czero n (i-2) (0-1) (by omega), ih, ih, pascal]
    generalize pascal n i = v
    generalize pascal n (i-1) = w
    cases v <;> cases w <;> decide

theorem west (n : Nat) (j : Int) : C n 0 j = pascal n j := by
  induction n generalizing j with
  | zero => simp [C, live, pascal]
  | succ n ih =>
    rw [Cstep, Czero n _ _ (by omega), Czero n _ _ (by omega), Czero n _ _ (by omega),
      Czero n (0-1) j (by omega), Czero n (0-2) (j-1) (by omega), ih, ih, pascal]
    generalize pascal n j = v
    generalize pascal n (j-1) = w
    cases v <;> cases w <;> decide

theorem pdoub (n : Nat) :
    (∀ k : Int, pascal (2*n) (2*k) = pascal n k) ∧
    (∀ k : Int, pascal (2*n) (2*k+1) = false) := by
  induction n with
  | zero =>
    constructor
    · intro k
      have hk : 2*k=0 ↔ k=0 := by omega
      simp [pascal, hk]
    · intro k
      simp [pascal, show 2*k+1≠0 by omega]
  | succ n ih =>
    have hn : 2*(n+1) = (2*n+1)+1 := by omega
    constructor <;> intro k <;> rw [hn, pascal, pascal, pascal]
    · rw [show (2*k)-1 = 2*(k-1)+1 by omega,
          show (2*(k-1)+1)-1 = 2*(k-1) by omega, ih.1, ih.1, ih.2, pascal]
      simp
    · rw [show 2*k+1-1 = 2*k by omega,
          show (2*k)-1 = 2*(k-1)+1 by omega, ih.1, ih.2, ih.2]
      simp

theorem pdoub_odd (n : Nat) :
    (∀ k : Int, pascal (2*n+1) (2*k) = pascal n k) ∧
    (∀ k : Int, pascal (2*n+1) (2*k+1) = pascal n k) := by
  constructor <;> intro k <;> rw [pascal]
  · rw [show 2*k-1=2*(k-1)+1 by omega, (pdoub n).1, (pdoub n).2]
    simp
  · rw [show 2*k+1-1=2*k by omega, (pdoub n).2, (pdoub n).1]
    simp

def southUpdate (a d e f g : Bool) : Bool :=
  a ^^ one a (one a d e) (one a f g)

theorem Sstep (n : Nat) (i : Int) : C (n+1) i 1 =
    southUpdate (pascal n (i-1)) (C n i 1) (pascal n i) (C n (i-1) 1)
      (pascal n (i-2)) := by
  rw [Cstep, Czero n (i-2) (1-2) (by omega), Czero n (i-1) (1-2) (by omega)]
  simp only [show (1:Int)-1=0 by decide, south]
  generalize pascal n (i-1) = a
  generalize C n i 1 = d
  generalize pascal n i = e
  generalize C n (i-1) 1 = f
  generalize pascal n (i-2) = g
  cases a <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem Sodd (m : Nat) (hz : ∀ i, C (2*m) i 1 = false) :
    (∀ k : Int, C (2*m+1) (2*k) 1 = pascal (m+1) k) ∧
    (∀ k : Int, C (2*m+1) (2*k+1) 1 = pascal m k) := by
  constructor <;> intro k <;> rw [Sstep, hz, hz]
  · rw [show 2*k-1=2*(k-1)+1 by omega,
      show 2*k-2=2*(k-1) by omega, (pdoub m).2, (pdoub m).1, (pdoub m).1, pascal]
    cases pascal m k <;> cases pascal m (k-1) <;> decide
  · rw [show 2*k+1-1=2*k by omega, show 2*k+1-2=2*(k-1)+1 by omega,
      (pdoub m).1, (pdoub m).2, (pdoub m).2]
    cases pascal m k <;> decide

theorem Seven (m : Nat) : ∀ i, C (2*m) i 1 = false := by
  induction m with
  | zero => intro i; simp [C, live]
  | succ m ih =>
    have hs := Sodd m ih
    intro i
    by_cases hpar : i % 2 = 0
    · have hi : i = 2*(i/2) := by omega
      generalize i/2 = k at hi
      rw [hi, show 2*(m+1) = (2*m+1)+1 by omega, Sstep,
        show 2*k-1=2*(k-1)+1 by omega, show 2*k-2=2*(k-1) by omega,
        (pdoub_odd m).2, hs.1, (pdoub_odd m).1, hs.2, (pdoub_odd m).1, pascal]
      cases pascal m k <;> cases pascal m (k-1) <;> decide
    · have hi : i = 2*(i/2)+1 := by omega
      generalize i/2 = k at hi
      rw [hi, show 2*(m+1) = (2*m+1)+1 by omega, Sstep,
        show 2*k+1-1=2*k by omega, show 2*k+1-2=2*(k-1)+1 by omega, (pdoub_odd m).1,
        hs.2, (pdoub_odd m).2, hs.1, (pdoub_odd m).2, pascal]
      cases pascal m k <;> cases pascal m (k-1) <;> decide

theorem Sclosed (m : Nat) :
    (∀ i : Int, C (2*m) i 1 = false) ∧
    (∀ k : Int, C (2*m+1) (2*k) 1 = pascal (m+1) k) ∧
    (∀ k : Int, C (2*m+1) (2*k+1) 1 = pascal m k) :=
  ⟨Seven m, Sodd m (Seven m)⟩

def westUpdate (a b d e f : Bool) : Bool :=
  a ^^ one (one a false b) (one a d e) (one a f false)

theorem Wstep (n : Nat) (j : Int) : C (n+1) 1 j =
    westUpdate (pascal n (j-1)) (pascal n (j-2)) (C n 1 j)
      (C n 1 (j-1)) (pascal n j) := by
  rw [Cstep, Czero n (1-2) (j-2) (by omega), Czero n (1-2) (j-1) (by omega)]
  simp only [show (1:Int)-1=0 by decide, west]
  rfl

theorem Wodd (m : Nat) (k : Int) (hp : pascal m k = true) :
    C (2*m+1) 1 (2*k+1) = true := by
  rw [Wstep, show 2*k+1-1=2*k by omega, show 2*k+1-2=2*(k-1)+1 by omega,
      (pdoub m).1, (pdoub m).2, (pdoub m).2, hp]
  generalize C (2*m) 1 (2*k+1) = v
  generalize C (2*m) 1 (2*k) = w
  cases v <;> cases w <;> decide

theorem Wreset (m : Nat) (j : Int) (hj : 0 ≤ j)
    (ones : ∀ u : Int, 0 ≤ u → u ≤ j → pascal (2*m+1) u = true) :
    C (2*m+2) 1 j = decide (2 ≤ j) := by
  by_cases hz : j=0
  · subst j
    rw [south, show 2*m+2=2*(m+1) by omega, show (1:Int)=2*0+1 by decide, (pdoub (m+1)).2]
    decide
  have ha := ones (j-1) (by omega) (by omega)
  have hf := ones j hj (by omega)
  have hb : pascal (2*m+1) (j-2) = decide (2 ≤ j) := by
    by_cases hh : 2 ≤ j
    · simpa [hh] using ones (j-2) (by omega) (by omega)
    · have hj1 : j=1 := by omega
      subst j
      rw [show (1:Int)-2=2*(-1)+1 by decide, (pdoub_odd m).2]
      have neg : ∀ t : Nat, ∀ k : Int, k < 0 → pascal t k = false := by
        intro t
        induction t with
        | zero => intro k hk; simp [pascal, show k ≠ 0 by omega]
        | succ t ih => intro k hk; rw [pascal, ih _ hk, ih _ (by omega)]; decide
      rw [neg m (-1) (by decide)]
      decide
  rw [show 2*m+2=(2*m+1)+1 by omega, Wstep, ha, hf, hb]
  by_cases hpar : j%2=0
  · have hja : j-1=2*(j/2-1)+1 := by omega
    have hpa : pascal m (j/2-1) = true := by
      rw [hja, (pdoub_odd m).2] at ha
      exact ha
    have hva := Wodd m (j/2-1) hpa
    rw [← hja] at hva
    rw [hva]
    have hj2 : 2≤j := by omega
    simp only [hj2, decide_true]
    cases C (2*m+1) 1 j <;> decide
  · have hja : j=2*(j/2)+1 := by omega
    have hpa : pascal m (j/2) = true := by
      rw [hja, (pdoub_odd m).2] at hf
      exact hf
    have hva := Wodd m (j/2) hpa
    rw [← hja] at hva
    rw [hva]
    generalize decide (2≤j) = b
    cases b <;> cases C (2*m+1) 1 (j-1) <;> decide

theorem pneg (n : Nat) (i : Int) (h : i < 0) : pascal n i = false := by
  induction n generalizing i with
  | zero => simp [pascal, show i ≠ 0 by omega]
  | succ n ih => rw [pascal, ih i h, ih (i-1) (by omega)]; decide

theorem pzero (n : Nat) : pascal n 0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascal, ih, pneg n (0-1) (by decide)]; decide

theorem pabove (n : Nat) (i : Int) (h : (n:Int) < i) : pascal n i = false := by
  induction n generalizing i with
  | zero => simp [pascal, show i ≠ 0 by omega]
  | succ n ih => rw [pascal, ih i (by omega), ih (i-1) (by omega)]; decide

theorem pdiag (n : Nat) : pascal n n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pascal, pabove n (↑(n+1)) (by omega), show (↑(n+1):Int)-1 = n by omega, ih]
    decide

def P (k : Nat) : Nat := 2^k

theorem PSucc (k : Nat) : P (k+1) = 2*P k := by
  simp [P, Nat.pow_succ, Nat.mul_comm]

theorem pperiod (k n : Nat) (i : Int) (hi : i < (P k:Int)) :
    pascal (n+P k) i = pascal n i := by
  induction k generalizing n i with
  | zero =>
    by_cases hh : i < 0
    · rw [pneg _ _ hh, pneg _ _ hh]
    · have hz : i=0 := by dsimp [P] at hi; omega
      rw [hz, pzero, pzero]
  | succ k ih =>
    rw [PSucc] at hi ⊢
    by_cases ht : n%2 = 0 <;> by_cases hp : i%2 = 0
    · have hn : n=2*(n/2) := by omega
      have hq : n+2*P k=2*(n/2+P k) := by omega
      have hj : i=2*(i/2) := by omega
      rw [hq, hj, (pdoub _).1]
      conv =>
        rhs
        rw [hn, (pdoub _).1]
      exact ih (n/2) (i/2) (by omega)
    · have hn : n=2*(n/2) := by omega
      have hq : n+2*P k=2*(n/2+P k) := by omega
      have hj : i=2*(i/2)+1 := by omega
      rw [hq, hj, (pdoub _).2, hn, (pdoub _).2]
    · have hn : n=2*(n/2)+1 := by omega
      have hq : n+2*P k=2*(n/2+P k)+1 := by omega
      have hj : i=2*(i/2) := by omega
      rw [hq, hj, (pdoub_odd _).1]
      conv =>
        rhs
        rw [hn, (pdoub_odd _).1]
      exact ih (n/2) (i/2) (by omega)
    · have hn : n=2*(n/2)+1 := by omega
      have hq : n+2*P k=2*(n/2+P k)+1 := by omega
      have hj : i=2*(i/2)+1 := by omega
      rw [hq, hj, (pdoub_odd _).2]
      conv =>
        rhs
        rw [hn, (pdoub_odd _).2]
      exact ih (n/2) (i/2) (by omega)

theorem pfull (k : Nat) (i : Int) (hi : 0 ≤ i) (hup : i < (P k:Int)) :
    pascal (P k-1) i = true := by
  induction k generalizing i with
  | zero =>
    have hz : i=0 := by dsimp [P] at hup; omega
    rw [hz, pzero]
  | succ k ih =>
    have hp : 0 < P k := Nat.pow_pos (by decide : 0 < 2)
    have hn : P (k+1)-1=2*(P k-1)+1 := by rw [PSucc]; omega
    rw [PSucc] at hup
    rw [hn]
    by_cases he : i%2=0
    · have hj : i=2*(i/2) := by omega
      rw [hj, (pdoub_odd _).1]
      exact ih _ (by omega) (by omega)
    · have hj : i=2*(i/2)+1 := by omega
      rw [hj, (pdoub_odd _).2]
      exact ih _ (by omega) (by omega)

theorem Speriod (k n : Nat) (i : Int) (hi : i < (2*P k:Int)) :
    C (n+2*P k) i 1 = C n i 1 := by
  by_cases ht : n%2 = 0
  · have hn : n=2*(n/2) := by omega
    have hq : n+2*P k=2*(n/2+P k) := by omega
    rw [hq, Seven, hn, Seven]
  · have hn : n=2*(n/2)+1 := by omega
    have hq : n+2*P k=2*(n/2+P k)+1 := by omega
    by_cases hp : i%2=0
    · have hj : i=2*(i/2) := by omega
      rw [hq, hj, (Sclosed _).2.1, show n/2+P k+1=n/2+1+P k by omega]
      conv =>
        rhs
        rw [hn, (Sclosed _).2.1]
      exact pperiod k (n/2+1) (i/2) (by omega)
    · have hj : i=2*(i/2)+1 := by omega
      rw [hq, hj, (Sclosed _).2.2]
      conv =>
        rhs
        rw [hn, (Sclosed _).2.2]
      exact pperiod k (n/2) (i/2) (by omega)

theorem Whalf_reset (k : Nat) (j : Int) (h0 : 0 ≤ j) (hi : j < (P (k+1):Int)) :
    C (P (k+1)) 1 j = decide (2≤j) := by
  have hp : 0 < P k := Nat.pow_pos (by decide : 0 < 2)
  have hn : P (k+1)=2*(P k-1)+2 := by rw [PSucc]; omega
  rw [hn]
  apply Wreset _ _ h0
  intro u hu hub
  have he : 2*(P k-1)+1=P (k+1)-1 := by omega
  rw [he]
  exact pfull _ _ hu (by omega)

theorem Wperiod (k n : Nat) (hn : P (k+1) ≤ n) (j : Int) (hj : j < (P (k+1):Int)) :
    C (n+P (k+1)) 1 j = C n 1 j := by
  have main : ∀ l : Nat, ∀ z : Int, z < (P (k+1):Int) →
      C (l+P (k+1)+P (k+1)) 1 z = C (l+P (k+1)) 1 z := by
    intro l
    induction l with
    | zero =>
      intro z hz
      by_cases hh : z<0
      · rw [Czero _ _ _ (Or.inr hh), Czero _ _ _ (Or.inr hh)]
      · simp only [Nat.zero_add]
        have hh' : P (k+1)+P (k+1) = P (k+1+1) := by rw [PSucc (k+1)]; omega
        rw [hh',
          Whalf_reset _ _ (by omega) (by rw [PSucc]; omega), Whalf_reset _ _ (by omega) hz]
    | succ l ih =>
      intro z hz
      let T : Nat := l+P (k+1)
      have h1 : l+1+P (k+1)+P (k+1) = T+P (k+1)+1 := by dsimp [T]; omega
      have h2 : l+1+P (k+1) = T+1 := by dsimp [T]; omega
      rw [h1, h2, Wstep, Wstep, pperiod _ _ _ (by omega : z-1 < (P (k+1):Int)),
          pperiod _ _ _ (by omega : z-2 < (P (k+1):Int)), pperiod _ _ _ hz,
          ih z hz, ih (z-1) (by omega)]
  have e := main (n-P (k+1)) j hj
  simpa only [show n-P (k+1)+P (k+1)=n by omega] using e

#print axioms phase
#print axioms Cstep
#print axioms Czero
#print axioms south
#print axioms west
#print axioms pdoub
#print axioms pdoub_odd
#print axioms Seven
#print axioms Sclosed
#print axioms Wreset
#print axioms pneg
#print axioms pzero
#print axioms pabove
#print axioms pdiag
#print axioms pperiod
#print axioms pfull
#print axioms Speriod
#print axioms Whalf_reset
#print axioms Wperiod

-- Just before the synchronous west reset, the same width is already
-- independent of its earlier state.
theorem WpreReset (m : Nat) (j : Int) (hj : 0 ≤ j)
    (ones : ∀ u : Int, 0 ≤ u → u ≤ j → pascal (2*m+1) u = true) :
    C (2*m+1) 1 j = decide (j=0 ∨ j%2=1) := by
  by_cases hz : j=0
  · subst j
    rw [south, show (1:Int)=2*0+1 by decide, (pdoub_odd _).2, pzero]
    decide
  by_cases he : j%2=0
  · have hj2 : 2 ≤ j := by omega
    have hk : j=2*(j/2) := by omega
    have hh : j-2=2*(j/2-1) := by omega
    have h0 := ones j hj (by omega)
    have hm := ones (j-2) (by omega) (by omega)
    rw [hk, (pdoub_odd _).1] at h0
    rw [hh, (pdoub_odd _).1] at hm
    have z1 : pascal (2*m) (j-1) = false := by
      rw [show j-1=2*(j/2-1)+1 by omega, (pdoub _).2]
    have z2 : pascal (2*m) (j-2) = true :=
      (congrArg (pascal (2*m)) hh).trans (((pdoub m).1 _).trans hm)
    have z3 : pascal (2*m) j = true :=
      (congrArg (pascal (2*m)) hk).trans (((pdoub m).1 _).trans h0)
    rw [Wstep, z1, z2, z3]
    have hbad : ¬ (j=0 ∨ j%2=1) := by omega
    rw [decide_eq_false hbad]
    cases C (2*m) 1 j <;> cases C (2*m) 1 (j-1) <;> decide
  · have hh : j%2=1 := by omega
    have hk : j=2*(j/2)+1 := by omega
    have hp := ones j hj (by omega)
    rw [hk, (pdoub_odd _).2] at hp
    have hw := Wodd m (j/2) hp
    rw [← hk] at hw
    simp [hw, hh]

theorem WperiodPre (k n : Nat) (hn : P (k+1)-1 ≤ n) (j : Int) (hj : j < (P (k+1):Int)) :
    C (n+P (k+1)) 1 j = C n 1 j := by
  by_cases h : P (k+1) ≤ n
  · exact Wperiod _ _ h _ hj
  · by_cases hneg : j < 0
    · rw [Czero _ _ _ (Or.inr hneg), Czero _ _ _ (Or.inr hneg)]
    have hp : 0 < P k := Nat.pow_pos (by decide : 0 < 2)
    have e : n=P (k+1)-1 := by omega
    have en : n=2*(P k-1)+1 := by rw [e, PSucc]; omega
    have en' : n+P (k+1)=2*(2*P k-1)+1 := by rw [en, PSucc]; omega
    have q : ∀ u : Int, 0≤u → u≤j → pascal n u = true := by
      intro u h0 h1
      rw [e]
      exact pfull _ _ h0 (by omega)
    have q' : ∀ u : Int, 0≤u → u≤j → pascal (n+P (k+1)) u = true := by
      intro u h0 h1
      rw [pperiod _ _ _ (by omega : u < (P (k+1):Int))]
      exact q _ h0 h1
    rw [en] at q
    rw [en'] at q'
    rw [en', WpreReset _ _ (by omega) q', en, WpreReset _ _ (by omega) q]

-- OEIS slice: z=0, index r=x-y≥0. Orientations force parity of r.
def Slice (t r : Nat) : Bool :=
  if r%2=0 then live t false (↑(r/2)) (-(↑(r/2):Int))
  else live t true (↑(r/2)+1) (-(↑(r/2):Int))

theorem SliceOdd (n r : Nat) (h : r%2=1) : Slice (2*n) r = false := by
  have hr : ¬ r%2=0 := by omega
  simp [Slice, hr, (phase n).1]

theorem SliceEvenCarry (n r : Nat) (h : r%2=0) : Slice (2*n+1) r = Slice (2*n) r := by
  simp [Slice, h, (phase n).2.1]

theorem SliceFront (n : Nat) : Slice (2*n) (2*n) = true := by
  have hr : (2*n)%2=0 := by omega
  have hn : (2*n)/2=n := by omega
  simp only [Slice, hr, if_true, hn]
  have h := south n 0
  rw [pzero] at h
  simpa [C] using h

theorem NoOddSpatialAtFront (n p : Nat) (hp : p%2=1) (h : p ≤ 2*n) :
    Slice (2*n) (2*n-p) ≠ Slice (2*n) (2*n) := by
  rw [SliceOdd _ _ (by omega), SliceFront]
  decide

#print axioms WpreReset
#print axioms WperiodPre
#print axioms SliceOdd
#print axioms SliceEvenCarry
#print axioms SliceFront
#print axioms NoOddSpatialAtFront

end A384193Edge
