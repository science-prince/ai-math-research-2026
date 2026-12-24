import OMAReductions.R_oeis_a006018_R1_H2_R1

/-
Third exterior row, conditional displacement. Credit @science-prince, @DoyeonKim3604 (December 12 desk argument), @romechenko and @ilpoli for the underlying center-two array and band. This independent periodic-density/orientation proof was archived in science-prince/ai-math-research-2026#299. Related alternate proof in upstream PR #284626; no claim to settle the band hypothesis or whole conjecture.
-/

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Init
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/- ImportPrelude -/

/- TripodBandPrimitives -/
namespace TripodBand

def edge0 (x : ℕ) : ℕ := if x=0 then 2 else if x=2 then 0 else x

def avail (C : ℕ → ℕ → ℕ) (i j : ℕ) : Set ℕ :=
  {v | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)}

def Complete (C : ℕ → ℕ → ℕ) : Prop :=
  (∀ i, C 0 i = edge0 i ∧ C i 0 = edge0 i) ∧
  ∀ i j, 0 < i → 0 < j → IsLeast (avail C i j) (C i j)

theorem edge0_inv : Function.Involutive edge0 := by
  intro x
  by_cases h0 : x=0
  · subst x; decide
  by_cases h2 : x=2
  · subst x; decide
  simp [edge0,h0,h2]

/-- Apply the mex rule both below and at the chosen value. -/
theorem moves {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j v : ℕ)
    (hi : 0 < i) (hj : 0 < j) :
    C i j = v ↔ ((∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v) ∧ (∀ c < v, C i j ≠ c)) := by
  have h := hc.2 i j hi hj
  constructor
  · intro he
    obtain ⟨ha,hb⟩ := h.1
    rw [he] at ha hb
    exact ⟨ha,hb,fun c hlt => by omega⟩
  · rintro ⟨ha,hb,hh⟩
    have hv : v ∈ avail C i j := ⟨ha,hb⟩
    have hle := h.2 hv
    by_contra hneq
    exact hh (C i j) (by omega) rfl

theorem zeroEntry {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j : ℕ) :
    C i j = 0 ↔ j = edge0 i := by
  let P := fun s => ∀ i j, i + j = s → (C i j = 0 ↔ j = edge0 i)
  have all (s : ℕ) : P s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j hs
      by_cases hi : i = 0
      · subst i
        rw [(hc.1 j).1]
        change edge0 j = 0 ↔ j=2
        by_cases hz : j=0
        · subst j; decide
        by_cases ht : j=2
        · subst j; decide
        simp [edge0,hz,ht]
      by_cases hj : j = 0
      · subst j
        rw [(hc.1 i).2]
        exact eq_comm
      have h := hc.2 i j (by omega) (by omega)
      have hF : C i j = 0 ↔ 0 ∈ avail C i j := by
        constructor
        · intro he
          rw [← he]
          exact h.1
        · intro hz
          have hl := h.2 hz
          omega
      have hrow : (∀ a < i, C a j ≠ 0) ↔ i ≤ edge0 j := by
        constructor
        · intro hf
          by_contra! hlt
          have hh := ih (edge0 j + j) (by omega) (edge0 j) j rfl
          exact hf _ hlt (hh.mpr (edge0_inv j).symm)
        · intro hf a ha he
          have hh := ih (a+j) (by omega) a j rfl
          have hjj := congrArg edge0 (hh.mp he)
          rw [edge0_inv a] at hjj
          omega
      have hcol : (∀ b < j, C i b ≠ 0) ↔ j ≤ edge0 i := by
        constructor
        · intro hf
          by_contra! hlt
          have hh := ih (i+edge0 i) (by omega) i (edge0 i) rfl
          exact hf _ hlt (hh.mpr rfl)
        · intro hf b hb he
          have hh := ih (i+b) (by omega) i b rfl
          have heq := hh.mp he
          omega
      rw [hF]
      change ((∀ a < i, C a j ≠ 0) ∧ (∀ b < j, C i b ≠ 0)) ↔ _
      rw [hrow,hcol]
      unfold edge0
      split_ifs <;> omega
  exact all (i+j) i j rfl

theorem pairSwap {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j v : ℕ) :
    C i j = v ↔ C i v = j := by
  let P := fun s => ∀ i j v, i + j + v = s → (C i j = v ↔ C i v = j)
  have all (s : ℕ) : P s := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i j v hs
      by_cases hi : i=0
      · subst i
        rw [(hc.1 j).1, (hc.1 v).1]
        constructor
        · intro h
          have := congrArg edge0 h
          rwa [edge0_inv j,eq_comm] at this
        · intro h
          have := congrArg edge0 h
          rwa [edge0_inv v,eq_comm] at this
      by_cases hj : j=0
      · subst j
        rw [(hc.1 i).2,zeroEntry hc]
        exact eq_comm
      by_cases hv : v=0
      · subst v
        rw [(hc.1 i).2,zeroEntry hc]
        exact eq_comm
      rw [moves hc i j v (by omega) (by omega), moves hc i v j (by omega) (by omega)]
      constructor
      · rintro ⟨ha,hb,hc'⟩
        refine ⟨?_,?_,?_⟩
        · intro a hlt he
          exact ha a hlt ((ih (a+j+v) (by omega) a j v rfl).mpr he)
        · intro b hlt he
          exact hc' b hlt ((ih (i+j+b) (by omega) i j b rfl).mpr he)
        · intro c hlt he
          exact hb c hlt ((ih (i+c+v) (by omega) i c v rfl).mpr he)
      · rintro ⟨ha,hb,hc'⟩
        refine ⟨?_,?_,?_⟩
        · intro a hlt he
          exact ha a hlt ((ih (a+j+v) (by omega) a j v rfl).mp he)
        · intro b hlt he
          exact hc' b hlt ((ih (i+b+v) (by omega) i b v rfl).mp he)
        · intro c hlt he
          exact hb c hlt ((ih (i+j+c) (by omega) i j c rfl).mp he)
  exact all (i+j+v) i j v rfl

theorem rowInvolutive {C : ℕ → ℕ → ℕ} (hc : Complete C) (i : ℕ) :
    Function.Involutive (C i) := fun j => (pairSwap hc i j (C i j)).mp rfl

theorem columnInjective {C : ℕ → ℕ → ℕ} (hc : Complete C) (j : ℕ) :
    Function.Injective (fun i => C i j) := by
  by_cases hj : j = 0
  · subst j
    intro a b hab
    change C a 0 = C b 0 at hab
    rw [(hc.1 a).2, (hc.1 b).2] at hab
    exact edge0_inv.injective hab
  have noeq : ∀ a b, a < b → C a j ≠ C b j := by
    intro a b hlt
    exact (hc.2 b j (by omega) (by omega)).1.1 a hlt
  intro a b he
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (noeq a b h he)
  · exact h
  · exact False.elim (noeq b a h he.symm)

theorem rowBound {C : ℕ → ℕ → ℕ} (hc : Complete C) (i j : ℕ) :
    C i j ≤ j+i+2 := by
  by_cases hi : i=0
  · subst i
    rw [(hc.1 j).1]
    unfold edge0
    split_ifs <;> omega
  by_cases hj : j=0
  · subst j
    rw [(hc.1 i).2]
    unfold edge0
    split_ifs <;> omega
  let A := (Finset.range i).image (fun a => C a j)
  let B := (Finset.range j).image (C i)
  have hcover : Finset.range (C i j) ⊆ A ∪ B := by
    intro v hv
    have hlt := Finset.mem_range.mp hv
    have hl := (hc.2 i j (by omega) (by omega)).2
    by_contra hnone
    have hm : v ∈ avail C i j := by
      refine ⟨?_, ?_⟩
      · intro a ha he
        exact hnone (Finset.mem_union_left B (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,he⟩))
      · intro b hb he
        exact hnone (Finset.mem_union_right A (Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr hb,he⟩))
    have := hl hm
    omega
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_union_le A B
  have h₃ : A.card ≤ i := by simpa [A] using (Finset.card_image_le (s := Finset.range i) (f := fun a => C a j))
  have h₄ : B.card ≤ j := by simpa [B] using (Finset.card_image_le (s := Finset.range j) (f := C i))
  rw [Finset.card_range] at h₁
  omega


/-- The earlier rows fill a centered band once they satisfy the one-sided
    eventual width bound. The two-sided bound follows from involutivity. -/
theorem bandOfEnvelope {C : ℕ → ℕ → ℕ} (hc : Complete C) (h : ℕ) (hh : 0 < h)
    (N : ℕ)
    (hEnv : ∀ a < 2*h-1, ∀ j, N ≤ C a j → C a j < j+h) :
    ∀ n, N+2*h+1 ≤ n →
      (Finset.range (2*h-1)).image (fun a => C a n) = Finset.Ico (n+1-h) (n+h) := by
  intro n hn
  have hsub : (Finset.range (2*h-1)).image (fun a => C a n) ⊆ Finset.Ico (n+1-h) (n+h) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have hlt := Finset.mem_range.mp ha
    have hco := rowBound hc a (C a n)
    rw [rowInvolutive hc a n] at hco
    have hu := hEnv a hlt n (by omega)
    have hl := hEnv a hlt (C a n) (by rw [rowInvolutive hc a n]; omega)
    rw [rowInvolutive hc a n] at hl
    exact Finset.mem_Ico.mpr ⟨by omega,hu⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ (columnInjective hc n), Finset.card_range, Nat.card_Ico]
  omega

end TripodBand

/- PeriodicGreedyState -/
namespace ThirdOneLucky

def cut (f : ℕ → ℕ) (B x : ℕ) : Fin (B+1) → Bool :=
  fun i => decide (f (x+i.val) < x)

def outgoing (f : ℕ → ℕ) (x : ℕ) : Option ℕ :=
  if f x < x then none else some (f x-x)

theorem outgoing_spec (f : ℕ → ℕ) (x d : ℕ) (hd : 0< d) :
    outgoing f x = some d ↔ f x=x+d := by
  unfold outgoing
  by_cases h : f x< x
  · simp [h]
    omega
  · simp [h]
    omega

/-- Existence of an eventual additive period for an involutive greedy row
in an eventually periodic forbidden-offset environment. The state contains
pending endpoints only; incoming mates are recovered by involutivity. -/
theorem periodicOfGreedy
    (f : ℕ → ℕ) (cap start B P : ℕ) (hP : 0< P)
    (hInv : Function.Involutive f) (hBound : ∀ n, f n ≤ n+B)
    (hTail : ∀ n, start≤ n → f n ≤ n+cap)
    (hDiag : ∀ n, start≤ n → f n ≠ n)
    (blocked : ℕ → ℕ → Prop)
    (hBlkCongr : ∀ x y, start≤ x → start≤ y → x%P=y%P →
       ∀ d, blocked x d ↔ blocked y d)
    (hOwn : ∀ x, start≤ x → ∀ d, 0< d → f x=x+d → ¬blocked x d)
    (hSkip : ∀ x, start≤ x → ∀ d, 0< d → x+d< f x → blocked x d ∨ f (x+d)< x) :
    ∃ A Q, 0< Q ∧ ∀ n, A≤ n → f (n+Q)=f n+Q := by
  let base := start+B
  have aux (x y : ℕ) (hx : base≤ x) (hy : base≤ y)
      (hp : x%P=y%P) (hm : cut f cap x = cut f cap y) :
      outgoing f x = outgoing f y ∧ cut f cap (x+1)=cut f cap (y+1) := by
    have bit (i : ℕ) (hi : i≤ cap) : f (x+i)< x ↔ f (y+i)< y := by
      have e := congrFun hm (⟨i,by omega⟩ : Fin (cap+1))
      simpa [cut] using e
    have z : f x< x ↔ f y< y := by simpa using bit 0 (by omega)
    have oo : outgoing f x = outgoing f y := by
      by_cases xx : f x< x
      · simp [outgoing,xx,z.mp xx]
      · have yy : ¬ f y< y := fun e => xx (z.mpr e)
        have xx' := hDiag x (by dsimp [base] at hx; omega)
        have yy' := hDiag y (by dsimp [base] at hy; omega)
        let dx := f x-x
        let dy := f y-y
        have fx0 : f x=x+dx := by dsimp [dx]; omega
        have fy0 : f y=y+dy := by dsimp [dy]; omega
        have dxpos : 0< dx := by omega
        have dypos : 0< dy := by omega
        have dxcap : dx≤ cap := by
          have := hTail x (by dsimp [base] at hx; omega)
          omega
        have dycap : dy≤ cap := by
          have := hTail y (by dsimp [base] at hy; omega)
          omega
        have ee : dx=dy := by
          rcases lt_trichotomy dx dy with hh|hh|hh
          · have hb0 := hOwn x (by dsimp [base] at hx; omega) dx dxpos fx0
            have hb1 := hBlkCongr x y (by dsimp [base] at hx; omega)
              (by dsimp [base] at hy; omega) hp dx
            have hlt := hSkip y (by dsimp [base] at hy; omega) dx dxpos (by omega)
            have hfy : f (y+dx)< y := hlt.resolve_left (fun b => hb0 (hb1.mpr b))
            have hfx := (bit dx dxcap).mpr hfy
            rw [← fx0,hInv] at hfx
            omega
          · exact hh
          · have hb0 := hOwn y (by dsimp [base] at hy; omega) dy dypos fy0
            have hb1 := hBlkCongr x y (by dsimp [base] at hx; omega)
              (by dsimp [base] at hy; omega) hp dy
            have hlt := hSkip x (by dsimp [base] at hx; omega) dy dypos (by omega)
            have hfx : f (x+dy)< x := hlt.resolve_left (fun b => hb0 (hb1.mp b))
            have hfy := (bit dy dycap).mp hfx
            rw [← fy0,hInv] at hfy
            omega
        simpa [outgoing,xx,yy] using ee
    refine ⟨oo,?_⟩
    funext i
    let d := i.val+1
    have hd : 0< d := by dsimp [d]; omega
    have locally : ∀ a, base≤ a → d> cap → ¬f (a+d)< a+1 := by
      intro a ha hbig hmate
      have hbound := hBound (f (a+d))
      rw [hInv (a+d)] at hbound
      have hright := hTail (f (a+d)) (by dsimp [base] at ha; omega)
      rw [hInv (a+d)] at hright
      omega
    have goal : f (x+d)< x+1 ↔ f (y+d)< y+1 := by
      by_cases hd' : d≤ cap
      · have a0 := bit d hd'
        have e0 : f x=x+d ↔ f y=y+d := by
          rw [← outgoing_spec f x d hd,← outgoing_spec f y d hd,oo]
        have e1 : f (x+d)=x ↔ f x=x+d := by
          constructor
          · intro he
            simpa [hInv (x+d)] using (congrArg f he).symm
          · intro he
            rw [← he,hInv x]
        have e2 : f (y+d)=y ↔ f y=y+d := by
          constructor
          · intro he
            simpa [hInv (y+d)] using (congrArg f he).symm
          · intro he
            rw [← he,hInv y]
        have e3 : f (x+d)=x ↔ f (y+d)=y := e1.trans (e0.trans e2.symm)
        omega
      · have hx' := locally x hx (by omega)
        have hy' := locally y hy (by omega)
        simp [hx',hy']
    have ex : x+1+i.val=x+d := by dsimp [d]; omega
    have ey : y+1+i.val=y+d := by dsimp [d]; omega
    simp [cut,ex,ey,goal]
  let sig (i : ℕ) : Fin P × (Fin (cap+1) → Bool) :=
    (⟨(base+i)%P, Nat.mod_lt _ hP⟩, cut f cap (base+i))
  have noninj : ¬ Function.Injective sig := not_injective_infinite_finite sig
  have pair : ∃ i j, i< j ∧ sig i = sig j := by
    obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp noninj
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,hsy⟩ := pair
  let x := base+i
  let y := base+j
  let q := y-x
  have hxy : x< y := by dsimp [x,y]; omega
  have hh0 : x%P=y%P := congrArg (fun t => t.1.val) hsy
  have hh1 : cut f cap x = cut f cap y := congrArg Prod.snd hsy
  have runs : ∀ n, (x+n)%P=(y+n)%P ∧ cut f cap (x+n)=cut f cap (y+n) := by
    intro n
    induction n with
    | zero => simpa using And.intro hh0 hh1
    | succ n ih =>
      have after := aux (x+n) (y+n)
        (by dsimp [x]; omega) (by dsimp [y]; omega) ih.1 ih.2
      refine ⟨?_,by simpa [Nat.add_assoc] using after.2⟩
      rw [Nat.add_succ,Nat.add_succ,Nat.add_mod (x+n) 1 P,Nat.add_mod (y+n) 1 P,ih.1]
  have outPeriod (n : ℕ) (hn : x≤ n) : outgoing f (n+q)=outgoing f n := by
    have step := runs (n-x)
    have eq0 : x+(n-x)=n := by omega
    have eq1 : y+(n-x)=n+q := by dsimp [q]; omega
    rw [eq0,eq1] at step
    exact (aux n (n+q) (by dsimp [x] at hn; omega)
          (by dsimp [x] at hn; omega) step.1 step.2).1.symm
  have positiveForward (n : ℕ) (hn : x≤ n) (he : n< f n) :
      f (n+q)=f n+q := by
    let d := f n-n
    have hd : 0< d := by dsimp [d]; omega
    have hfn : f n=n+d := by dsimp [d]; omega
    have ho := (outgoing_spec f n d hd).2 hfn
    rw [← outPeriod n hn] at ho
    have hfq := (outgoing_spec f (n+q) d hd).1 ho
    omega
  refine ⟨x+B,q,by dsimp [q]; omega,?_⟩
  intro n hn
  have hne := hDiag n (by dsimp [x,base] at hn; omega)
  by_cases he : n< f n
  · exact positiveForward n (by omega) he
  · have hb := hBound (f n)
    rw [hInv n] at hb
    have hs := positiveForward (f n) (by omega) (by rw [hInv n]; omega)
    rw [hInv n] at hs
    have hv := congrArg f hs
    rw [hInv (f n+q)] at hv
    exact hv.symm


end ThirdOneLucky

/- CompletionCommonPeriod -/
namespace ThirdOneLucky

open TripodBand

theorem shiftMultiple (f : ℕ→ℕ) (A P : ℕ)
    (h : ∀ n, A≤ n → f (n+P)=f n+P) (q n : ℕ) (hn : A≤ n) :
    f (n+q*P)=f n+q*P := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul]
    have he : n+(q*P+P)=n+q*P+P := by omega
    rw [he,h (n+q*P) (by omega),ih]
    omega

theorem sameResidueOffset (f : ℕ→ℕ) (A P : ℕ)
    (h : ∀ n, A≤ n → f (n+P)=f n+P)
    (x y d : ℕ) (hx : A≤ x) (hy : A≤ y) (hmod : x%P=y%P) :
    f x=x+d ↔ f y=y+d := by
  have ord (u v : ℕ) (hau : A≤ u) (hv : u≤ v) (he : u%P=v%P) :
      f u=u+d ↔ f v=v+d := by
    have hm : u ≡ v [MOD P] := he
    obtain ⟨qq, hqq⟩ := (Nat.modEq_iff_dvd' hv).mp hm
    have hvq : v=u+qq*P := by rw [Nat.mul_comm qq P]; omega
    rw [hvq,shiftMultiple f A P h qq u hau]
    omega
  rcases le_total x y with hxy|hyx
  · exact ord x y hx hxy hmod
  · exact (ord y x hy hyx hmod.symm).symm

theorem completionCommonPeriod {C : ℕ → ℕ → ℕ} (hc : Complete C) (s : ℕ) :
    ∃ A P : ℕ, 0< P ∧ ∀ i< s, ∀ n, A≤ n → C i (n+P)=C i n+P := by
  induction s with
  | zero => exact ⟨0,1,by omega,fun _ hi => by omega⟩
  | succ s ih =>
    obtain ⟨A,P,hP,hA⟩ := ih
    have row : ∃ B Q : ℕ, 0< Q ∧ ∀ n, B≤ n → C s (n+Q)=C s n+Q := by
      by_cases hs : s=0
      · subst s
        refine ⟨3,1,by omega,?_⟩
        intro n hn
        rw [(hc.1 n).1,(hc.1 (n+1)).1]
        simp [edge0, show n≠0 by omega,show n≠2 by omega,
          show n+1≠2 by omega]
      · let Bl (n d : ℕ) := ∃ a< s, C a n=n+d
        apply periodicOfGreedy (C s) (s+2) (A+3) (s+2) P hP
            (rowInvolutive hc s) (fun n => by have := rowBound hc s n; omega)
            (fun n _ => by have := rowBound hc s n; omega)
            (blocked := Bl)
        · intro n hn hfix
          have hcv := (hc.2 s n (by omega) (by omega)).1.1 0 (by omega)
          rw [(hc.1 n).1,edge0,if_neg (by omega),if_neg (by omega),hfix] at hcv
          exact hcv rfl
        · intro x y hx hy hp d
          constructor
          · rintro ⟨a,ha,hax⟩
            exact ⟨a,ha,(sameResidueOffset (C a) A P (hA a ha) x y d (by omega)
              (by omega) hp).mp hax⟩
          · rintro ⟨a,ha,hay⟩
            exact ⟨a,ha,(sameResidueOffset (C a) A P (hA a ha) x y d (by omega)
              (by omega) hp).mpr hay⟩
        · intro x hx d hd he
          rintro ⟨a,ha,hbad⟩
          exact (hc.2 s x (by omega) (by omega)).1.1 a ha (hbad.trans he.symm)
        · intro x hx d hd hlt
          by_contra! h
          have ha : x+d ∈ avail C s x := by
            refine ⟨fun a ha he => h.1 ⟨a,ha,he⟩,?_⟩
            intro b hb he
            have e := congrArg (C s) he
            rw [rowInvolutive hc s b] at e
            omega
          have hmin := (hc.2 s x (by omega) (by omega)).2 ha
          omega
    obtain ⟨B,Q,hQ,hB⟩ := row
    refine ⟨max A B, P*Q, Nat.mul_pos hP hQ,?_⟩
    intro i hi n hn
    by_cases fi : i< s
    · rw [Nat.mul_comm P Q]
      exact shiftMultiple (C i) A P (hA i fi) Q n
        (le_trans (le_max_left A B) hn)
    · have e : i=s := by omega
      rw [e]
      exact shiftMultiple (C s) B Q hB P n (le_trans (le_max_right A B) hn)


end ThirdOneLucky

/- TailEnvelope -/
namespace ThirdOneLucky

open TripodBand

/-- Roll the maximum possible excess backward. It is enough to have the
greedy rule only at and above the prospective cap. -/
theorem eventualUpper
    (f : ℕ → ℕ) (cap N B : ℕ)
    (hInv : Function.Involutive f) (hBound : ∀ n, f n ≤ n + B)
    (hGreedy : ∀ n, N ≤ n → ∀ v, n + cap ≤ v → v < f n → f v < n) :
    ∃ A, ∀ n, A ≤ n → f n ≤ n + cap := by
  have peel (d start : ℕ) (hd : cap < d) (hBd : ∀ n, start ≤ n → f n ≤ n + d) :
      ∃ start', ∀ n, start' ≤ n → f n ≤ n + (d - 1) := by
    refine ⟨d + (start + B + N + 1), ?_⟩
    intro n hn
    by_contra hnot
    have heq : f n = n + d := by
      have hnn := hBd n (by omega)
      omega
    have step (m : ℕ) (hm : start + B + N + 1 ≤ m) (hfm : f m = m + d) :
        f (m-1) = m-1+d := by
      let v := m + d - 1
      have hv : f v < m :=
        hGreedy m (by omega) v (by dsimp [v]; omega) (by dsimp [v]; omega)
      have hb := hBound (f v)
      rw [hInv v] at hb
      have hlow : start ≤ f v := by dsimp [v] at hb hv ⊢; omega
      have hu := hBd (f v) hlow
      rw [hInv v] at hu
      have hei : f v = m-1 := by dsimp [v] at hu hv ⊢; omega
      have hp := congrArg f hei
      rw [hInv v] at hp
      dsimp [v] at hp
      omega
    have run : ∀ j ≤ d, f (n-j) = (n-j)+d := by
      intro j
      induction j with
      | zero => simpa using fun _ : 0 ≤ d => heq
      | succ j ih =>
        intro hj
        have hstep := step (n-j) (by omega) (ih (by omega))
        have he : n-j-1 = n-(j+1) := by omega
        rw [he] at hstep
        exact hstep
    have hpre : f (n-d) = n := by have hrd := run d le_rfl; omega
    have hc := congrArg f hpre
    rw [hInv] at hc
    omega
  have descend : ∀ d, (∃ A, ∀ n, A ≤ n → f n ≤ n + d) →
      ∃ A, ∀ n, A ≤ n → f n ≤ n+cap := by
    intro d
    induction d with
    | zero =>
      rintro ⟨A, hA⟩
      exact ⟨A, fun n hn => by have := hA n hn; omega⟩
    | succ d ih =>
      rintro ⟨A, hA⟩
      by_cases hd : d.succ ≤ cap
      · exact ⟨A, fun n hn => by have := hA n hn; omega⟩
      · exact ih (by simpa using peel d.succ A (by omega) hA)
  exact descend B ⟨0, fun n _ => hBound n⟩

/-- From a fully saturated band, each subsequent row can add at most
one to the eventual displacement cap. -/
theorem afterEnvelope {C : ℕ → ℕ → ℕ} (hc : Complete C)
    (m : ℕ) (hm : 1< m) (N : ℕ)
    (hEnv : ∀ a < 2*m-1, ∀ j, N ≤ C a j → C a j < j+m)
    (s : ℕ) : ∃ A, ∀ j, A ≤ j → C (2*m-1+s) j ≤ j+(m+s) := by
  let t := 2*m-1
  have ht : 0< t := by dsimp [t]; omega
  have hband := bandOfEnvelope hc m (by omega) N hEnv
  change ∀ n, N+2*m+1 ≤ n →
    (Finset.range t).image (fun a => C a n) = Finset.Ico (n+1-m) (n+m) at hband
  have oneStep (q A : ℕ) (hA : ∀ i< q, ∀ j, A≤ j → C (t+i) j ≤ j+(m+i)) :
      ∃ B, ∀ j, B≤ j → C (t+q) j ≤ j+(m+q) := by
    apply eventualUpper (C (t+q)) (m+q) (A+N+2*m+1) (t+q+2)
      (rowInvolutive hc (t+q)) (fun n => by have := rowBound hc (t+q) n; omega)
    intro n hn v hlarge hlt
    by_contra! hnot
    have hv : v ∈ avail C (t+q) n := by
      refine ⟨?_,?_⟩
      · intro a ha hsame
        by_cases hat : a< t
        · have he : v ∈ (Finset.range t).image (fun u => C u n) :=
            Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr hat,hsame⟩
          rw [hband n (by omega)] at he
          have he' := (Finset.mem_Ico.mp he).2
          omega
        · let i := a-t
          have hai : a=t+i := by dsimp [i]; omega
          have hi : i< q := by omega
          have hbound := hA i hi n (by omega)
          rw [← hai, hsame] at hbound
          omega
      · intro b hb hbv
        have e := congrArg (C (t+q)) hbv
        rw [rowInvolutive hc (t+q) b] at e
        omega
    have hmin := (hc.2 (t+q) n (by omega) (by omega)).2 hv
    omega
  have all : ∀ q : ℕ, ∃ A, ∀ i< q, ∀ j, A≤ j → C (t+i) j ≤ j+(m+i) := by
    intro q
    induction q with
    | zero => exact ⟨0, fun _ hi => by omega⟩
    | succ q ih =>
      obtain ⟨A,hA⟩ := ih
      obtain ⟨B,hB⟩ := oneStep q A hA
      refine ⟨max A B, ?_⟩
      intro i hi j hj
      by_cases hlt : i< q
      · exact hA i hlt j (le_trans (le_max_left A B) hj)
      · have e : i=q := by omega
        rw [e]
        exact hB j (le_trans (le_max_right A B) hj)
  obtain ⟨A,hA⟩ := all (s+1)
  exact ⟨A, hA s (by omega)⟩


end ThirdOneLucky

/- IntegerBandFrame -/
namespace ThirdOneLucky

open TripodBand

def liftResid (A P : ℕ) (z : ℤ) : ℕ :=
  A+((z-(A:ℤ))%(P:ℤ)).toNat

def intTail (f : ℕ→ℕ) (A P : ℕ) (z : ℤ) : ℤ :=
  z+(f (liftResid A P z):ℤ)-(liftResid A P z:ℤ)

theorem intTail_shift (f : ℕ→ℕ) (A P : ℕ) (z q : ℤ) :
    intTail f A P (z+q*(P:ℤ))=intTail f A P z+q*(P:ℤ) := by
  have eq : ((z+q*(P:ℤ)-(A:ℤ))%(P:ℤ)) = ((z-(A:ℤ))%(P:ℤ)) := by
    rw [show z+q*(P:ℤ)-(A:ℤ)=(z-(A:ℤ))+(P:ℤ)*q by ring,
      Int.add_mul_emod_self_left]
  unfold intTail liftResid
  rw [eq]
  omega

theorem intTail_agree (f : ℕ→ℕ) (A P : ℕ)
    (he : ∀ n, A≤ n → f (n+P)=f n+P) (n : ℕ) (hn : A≤ n) :
    intTail f A P (n:ℤ)=f n := by
  have h0 : (n:ℤ)-(A:ℤ)=((n-A:ℕ):ℤ) := by omega
  have hR : liftResid A P (n:ℤ)=A+(n-A)%P := by
    unfold liftResid
    rw [h0,←Int.natCast_emod,Int.toNat_natCast]
  let r := A+(n-A)%P
  let q := (n-A)/P
  have hd := Nat.mod_add_div (n-A) P
  have e : n=r+q*P := by dsimp [r,q]; rw [Nat.mul_comm ((n-A)/P) P]; omega
  have hf := shiftMultiple f A P he q r (by dsimp [r]; omega)
  rw [←e] at hf
  unfold intTail
  rw [hR]
  change (n:ℤ)+(f r:ℤ)-(r:ℤ)=f n
  omega

theorem largeShift (P : ℕ) (hP : 0< P) (K : ℤ) : ∃ q : ℤ, K≤ q*(P:ℤ) := by
  let q := max 0 K + 1
  have h : q * 1 ≤ q*(P:ℤ) :=
    mul_le_mul_of_nonneg_left (by omega) (by dsimp [q]; omega)
  rw [mul_one] at h
  exact ⟨q,le_trans (by dsimp [q]; omega) h⟩

theorem intTail_involutive (f : ℕ→ℕ) (A P : ℕ) (hP : 0< P)
    (hf : Function.Involutive f) (he : ∀ n, A≤ n → f (n+P)=f n+P) :
    Function.Involutive (intTail f A P) := by
  intro z
  let F := intTail f A P
  obtain ⟨q,hq⟩ := largeShift P hP (max ((A:ℤ)-z) ((A:ℤ)-F z))
  let D := q*(P:ℤ)
  have ha0 : (A:ℤ)≤ z+D := by simp only [D]; omega
  have hb0 : (A:ℤ)≤ F z+D := by simp only [D]; omega
  let a := (z+D).toNat
  let b := (F z+D).toNat
  have ha : (a:ℤ)=z+D := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ)=F z+D := Int.toNat_of_nonneg (by omega)
  have haa := intTail_agree f A P he a (by omega)
  have hbb := intTail_agree f A P he b (by omega)
  change F (a:ℤ)=f a at haa
  change F (b:ℤ)=f b at hbb
  have hshift : F (z+D)=F z+D := intTail_shift f A P z q
  rw [ha,hshift] at haa
  have e : f a=b := by change F z+D=(f a:ℤ) at haa; omega
  have hu : F (F z)+D=F (F z+D) := (intTail_shift f A P (F z) q).symm
  rw [← hb,hbb,← e,hf a,ha] at hu
  change F (F z)=z
  omega

/-- A finite family of periodic disjoint greedy matchings above a filled band.
This formulation has no reference to a completion array or its initial phase. -/
structure BandFrame (m P : ℕ) (F : ℕ→ℤ→ℤ) (s : ℕ) : Prop where
  inv : ∀ i≤ s, Function.Involutive (F i)
  shift : ∀ i≤ s, ∀ x, F i (x+(P:ℤ))=F i x+(P:ℤ)
  inner : ∀ i≤ s, ∀ (x : ℤ), x+(m:ℤ)≤ F i x ∨ F i x+(m:ℤ)≤ x
  outer : ∀ i≤ s, ∀ x, F i x≤ x+(m:ℤ)+i
  distinct : ∀ i j, i< j → j≤ s → ∀ x, F i x≠F j x
  greedy : ∀ i≤ s, ∀ (x y : ℤ), x+(m:ℤ)≤ y → y< F i x →
    (∃ j< i, F j x=y) ∨ F i y < x

theorem liftBandFrame
    (m A P s : ℕ) (hm : 0< m) (hP : 0< P)
    (f : ℕ→ℕ→ℕ)
    (hinv : ∀ i≤ s, Function.Involutive (f i))
    (hshift : ∀ i≤ s, ∀ x, A≤ x → f i (x+P)=f i x+P)
    (hinner : ∀ i≤ s, ∀ x, A≤ x → x+m≤ f i x ∨ f i x+m≤ x)
    (houter : ∀ i≤ s, ∀ x, A≤ x → f i x≤ x+m+i)
    (hdist : ∀ i j, i< j → j≤ s → ∀ x, A≤ x → f i x≠ f j x)
    (hgreedy : ∀ i≤ s, ∀ x y, A≤ x → x+m≤ y → y< f i x →
      (∃ j< i,f j x=y) ∨ f i y< x) :
    BandFrame m P (fun i => intTail (f i) A P) s := by
  let F (i : ℕ) := intTail (f i) A P
  have agree (i : ℕ) (hi : i≤ s) (x : ℕ) (hx : A≤ x) : F i (x:ℤ)=f i x :=
    intTail_agree (f i) A P (hshift i hi) x hx
  have go (i : ℕ) (x q : ℤ) :
      F i (x+q*(P:ℤ))=F i x+q*(P:ℤ) := intTail_shift _ _ _ _ _
  have sh (i : ℕ) (hi : i≤ s) (x q : ℤ) (hx : (A:ℤ)≤ x+q*(P:ℤ)) :
      F i x+q*(P:ℤ)=(f i (x+q*(P:ℤ)).toNat:ℤ) := by
    rw [←go]
    have ht : (((x+q*(P:ℤ)).toNat):ℤ) = x+q*(P:ℤ) :=
      Int.toNat_of_nonneg (by omega)
    rw [←ht]
    exact agree i hi _ (by omega)
  refine ⟨fun i hi => intTail_involutive _ _ _ hP (hinv i hi) (hshift i hi),
    ?_,?_,?_,?_,?_⟩
  · intro i hi x
    have hg := go i x 1
    simp only [one_mul] at hg
    exact hg
  · intro i hi x
    obtain ⟨q,hq⟩ := largeShift P hP ((A:ℤ)-x)
    have hx : (A:ℤ)≤ x+q*(P:ℤ) := by omega
    have e := sh i hi x q hx
    have ht : (((x+q*(P:ℤ)).toNat):ℤ) = x+q*(P:ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have h0 := hinner i hi (x+q*(P:ℤ)).toNat (by omega)
    change x+m≤ F i x ∨ F i x+m≤ x
    omega
  · intro i hi x
    obtain ⟨q,hq⟩ := largeShift P hP ((A:ℤ)-x)
    have hx : (A:ℤ)≤ x+q*(P:ℤ) := by omega
    have e := sh i hi x q hx
    have ht : (((x+q*(P:ℤ)).toNat):ℤ) = x+q*(P:ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have h0 := houter i hi (x+q*(P:ℤ)).toNat (by omega)
    change F i x≤ x+(m:ℤ)+i
    omega
  · intro i j hij hj x he
    obtain ⟨q,hq⟩ := largeShift P hP ((A:ℤ)-x)
    have hx : (A:ℤ)≤ x+q*(P:ℤ) := by omega
    have h1 := sh i (by omega) x q hx
    have h2 := sh j hj x q hx
    have ht : (((x+q*(P:ℤ)).toNat):ℤ) = x+q*(P:ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have hf0 := hdist i j hij hj (x+q*(P:ℤ)).toNat (by omega)
    change F i x=F j x at he
    omega
  · intro i hi x y hxy hy
    obtain ⟨q,hq⟩ := largeShift P hP ((A:ℤ)-x)
    let D := q*(P:ℤ)
    let u := (x+D).toNat
    let v := (y+D).toNat
    have xu : (u:ℤ)=x+D := Int.toNat_of_nonneg (by simp only [D]; omega)
    have yv : (v:ℤ)=y+D := Int.toNat_of_nonneg (by simp only [D]; omega)
    have e : F i x+D=f i u := sh i hi x q (by omega)
    change y< F i x at hy
    rcases hgreedy i hi u v (by simp only [D] at xu; omega) (by omega) (by omega)
      with ⟨j,hj,ex⟩|hx
    · left
      refine ⟨j,hj,?_⟩
      have hh : F j x+D=f j u := sh j (by omega) x q (by omega)
      change F j x=y
      omega
    · right
      have hh : F i y+D=f i v := sh i hi y q (by omega)
      change F i y< x
      omega


end ThirdOneLucky

/- ExactH2Reduction -/
namespace ThirdOneLucky

open TripodBand

theorem recoverBandFrame {C : ℕ→ℕ→ℕ} (hc : Complete C)
    (m : ℕ) (hm : 1< m)
    (henv : ∃ N, ∀ a<2*m-1, ∀ j, N≤ C a j → C a j< j+m) :
    ∃ A P, 0< P ∧
      BandFrame m P (fun i => intTail (C (2*m-1+i)) A P) 2 ∧
      (∀ i≤2, ∀ n, A≤ n → intTail (C (2*m-1+i)) A P (n:ℤ)=C (2*m-1+i) n) := by
  obtain ⟨N,hN⟩ := henv
  let t := 2*m-1
  obtain ⟨A0,Aper,hP,hsh⟩ := completionCommonPeriod hc (t+3)
  obtain ⟨A1,h1⟩ := afterEnvelope hc m hm N hN 0
  obtain ⟨A2,h2⟩ := afterEnvelope hc m hm N hN 1
  obtain ⟨A3,h3⟩ := afterEnvelope hc m hm N hN 2
  let A := N+2*m+1+A0+A1+A2+A3
  have hA : N+2*m+1≤ A := by dsimp [A]; omega
  let f (i : ℕ) := C (t+i)
  have hB := bandOfEnvelope hc m (by omega) N hN
  change ∀ n, N+2*m+1≤ n →
    (Finset.range t).image (fun a => C a n)=Finset.Ico (n+1-m) (n+m) at hB
  have ht : 0< t := by dsimp [t]; omega
  have fin (i : ℕ) (_ : i≤2) : Function.Involutive (f i) :=
    rowInvolutive hc (t+i)
  have sp (i : ℕ) (hi : i≤2) (n : ℕ) (hn : A≤ n) :
      f i (n+Aper)=f i n+Aper :=
    hsh (t+i) (by omega) n (by dsimp [A] at hn; omega)
  have inn (i : ℕ) (_ : i≤2) (n : ℕ) (hn : A≤ n) : n+m≤ f i n ∨ f i n+m≤ n := by
    by_contra! h
    have hm0 : f i n ∈ Finset.Ico (n+1-m) (n+m) :=
      Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    rw [← hB n (by omega)] at hm0
    obtain ⟨a,ha,hv⟩ := Finset.mem_image.mp hm0
    have hh := (hc.2 (t+i) n (by omega) (by dsimp [A] at hn; omega)).1.1
    exact hh a (by have := Finset.mem_range.mp ha; omega) hv
  have out (i : ℕ) (hi : i≤2) (n : ℕ) (hn : A≤ n) : f i n≤ n+m+i := by
    have disj : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases disj with hi'|hi'|hi' <;> subst i
    · have h := h1 n (by dsimp [A] at hn; omega)
      change C (t+0) n ≤ n+(m+0) at h
      simpa [f] using h
    · have h := h2 n (by dsimp [A] at hn; omega)
      change C (t+1) n ≤ n+(m+1) at h
      simpa [f,Nat.add_assoc] using h
    · have h := h3 n (by dsimp [A] at hn; omega)
      change C (t+2) n ≤ n+(m+2) at h
      simpa [f,Nat.add_assoc] using h
  have dis (i j : ℕ) (hij : i< j) (_ : j≤2) (n : ℕ) (_ : A≤ n) :
      f i n≠f j n := by
    intro he
    have h := columnInjective hc n he
    omega
  have gre (i : ℕ) (_ : i≤2) (x y : ℕ) (hx : A≤ x) (hxy : x+m≤ y) (hy : y< f i x) :
      (∃ j< i,f j x=y) ∨ f i y< x := by
    by_contra! hbad
    have ha : y ∈ avail C (t+i) x := by
      refine ⟨?_,?_⟩
      · intro a ha hv
        by_cases hat : a< t
        · have he : y ∈ (Finset.range t).image (fun a => C a x) :=
            Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr hat,hv⟩
          rw [hB x (by omega)] at he
          have hh := (Finset.mem_Ico.mp he).2
          omega
        · let j := a-t
          have hja : t+j=a := by dsimp [j]; omega
          have hj : j< i := by omega
          apply hbad.1 j hj
          change C (t+j) x=y
          rwa [hja]
      · intro b hb ev
        have hh := congrArg (C (t+i)) ev
        rw [rowInvolutive hc (t+i) b] at hh
        change b=f i y at hh
        omega
    have hmin := (hc.2 (t+i) x (by omega) (by dsimp [A] at hx; omega)).2 ha
    change y< C (t+i) x at hy
    omega
  refine ⟨A,Aper,hP,liftBandFrame m A Aper 2 (by omega) hP f fin sp inn out dis gre,?_⟩
  intro i hi n hn
  exact intTail_agree (f i) A Aper (sp i hi) n hn

/-- The exact official H2 conclusion, assuming the independent integer
matching statement for even band widths. Thus no eventual-period,
two-sided-model, or discarded-prefix premise remains to be supplied. -/
theorem exactH2_of_evenFrame
    (evenFrame : ∀ (m P : ℕ) (F : ℕ→ℤ→ℤ),
      1< m → m%2=0 → 0< P → BandFrame m P F 2 → ∀ x, F 2 x≤ x+(m:ℤ)+1)
    {C : ℕ→ℕ→ℕ} (hc : Complete C) (k : ℕ) (hk : 2≤ k)
    (hEnv : ∃ N, ∀ a<8*k-1, ∀ j, N≤ C a j → C a j< j+4*k) :
    ∃ B, ∀ j, B≤ C (8*k-1+1+1) j → C (8*k-1+1+1) j≤ j+(4*k+1) := by
  let m := 4*k
  have hm : 1< m := by dsimp [m]; omega
  have heven : m%2=0 := by dsimp [m]; omega
  have hr : 2*m-1=8*k-1 := by dsimp [m]; omega
  have htail : 2*m-1+2=8*k-1+1+1 := by omega
  obtain ⟨A,P,hP,hFrame,hagree⟩ := recoverBandFrame hc m hm (by rwa [hr])
  have hw := evenFrame m P _ hm heven hP hFrame
  refine ⟨A+(8*k-1+1+1)+2,?_⟩
  intro j hj
  have hg := rowBound hc (8*k-1+1+1) j
  have hA := hagree 2 (by omega) j (by omega)
  have hwj := hw (j:ℤ)
  rw [hA,htail] at hwj
  dsimp [m] at hwj
  omega

end ThirdOneLucky

namespace ThirdOneLucky

def orbit (u : ℤ→ℤ) (x : ℤ) : ℕ→ℤ
  | 0 => x
  | n+1 => u (orbit u x n)

theorem orbit_join (u : ℤ→ℤ) (x : ℤ) (i k : ℕ) :
    orbit u (orbit u x i) k = orbit u x (i+k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.add_succ]
    change u (orbit u (orbit u x i) k)=u (orbit u x (i+k))
    rw [ih]

theorem sameRem_iff (x y P : ℤ) :
    x%P=y%P ↔ ∃ j : ℤ, x=y+j*P := by
  constructor
  · intro h
    have ex := Int.emod_add_ediv_mul x P
    have ey := Int.emod_add_ediv_mul y P
    refine ⟨x/P-y/P,?_⟩
    rw [sub_mul]
    omega
  · rintro ⟨j,rfl⟩
    rw [mul_comm j P,Int.add_mul_emod_self_left]

theorem repeatRem (x : ℕ→ℤ) (P : ℕ) (hP : 0< P) :
    ∃ i j, i< j ∧ x i%(P:ℤ)=x j%(P:ℤ) := by
  let sig (i : ℕ) : Fin P := ⟨(x i%(P:ℤ)).toNat, by
    have e : (((x i%(P:ℤ)).toNat):ℤ)=x i%(P:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have h := Int.emod_lt_of_pos (x i) (by omega : 0<(P:ℤ))
    omega⟩
  have hn := not_injective_infinite_finite sig
  obtain ⟨i,j,h,he⟩ := Function.not_injective_iff.mp hn
  have hv := congrArg Fin.val h
  change (x i%(P:ℤ)).toNat=(x j%(P:ℤ)).toNat at hv
  have e1 := Int.emod_nonneg (x i) (by omega : (P:ℤ)≠0)
  have e2 := Int.emod_nonneg (x j) (by omega : (P:ℤ)≠0)
  have hrem : x i%(P:ℤ)=x j%(P:ℤ) := by omega
  rcases lt_or_gt_of_ne he with e|e
  · exact ⟨i,j,e,hrem⟩
  · exact ⟨j,i,e,hrem.symm⟩

theorem commPeriod (u : ℤ→ℤ) (P : ℤ)
    (hu : ∀ x, u (x+P)=u x+P) (x q : ℤ) :
    u (x+q*P)=u x+q*P := by
  have h : Function.Periodic (fun z => u z-z) P := by
    intro z
    change u (z+P)-(z+P)=u z-z
    rw [hu]
    omega
  have he : u (x+q*P)-(x+q*P)=u x-x := by
    simpa using h.int_mul q x
  omega

/-- Forward closure suffices for equality on a periodic set when the
translation-equivariant state map is injective. -/
theorem periodicForwardFix
    (u : ℤ→ℤ) (P : ℕ) (hP : 0< P) (hinj : Function.Injective u)
    (hu : ∀ x, u (x+(P:ℤ))=u x+P)
    (L : ℤ→Bool) (hL : Function.Periodic L (P:ℤ))
    (hf : ∀ x, L x=true → L (u x)=true) :
    ∀ x, L (u x)=L x := by
  have cancel (x y : ℤ) (he : (u x)%(P:ℤ)=(u y)%(P:ℤ)) :
      x%(P:ℤ)=y%(P:ℤ) := by
    obtain ⟨q,hq⟩ := (sameRem_iff _ _ _).mp he
    have e : u x=u (y+q*(P:ℤ)) := by rw [commPeriod u _ hu]; exact hq
    exact (sameRem_iff _ _ _).mpr ⟨q,hinj e⟩
  intro x
  by_cases hx : L x=true
  · rw [hx]
    exact hf x hx
  · have hxf : L x=false := by cases he : L x <;> simp_all
    rw [hxf]
    by_contra! hh
    have hux : L (u x)=true := by cases he : L (u x) <;> simp_all
    obtain ⟨i,j,hij,hres⟩ := repeatRem (orbit u x) P hP
    let k := j-i
    have hk : 0< k := by dsimp [k]; omega
    have e : i+k=j := by dsimp [k]; omega
    rw [←e] at hres
    have ctr (a : ℕ) :
        orbit u x a%(P:ℤ)=orbit u x (a+k)%(P:ℤ) →
        x%(P:ℤ)=orbit u x k%(P:ℤ) := by
      induction a with
      | zero => intro z; simpa [orbit] using z
      | succ a ih =>
        intro z
        rw [show (a+1)+k=(a+k)+1 by omega,orbit,orbit] at z
        exact ih (cancel _ _ z)
    obtain ⟨q,hq⟩ := (sameRem_iff _ _ _).mp (ctr i hres)
    have after : ∀ j, L (orbit u x (j+1))=true := by
      intro j
      induction j with
      | zero => exact hux
      | succ j ih => exact hf _ ih
    have happ := after (k-1)
    rw [show k-1+1=k by omega] at happ
    have hper : L (orbit u x k + q*(P:ℤ))=L (orbit u x k) := by
      simpa using hL.int_mul q (orbit u x k)
    rw [←hq,hxf,happ] at hper
    contradiction

/-- A strictly descending orbit has a finite positive winding segment
modulo any positive spatial period, without assuming that the orbit itself
lies in a phase-periodic subset. -/
theorem closingSegment (u : ℤ→ℤ) (P : ℕ) (hP : 0< P)
    (hu : ∀ x, u x < x) (x : ℤ) :
    ∃ i k : ℕ, 0< k ∧ ∃ w : ℤ, 0< w ∧
      orbit u x i = orbit u (orbit u x i) k+w*(P:ℤ) := by
  obtain ⟨i,j,hij,hres⟩ := repeatRem (orbit u x) P hP
  let k := j-i
  have hk : 0< k := by dsimp [k]; omega
  have e : i+k=j := by dsimp [k]; omega
  obtain ⟨w,hw⟩ := (sameRem_iff _ _ _).mp hres
  rw [←e,←orbit_join] at hw
  have drops (z : ℤ) (r : ℕ) : orbit u z (r+1)< z := by
    induction r with
    | zero => exact hu z
    | succ r ih => exact lt_trans (hu (orbit u z (r+1))) ih
  have hdrop := drops (orbit u x i) (k-1)
  rw [show k-1+1=k by omega] at hdrop
  have hw0 : 0< w := by
    by_contra! hn
    have hq : w*(P:ℤ)≤0 := mul_nonpos_of_nonpos_of_nonneg hn (by omega)
    omega
  exact ⟨i,k,hk,w,hw0,hw⟩


end ThirdOneLucky

namespace ThirdOneLucky

def compF (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : ℤ :=
  if F 0 x=x+m then x-m else x+m

def longG (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : Bool :=
  decide (F 1 x=x+(m:ℤ)+1)

theorem outerNeg {m P s : ℕ} {F : ℕ→ℤ→ℤ} (h : BandFrame m P F s)
    (i : ℕ) (hi : i≤ s) (x : ℤ) : x≤ F i x+(m:ℤ)+i := by
  have hr := h.outer i hi (F i x)
  rwa [h.inv i hi x] at hr

theorem firstPair {m P s : ℕ} {F : ℕ→ℤ→ℤ} (h : BandFrame m P F s) (x : ℤ) :
    (F 0 x=x+m ∧ compF m F x=x-m) ∨ (F 0 x=x-m ∧ compF m F x=x+m) := by
  have h0 := h.inner 0 (by omega) x
  have h1 := h.outer 0 (by omega) x
  have h2 := outerNeg h 0 (by omega) x
  by_cases he : F 0 x=x+m
  · exact Or.inl ⟨he,by simp [compF,he]⟩
  · exact Or.inr ⟨by omega,by simp [compF,he]⟩

theorem compInv {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (h : BandFrame m P F s) :
    Function.Involutive (compF m F) := by
  intro x
  rcases firstPair h x with ⟨hf,hc⟩|⟨hf,hc⟩
  · rw [hc]
    rcases firstPair h (x-m) with ⟨hF,hC⟩|⟨hF,hC⟩
    · have e := h.inv 0 (by omega) (x-m)
      have e' : F 0 (x-m)=x := by omega
      rw [e',hf] at e
      omega
    · omega
  · rw [hc]
    rcases firstPair h (x+m) with ⟨hF,hC⟩|⟨hF,hC⟩
    · omega
    · have e := h.inv 0 (by omega) (x+m)
      have e' : F 0 (x+m)=x := by omega
      rw [e',hf] at e
      omega

theorem compShift {m P s : ℕ} {F : ℕ→ℤ→ℤ} (h : BandFrame m P F s) (x : ℤ) :
    compF m F (x+(P:ℤ))=compF m F x+P := by
  unfold compF
  rw [h.shift 0 (by omega)]
  by_cases q : F 0 x=x+m
  · have e : F 0 x+(P:ℤ)=x+P+m := by omega
    rw [if_pos q,if_pos e]
    omega
  · have e : ¬F 0 x+(P:ℤ)=x+P+m := by omega
    rw [if_neg q,if_neg e]
    omega

theorem secondCases {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    F 1 x=x+m ∨ F 1 x=x-m ∨ F 1 x=x+(m:ℤ)+1 ∨ F 1 x=x-(m:ℤ)-1 := by
  have h0 := h.inner 1 hs x
  have h1 := h.outer 1 hs x
  have h2 := outerNeg h 1 hs x
  omega

theorem longForward (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) :
    longG m F x=true ↔ F 1 x=x+(m:ℤ)+1 := by simp [longG]

theorem longBackward {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    longG m F (x-(m:ℤ)-1)=true ↔ F 1 x=x-(m:ℤ)-1 := by
  rw [longForward]
  have e : x-(m:ℤ)-1+(m:ℤ)+1=x := by omega
  rw [e]
  constructor
  · intro hx
    have hh := h.inv 1 hs (x-(m:ℤ)-1)
    rwa [hx] at hh
  · intro hx
    rw [← hx,h.inv 1 hs x]

theorem secondFormula {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    F 1 x = if longG m F x then x+(m:ℤ)+1
      else if longG m F (x-(m:ℤ)-1) then x-(m:ℤ)-1 else compF m F x := by
  by_cases a : longG m F x=true
  · simpa [a] using (longForward m F x).mp a
  by_cases b : longG m F (x-(m:ℤ)-1)=true
  · simpa [a,b] using (longBackward hs h x).mp b
  simp only [if_neg a,if_neg b]
  have ha : F 1 x≠x+(m:ℤ)+1 := fun e => a ((longForward m F x).mpr e)
  have hb : F 1 x≠x-(m:ℤ)-1 := fun e => b ((longBackward hs h x).mpr e)
  have hc := h.distinct 0 1 (by omega) hs x
  have hd := firstPair h x
  have h2 := secondCases hs h x
  omega

theorem secondLongDisjoint {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    ¬ (longG m F x=true ∧ longG m F (x-(m:ℤ)-1)=true) := by
  rintro ⟨h1,h2⟩
  have e1 := (longForward m F x).mp h1
  have e2 := (longBackward hs h x).mp h2
  omega

theorem longGPeriod {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) : Function.Periodic (longG m F) (P:ℤ) := by
  intro x
  unfold longG
  rw [h.shift 1 hs]
  apply decide_eq_decide.mpr
  omega

theorem compLongForward {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) (hx : longG m F x=true) :
    longG m F (compF m F x-(m:ℤ)-1)=true := by
  have greedyNoPair (u v : ℤ) (hc : compF m F u=v) (huv : u< v)
      (hu : longG m F u=true) (hv : longG m F v=true) : False := by
    have hF := firstPair h u
    have h1 := (longForward m F u).mp hu
    have h2 := (longForward m F v).mp hv
    rcases h.greedy 1 hs u v (by omega) (by omega) with ⟨j,hj,hF'⟩|hshort
    · have hj0 : j=0 := by omega
      rw [hj0] at hF'
      omega
    · omega
  let y := compF m F x
  have hyx : compF m F y=x := compInv hm h x
  have hxz := (longForward m F x).mp hx
  have hxc := firstPair h x
  have yne : y≠x := by dsimp [y]; omega
  have ynL : ¬longG m F y=true := by
    intro hy
    rcases lt_or_gt_of_ne yne with hl|hl
    · exact greedyNoPair y x hyx hl hy hx
    · exact greedyNoPair x y rfl hl hx hy
  change longG m F (y-(m:ℤ)-1)=true
  by_contra hn
  have hyf := secondFormula hs h y
  rw [if_neg ynL,if_neg hn,hyx] at hyf
  have he := h.inv 1 hs y
  rw [hyf,hxz] at he
  dsimp [y] at he
  omega

/-- Translation-equivariant injectivity upgrades the one-sided greedy
constraint to the full conservation identity for long starts. -/
theorem compLongConserved {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 1≤ s) (h : BandFrame m P F s) (x : ℤ) :
    longG m F (compF m F x-(m:ℤ)-1) = longG m F x := by
  let W := fun x => compF m F x-(m:ℤ)-1
  have hi : Function.Injective W := by
    intro a b hh
    apply (compInv hm h).injective
    change compF m F a-(m:ℤ)-1=compF m F b-(m:ℤ)-1 at hh
    omega
  have hw : ∀ x, W (x+(P:ℤ))=W x+P := by
    intro x
    unfold W
    rw [compShift h]
    omega
  exact periodicForwardFix W P hP hi hw (longG m F) (longGPeriod hs h)
    (compLongForward hm hs h) x


end ThirdOneLucky

namespace ThirdOneLucky

def nextShort (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : ℤ :=
  if longG m F x then compF m F x else x+(m:ℤ)+1

def prevShort (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : ℤ :=
  if longG m F (x-(m:ℤ)-1) then compF m F x else x-(m:ℤ)-1

theorem shortInv {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 1≤ s) (h : BandFrame m P F s) (x : ℤ) :
    prevShort m F (nextShort m F x)=x ∧ nextShort m F (prevShort m F x)=x := by
  constructor
  · by_cases he : longG m F x=true
    · have e := compLongConserved hm hP hs h x
      unfold nextShort prevShort
      rw [if_pos he,if_pos (e.trans he),compInv hm h x]
    · unfold nextShort prevShort
      rw [if_neg he,show x+(m:ℤ)+1-(m:ℤ)-1=x by omega,if_neg he]
  · by_cases he : longG m F (x-(m:ℤ)-1)=true
    · have e := compLongConserved hm hP hs h (compF m F x)
      rw [compInv hm h x] at e
      unfold nextShort prevShort
      rw [if_pos he,if_pos (e.symm.trans he),compInv hm h x]
    · unfold nextShort prevShort
      rw [if_neg he,if_neg he]
      omega

theorem nextShortPeriod {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    nextShort m F (x+(P:ℤ))=nextShort m F x+P := by
  have e := longGPeriod hs h x
  unfold nextShort
  rw [e,compShift h]
  split_ifs <;> omega

theorem nextShortFree {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    F 0 x≠nextShort m F x ∧ F 1 x≠nextShort m F x ∧
      (nextShort m F x=x+m ∨ nextShort m F x=x-m ∨ nextShort m F x=x+(m:ℤ)+1) := by
  have hh := firstPair h x
  unfold nextShort
  by_cases he : longG m F x=true
  · rw [if_pos he]
    have h1 := (longForward m F x).mp he
    omega
  · rw [if_neg he]
    have he1 : F 1 x≠x+(m:ℤ)+1 := fun e => he ((longForward m F x).mpr e)
    omega

theorem nextShortSquare {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 1≤ s) (h : BandFrame m P F s) (x : ℤ) :
    x< nextShort m F (nextShort m F x) := by
  by_cases he : longG m F x=true
  · have e : nextShort m F x=compF m F x := by unfold nextShort; rw [if_pos he]
    have hv : ¬longG m F (compF m F x)=true := fun hz =>
      secondLongDisjoint hs h _ ⟨hz,(compLongConserved hm hP hs h x).trans he⟩
    have f0 := firstPair h x
    rw [e]
    unfold nextShort
    rw [if_neg hv]
    omega
  · have e : nextShort m F x=x+(m:ℤ)+1 := by unfold nextShort; rw [if_neg he]
    have f0 := (nextShortFree hm hs h (nextShort m F x)).2.2
    omega

theorem thirdUsesShort {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 2≤ s) (h : BandFrame m P F s) (x : ℤ)
    (hup : F 2 x≤ x+(m:ℤ)+1) (hlo : x≤ F 2 x+(m:ℤ)+1) :
    F 2 x=nextShort m F x ∨ nextShort m F (F 2 x)=x := by
  have inn := h.inner 2 hs x
  have h0 := h.distinct 0 2 (by omega) hs x
  have h1 := h.distinct 1 2 (by omega) hs x
  have f1 := firstPair h x
  have ex :
      (F 2 x=x+m ∨ F 2 x=x-m) ∨ F 2 x=x+(m:ℤ)+1 ∨ F 2 x=x-(m:ℤ)-1 := by omega
  rcases ex with hup|hu|hl
  · have same : F 2 x=compF m F x := by omega
    by_cases he : longG m F x=true
    · left
      simpa [nextShort,he] using same
    · have he' : longG m F (x-(m:ℤ)-1)=true := by
        by_contra hz
        have e := secondFormula (by omega) h x
        rw [if_neg he,if_neg hz,←same] at e
        exact h1 e
      have hc := compLongConserved hm hP (by omega) h (compF m F x)
      rw [compInv hm h x] at hc
      have e := hc.symm.trans he'
      right
      rw [same,nextShort,if_pos e,compInv hm h x]
  · have he : ¬longG m F x=true := fun e => h1 (((longForward m F x).mp e).trans hu.symm)
    left
    simpa [nextShort,he] using hu
  · have he' : ¬longG m F (x-(m:ℤ)-1)=true := fun e =>
      h1 (((longBackward (by omega) h x).mp e).trans hl.symm)
    right
    rw [hl,nextShort,if_neg he']
    omega

def longH (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : Bool :=
  decide (F 2 x=x+(m:ℤ)+2)

def jumpLong (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) :=
  nextShort m F x-(m:ℤ)-2

theorem longHForward (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) :
    longH m F x=true ↔ F 2 x=x+(m:ℤ)+2 := by simp [longH]

theorem forceLongBackward {m P s : ℕ} {F : ℕ→ℤ→ℤ}
    (hm : 0< m) (hP : 0< P) (hs : 2≤ s) (h : BandFrame m P F s) (x : ℤ)
    (hx : longH m F x=true) :
    F 2 (nextShort m F x)=jumpLong m F x := by
  let y := nextShort m F x
  have fx := (longHForward m F x).mp hx
  have fr := nextShortFree hm (by omega) h x
  change F 0 x≠y ∧ F 1 x≠y ∧ (y=x+m ∨ y=x-m ∨ y=x+(m:ℤ)+1) at fr
  have fre (i : ℕ) (hi : i<2) : F i x≠y := by
    have he : i=0 ∨ i=1 := by omega
    rcases he with e|e <;> subst i
    · exact fr.1
    · exact fr.2.1
  have bak (i : ℕ) (hi : i<2) : F i y≠x := by
    intro he
    have hh := h.inv i (by omega) y
    rw [he] at hh
    exact fre i hi hh
  have hit : F 2 y < x := by
    by_cases he : x< y
    · rcases h.greedy 2 hs x y (by omega) (by omega) with ⟨i,hi,hf⟩|hshort
      · exact False.elim (fre i hi hf)
      · exact hshort
    · by_contra! hyl
      have hne : F 2 y≠x := by
        intro he'
        have e := h.inv 2 hs y
        rw [he',fx] at e
        omega
      rcases h.greedy 2 hs y x (by omega) (by omega) with ⟨i,hi,hf⟩|hshort
      · exact False.elim (bak i hi hf)
      · omega
  have w0 : x< nextShort m F y := nextShortSquare hm hP (by omega) h x
  have hEq : F 2 y=y-(m:ℤ)-2 := by
    have hOut := outerNeg h 2 hs y
    by_contra! hn
    have u : F 2 y ≤ y+(m:ℤ)+1 := by omega
    have l : y≤ F 2 y+(m:ℤ)+1 := by omega
    rcases thirdUsesShort hm hP hs h y u l with he|he
    · omega
    · have hi := (shortInv hm hP (by omega) h (F 2 y)).1
      rw [he] at hi
      have hx' := (shortInv hm hP (by omega) h x).1
      change prevShort m F y=x at hx'
      omega
  exact hEq

theorem longHConserved {m P s : ℕ} {F : ℕ→ℤ→ℤ}
    (hm : 0< m) (hP : 0< P) (hs : 2≤ s) (h : BandFrame m P F s) (x : ℤ) :
    longH m F (jumpLong m F x)=longH m F x := by
  have hinj : Function.Injective (jumpLong m F) := by
    intro a b hab
    have hc : nextShort m F a=nextShort m F b := by unfold jumpLong at hab; omega
    have hh := congrArg (prevShort m F) hc
    rwa [(shortInv hm hP (by omega) h a).1,(shortInv hm hP (by omega) h b).1] at hh
  have hper : ∀ x, jumpLong m F (x+(P:ℤ))=jumpLong m F x+P := by
    intro x
    unfold jumpLong
    rw [nextShortPeriod (by omega) h]
    omega
  have hd : Function.Periodic (longH m F) (P:ℤ) := by
    intro x
    unfold longH
    rw [h.shift 2 hs]
    exact decide_eq_decide.mpr (by omega)
  apply periodicForwardFix (jumpLong m F) P hP hinj hper (longH m F) hd _ x
  intro a ha
  have e := forceLongBackward hm hP hs h a ha
  have ee := congrArg (F 2) e
  rw [h.inv 2 hs (nextShort m F a)] at ee
  apply (longHForward m F _).mpr
  unfold jumpLong at ee ⊢
  omega


end ThirdOneLucky

namespace ThirdOneLucky

def repairH (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : ℤ :=
  if longH m F x then nextShort m F x
  else if longH m F (x-(m:ℤ)-2) then prevShort m F x
  else F 2 x

def colorH (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : Bool :=
  decide (repairH m F x=nextShort m F x)

theorem longHBack {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 2≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    longH m F (x-(m:ℤ)-2)=true ↔ F 2 x=x-(m:ℤ)-2 := by
  rw [longHForward,show x-(m:ℤ)-2+(m:ℤ)+2=x by omega]
  constructor
  · intro e
    have e' := h.inv 2 hs (x-(m:ℤ)-2)
    rwa [e] at e'
  · intro e
    rw [←e,h.inv 2 hs x]

theorem repairInv {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P) (hs : 2≤ s)
    (h : BandFrame m P F s) : Function.Involutive (repairH m F) := by
  intro x
  by_cases x0 : longH m F x=true
  · have e0 : repairH m F x=nextShort m F x := by simp [repairH,x0]
    have e1 : longH m F (nextShort m F x-(m:ℤ)-2)=true :=
      (longHConserved hm hP hs h x).trans x0
    have e2 : ¬longH m F (nextShort m F x)=true := by
      intro z
      have h1 := (longHForward m F _).mp z
      have h2 := (longHBack hs h _).mp e1
      omega
    rw [e0,repairH,if_neg e2,if_pos e1,(shortInv hm hP (by omega) h x).1]
  · by_cases x1 : longH m F (x-(m:ℤ)-2)=true
    · have e0 : repairH m F x=prevShort m F x := by simp [repairH,x0,x1]
      have e1 : nextShort m F (prevShort m F x)=x := (shortInv hm hP (by omega) h x).2
      have c := longHConserved hm hP hs h (prevShort m F x)
      change longH m F (nextShort m F (prevShort m F x)-(m:ℤ)-2)=_ at c
      rw [e1] at c
      have e2 := c.symm.trans x1
      rw [e0,repairH,if_pos e2,e1]
    · have ex0 : repairH m F x=F 2 x := by simp [repairH,x0,x1]
      have e0 : F 2 x≠x+(m:ℤ)+2 := fun he=> x0 ((longHForward m F x).mpr he)
      have e1 : F 2 x≠x-(m:ℤ)-2 := fun he=> x1 ((longHBack hs h x).mpr he)
      have y0 : ¬longH m F (F 2 x)=true := by
        intro hz
        have hh := (longHForward m F _).mp hz
        rw [h.inv 2 hs x] at hh
        exact e1 (by omega)
      have y1 : ¬longH m F (F 2 x-(m:ℤ)-2)=true := by
        intro hz
        have hh := (longHBack hs h _).mp hz
        rw [h.inv 2 hs x] at hh
        exact e0 (by omega)
      rw [ex0,repairH,if_neg y0,if_neg y1,h.inv 2 hs x]

theorem repairShort {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P) (hs : 2≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    repairH m F x=nextShort m F x ∨ nextShort m F (repairH m F x)=x := by
  by_cases x0 : longH m F x=true
  · left; simp [repairH,x0]
  by_cases x1 : longH m F (x-(m:ℤ)-2)=true
  · right; simpa [repairH,x0,x1] using (shortInv hm hP (by omega) h x).2
  have e0 : F 2 x≠x+(m:ℤ)+2 := fun he=> x0 ((longHForward m F x).mpr he)
  have e1 : F 2 x≠x-(m:ℤ)-2 := fun he=> x1 ((longHBack hs h x).mpr he)
  have up := h.outer 2 hs x
  have lo := outerNeg h 2 hs x
  simpa [repairH,x0,x1] using thirdUsesShort hm hP hs h x (by omega) (by omega)

theorem colorHFlip {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P) (hs : 2≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    colorH m F (nextShort m F x)= !(colorH m F x) := by
  let U := nextShort m F
  let H := repairH m F
  have injective : Function.Injective U := by
    intro a b hh
    have hh' := congrArg (prevShort m F) hh
    exact ((shortInv hm hP (by omega) h a).1).symm.trans
      (hh'.trans ((shortInv hm hP (by omega) h b).1))
  have invh : Function.Involutive H := repairInv hm hP hs h
  have hh0 : ∀ y, H y=U y ∨ U (H y)=y := repairShort hm hP hs h
  have hu := nextShortSquare hm hP (by omega) h x
  change x< U (U x) at hu
  unfold colorH
  change decide (H (U x)=U (U x))= !(decide (H x=U x))
  by_cases hx : H x=U x
  · have e : H (U x)=x := by rw [←hx,invh x]
    have ne : H (U x)≠U (U x) := by omega
    simp [ne,hx]
  · have e : H (U x)=U (U x) := by
      rcases hh0 (U x) with h1|h2
      · exact h1
      · have he : H (U x)=x := injective h2
        have hf := congrArg H he
        rw [invh (U x)] at hf
        exact False.elim (hx hf.symm)
    simp [hx,e]

theorem longColor {m : ℕ} {F : ℕ→ℤ→ℤ} {x : ℤ} (hx : longH m F x=true) :
    colorH m F x=true := by simp [colorH,repairH,hx]


end ThirdOneLucky


namespace ThirdOneLucky

/-- A path with bounded forward jumps cannot cross an interval without entering
its first `d` sites, even if some steps go backwards. -/
theorem firstCross (x : ℕ → ℤ) (n : ℕ) (a : ℤ)
    (hstart : x 0 < a) (hend : a ≤ x n) :
    ∃ i < n, x i < a ∧ a ≤ x (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a ≤ x n
    · obtain ⟨i, hi, hib, hia⟩ := ih h
      exact ⟨i, by omega, hib, hia⟩
    · exact ⟨n, by omega, by omega, hend⟩

/-- Shift the test level to the single period immediately after the start. -/
theorem periodRepresentative (a b P : ℤ) (hP : 0 < P) :
    ∃ q : ℤ, b < a + q * P ∧ a + q * P ≤ b + P := by
  let t := a - (b + 1)
  have hmod0 := Int.emod_nonneg t (by omega : P ≠ 0)
  have hmodP := Int.emod_lt_of_pos t hP
  have heq := Int.emod_add_ediv_mul t P
  refine ⟨-(t / P), ?_⟩
  rw [neg_mul]
  dsimp [t] at heq hmod0 hmodP ⊢
  omega

theorem anti_period2 (f : ℤ → Bool) (q : ℤ)
    (hf : ∀ x, f (x + q) = !(f x)) : Function.Periodic f (2 * q) := by
  intro x
  rw [show x + 2 * q = x + q + q by omega, hf, hf]
  cases f x <;> rfl

/-- A one-turn walk through true sites with forward jumps at most two,
in an antiperiodic coloring, rules out adjacent true sites everywhere. -/
theorem noAdjacentTrue (q : ℤ) (hq : 0 < q) (f : ℤ → Bool)
    (hf : ∀ a, f (a + q) = !(f a))
    (g : ℕ → ℤ) (n : ℕ)
    (hc : ∀ i ≤ n, f (g i) = true)
    (hs : ∀ i < n, g (i + 1) ≤ g i + 2)
    (ht : g 0 + 2 * q ≤ g n) :
    ∀ a, ¬ (f a = true ∧ f (a + 1) = true) := by
  intro a ha
  have hp := anti_period2 f q hf
  obtain ⟨k, hkl, hkr⟩ := periodRepresentative (a + q) (g 0) (2 * q) (by omega)
  let b := a + q + k * (2 * q)
  have hb0 : f b = false := by
    change f (a + q + k * (2 * q)) = false
    have hh : f (a + q + k * (2*q)) = f (a+q) := by
      simpa using hp.int_mul k (a + q)
    rw [hh, hf, ha.1]
    rfl
  have hb1 : f (b + 1) = false := by
    have hh : f (a + 1 + q + k * (2*q)) = f (a+1+q) := by
      simpa using hp.int_mul k (a + 1 + q)
    rw [show b + 1 = a + 1 + q + k * (2 * q) by dsimp [b]; omega,
      hh, hf, ha.2]
    rfl
  obtain ⟨i, hi, hbl, hbr⟩ := firstCross g n b hkl (by omega)
  have hh := hs i hi
  have hv := hc (i+1) (by omega)
  have hd : g (i+1) = b ∨ g (i+1) = b+1 := by omega
  rcases hd with hd | hd
  · rw [hd, hb0] at hv
    contradiction
  · rw [hd, hb1] at hv
    contradiction

/-- Third-row two-winding obstruction. The first profile supplies a required
unit step at two vacant levels. The second profile's antiperiodicity
makes the corresponding unit step impossible. -/
theorem two_winding_conflict
    (Q N : ℤ) (hQ : 0 < Q) (hN : 0 < N)
    (l f : ℤ → Bool) (hl : Function.Periodic l N)
    (hf : ∀ v, f (v + Q) = !(f v))
    (h g : ℕ → ℤ) (n : ℕ)
    (hc : ∀ i ≤ n, f (g i) = true)
    (hstep : ∀ i < n, h (i+1) ≤ h i + 1)
    (gstep : ∀ i < n, g (i+1) ≤ g i + 2)
    (htotal : h 0 + N ≤ h n)
    (gtotal : g 0 + 2*Q ≤ g n)
    (holes : ∃ a, l a = false ∧ l (a + 1) = false)
    (exchange : ∀ i < n, l (h i) = false → l (h (i+1)) = false →
       h (i+1) = h i + 1 → g (i+1) = g i + 1) : False := by
  obtain ⟨a, ha0, ha1⟩ := holes
  obtain ⟨k, hk0, hk1⟩ := periodRepresentative (a + 1) (h 0) N hN
  let b := a + 1 + k * N
  obtain ⟨i, hi, hx0, hx1⟩ := firstCross h n b hk0 (by omega)
  have hs := hstep i hi
  have he0 : h i = b - 1 := by omega
  have he1 : h (i+1) = b := by omega
  have hl0 : l (h i) = false := by
    have hh : l (a + k * N) = l a := by simpa using hl.int_mul k a
    rw [he0, show b - 1 = a + k * N by dsimp [b]; omega, hh]
    exact ha0
  have hl1 : l (h (i+1)) = false := by
    have hh : l (a + 1 + k * N) = l (a+1) := by simpa using hl.int_mul k (a+1)
    rw [he1, show b = a + 1 + k * N by rfl, hh]
    exact ha1
  have hunit := exchange i hi hl0 hl1 (by omega)
  have hf0 := hc i (by omega)
  have hf1 := hc (i+1) (by omega)
  rw [hunit] at hf1
  exact noAdjacentTrue Q hQ f hf g n hc gstep gtotal (g i) ⟨hf0, hf1⟩

end ThirdOneLucky

namespace ThirdOneLucky

def indicator (b : Bool) : ℤ := if b then 1 else 0

def charge (a : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | i+1 => charge a i + indicator (a i)

theorem cycleHasShort
    (r : ℕ) (hr : 0< r) (M N P w : ℤ)
    (hM : M=2*(r:ℤ)) (hN : N=M+1) (hP : P=2*M*N) (hw : 0< w)
    (x : ℕ→ℤ) (n : ℕ) (a : ℕ→Bool) (p : ℤ→Bool)
    (hp : ∀ z, p (z+M)= !(p z))
    (hopp : ∀ i< n, a i=true → p (x i)=true)
    (hstep : ∀ i< n, a i=true → x (i+1)=x i-2*N)
    (hclose : x 0=x n+w*P) :
    ∃ i< n, a i=false := by
  by_contra! hf
  have hall (i : ℕ) (hi : i< n) : a i=true := by
    have hh := hf i hi
    cases he : a i
    · exact False.elim (hh he)
    · rfl
  have run : ∀ i≤ n, x i=x 0-(i:ℤ)*(2*N) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [hstep i (by omega) (hall i (by omega)), ih (by omega)]
      rw [Nat.cast_succ]
      ring
  have hn := run n le_rfl
  have hp0 : (n:ℤ)*(2*N)=(w*M)*(2*N) := by
    rw [hP] at hclose
    calc
      (n:ℤ)*(2*N)=x 0-x n := by omega
      _ = w*(2*M*N) := by omega
      _=(w*M)*(2*N) := by ring
  have hn0 : (n:ℤ)=w*M := mul_right_cancel₀ (by omega : (2*N:ℤ)≠0) hp0
  have hwm : M≤ w*M := by
    have h := mul_nonneg (by omega : 0≤ w-1) (by omega : 0≤ M)
    nlinarith only [h]
  have hrn : r< n := by omega
  have hc := run r (by omega)
  have ha : p (x r)=true := hopp r hrn (hall r hrn)
  have hb : p (x 0)=true := hopp 0 (by omega) (hall 0 (by omega))
  have hep : x r = x 0-M+(-(r:ℤ))*(2*M) := by
    rw [hc,hN,hM]
    ring
  have period := anti_period2 p M hp
  have hper : p (x r)=p (x 0-M) := by
    rw [hep]
    simpa using period.int_mul (-(r:ℤ)) (x 0-M)
  have hflip := hp (x 0-M)
  rw [show x 0-M+M=x 0 by omega,hb,←hper,ha] at hflip
  contradiction

/-- Discrete winding part in its original (backwards, charge-corrected)
coordinates. Residue color is required only along this closing segment. -/
theorem corrected_cycle_conflict
    (M N Q P w : ℤ) (hM : 0< M) (hN : 0< N) (hQ : 0< Q)
    (hP : P=2*M*N) (x : ℕ → ℤ) (n : ℕ) (a : ℕ→Bool)
    (L f : ℤ → Bool) (h g : ℤ→ℤ)
    (hpL : Function.Periodic L N) (hf : ∀ z, f (z+Q)= !(f z))
    (hclose : x 0=x n+w*P)
    (hperiod : h (x 0)=h (x n)+w*(M*N))
    (gperiod : g (x 0)=g (x n)+w*(2*M*Q))
    (stepX : ∀ j< n, 2*N*indicator (a j) ≤ x j - x (j+1))
    (strictX : ∃ j< n, 2*N*indicator (a j) < x j - x (j+1))
    (stepH : ∀ j< n, h (x j)-h (x (j+1))-N*indicator (a j) ≤ 1)
    (stepG : ∀ j< n, g (x j)-g (x (j+1))-2*Q*indicator (a j) ≤ 2)
    (color : ∀ j≤ n, f (g (x j))=true)
    (holes : ∃ z, L z=false ∧ L (z+1)=false)
    (exchange : ∀ j< n, L (h (x j))=false → L (h (x (j+1)))=false →
       h (x j)-h (x (j+1))-N*indicator (a j)=1 →
       g (x j)-g (x (j+1))-2*Q*indicator (a j)=1) : False := by
  let E (i : ℕ) := x 0-x i-(2*N)*charge a i
  have eDiff (i : ℕ) :
      E (i+1)-E i=x i-x (i+1)-2*N*indicator (a i) := by
    unfold E
    change x 0-x (i+1)-(2*N)*(charge a i + indicator (a i))-
      (x 0-x i-(2*N)*charge a i)=_
    ring
  have eMono (i j : ℕ) (hij : i≤ j) (hjn : j≤ n) : E i≤ E j := by
    apply Nat.le_induction (m:=i) (P:=fun j _ => j≤ n → E i≤ E j) _ _ j hij hjn
    · intro _; exact le_refl _
    · intro j _ hj hsn
      have hh := hj (by omega)
      have he := eDiff j
      have hs := stepX j (by omega)
      omega
  obtain ⟨j,hj,hs⟩ := strictX
  have hs' := eDiff j
  have ha := eMono 0 j (by omega) (by omega)
  have hb := eMono (j+1) n (by omega) le_rfl
  have e0 : E 0=0 := by simp [E,charge]
  have epos : 0< E n := by omega
  have eend : E n = (2*N)*(w*M-charge a n) := by
    unfold E
    rw [hclose,hP]
    ring
  have lw : 0< w*M-charge a n := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤2*N) hh
    omega
  let H (i : ℕ) := h (x (n-i))+N*charge a (n-i)
  let G (i : ℕ) := g (x (n-i))+(2*Q)*charge a (n-i)
  have pL (i : ℕ) : L (H i)=L (h (x (n-i))) := by
    dsimp [H]
    rw [mul_comm N]
    simpa using hpL.int_mul (charge a (n-i)) (h (x (n-i)))
  have pG (i : ℕ) : f (G i)=f (g (x (n-i))) := by
    dsimp [G]
    rw [mul_comm (2*Q)]
    simpa using (anti_period2 f Q hf).int_mul (charge a (n-i)) (g (x (n-i)))
  have hDiff (i : ℕ) (hi : i< n) (j : ℕ) (he : j=n-(i+1)) :
      H (i+1)-H i = h (x j)-h (x (j+1))-N*indicator (a j) := by
    unfold H
    rw [← he,show n-i=j+1 by omega]
    change h (x j)+N*charge a j-(h (x (j+1))+N*(charge a j+indicator (a j)))=_
    ring
  have gDiff (i : ℕ) (hi : i< n) (j : ℕ) (he : j=n-(i+1)) :
      G (i+1)-G i = g (x j)-g (x (j+1))-2*Q*indicator (a j) := by
    unfold G
    rw [← he,show n-i=j+1 by omega]
    change g (x j)+(2*Q)*charge a j-(g (x (j+1))+(2*Q)*(charge a j+indicator (a j)))=_
    ring
  have hD : H n-H 0=N*(w*M-charge a n) := by
    simp only [H,Nat.sub_self,Nat.sub_zero,charge]
    rw [hperiod]
    ring
  have gD : G n-G 0=(2*Q)*(w*M-charge a n) := by
    simp only [G,Nat.sub_self,Nat.sub_zero,charge]
    rw [gperiod]
    ring
  have hmul : N≤ N*(w*M-charge a n) :=
    by
      have hs : N*1 ≤ N*(w*M-charge a n) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      simpa using hs
  have gmul : 2*Q≤(2*Q)*(w*M-charge a n) := by
    have hs : (2*Q)*1 ≤ (2*Q)*(w*M-charge a n) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    simpa using hs
  apply two_winding_conflict Q N hQ hN L f hpL hf H G n
  · intro i hi
    rw [pG]
    exact color (n-i) (by omega)
  · intro i hi
    have hh := hDiff i hi (n-(i+1)) rfl
    have hx := stepH (n-(i+1)) (by omega)
    omega
  · intro i hi
    have hh := gDiff i hi (n-(i+1)) rfl
    have hx := stepG (n-(i+1)) (by omega)
    omega
  · omega
  · omega
  · exact holes
  · intro i hi l0 l1 he
    let j := n-(i+1)
    rw [pL i] at l0
    rw [pL (i+1)] at l1
    change L (h (x j)) = false at l1
    have hEq : n-i=j+1 := by dsimp [j]; omega
    rw [hEq] at l0
    have hx := hDiff i hi j rfl
    have hg := gDiff i hi j rfl
    have hh := exchange j (by dsimp [j]; omega) l1 l0 (by omega)
    omega


end ThirdOneLucky




namespace ThirdOneLucky

open scoped BigOperators

def intPrimitive (d : ℤ→ℤ) : ℤ→ℤ
  | .ofNat n => ∑ i ∈ Finset.range n, d ((i:ℤ)+1)
  | .negSucc n => -(∑ i ∈ Finset.range (n+1), d (-(i:ℤ)))

theorem primitiveStep (d : ℤ→ℤ) (x : ℤ) :
    intPrimitive d (x+1)-intPrimitive d x=d (x+1) := by
  cases x with
  | ofNat n =>
    have e : Int.ofNat (n+1)=(n:ℤ)+1 := Int.natCast_succ n
    rw [show Int.ofNat n+1=Int.ofNat (n+1) from e.symm]
    simp only [intPrimitive, Finset.sum_range_succ]
    rw [e]
    omega
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0+1=Int.ofNat 0 by decide]
      simp [intPrimitive]
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega]
      simp only [intPrimitive, Finset.sum_range_succ, Int.natCast_succ]
      have he : Int.negSucc n= -((n:ℤ)+1) := by omega
      rw [he]
      omega

def levelH (p : ℤ→Bool) : ℤ→ℤ := intPrimitive (fun z => indicator (p z))

theorem levelStep (p : ℤ→Bool) (x : ℤ) :
    levelH p (x+1)-levelH p x=indicator (p (x+1)) := primitiveStep _ x

theorem levelNondecr (p : ℤ→Bool) : Monotone (levelH p) := by
  have step (x : ℤ) : levelH p x≤ levelH p (x+1) := by
    have hh := levelStep p x
    have e : 0≤ indicator (p (x+1)) := by unfold indicator; split_ifs <;> omega
    omega
  have walk (x : ℤ) (n : ℕ) : levelH p x≤ levelH p (x+(n:ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step (x+(n:ℤ))
      rw [Nat.cast_succ,show x+((n:ℤ)+1)=x+(n:ℤ)+1 by omega]
      exact le_trans ih h
  intro x y hxy
  have e : y=x+((y-x).toNat:ℤ) := by omega
  simpa only [←e] using walk x (y-x).toNat

theorem levelDrift (p : ℤ→Bool) (m : ℕ)
    (hp : ∀ x, p (x+(m:ℤ))= !(p x)) (x : ℤ) :
    levelH p (x+2*(m:ℤ))-levelH p x=(m:ℤ) := by
  have walk (s : ℕ) :
      levelH p (x+(s:ℤ))-levelH p x +
      (levelH p (x+(m:ℤ)+(s:ℤ))-levelH p (x+(m:ℤ))) = (s:ℤ) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h₁ := levelStep p (x+(s:ℤ))
      have h₂ := levelStep p (x+(m:ℤ)+(s:ℤ))
      have e : x+(m:ℤ)+(s:ℤ)+1=x+(s:ℤ)+1+(m:ℤ) := by omega
      rw [e,hp] at h₂
      rw [←e] at h₂
      have hsum : indicator (p (x+(s:ℤ)+1))+
          indicator (!(p (x+(s:ℤ)+1)))=1 := by
        cases p (x+(s:ℤ)+1) <;> simp [indicator]
      rw [Nat.cast_succ]
      have hq : x+((s:ℤ)+1)=x+(s:ℤ)+1 := by omega
      have hr : x+(m:ℤ)+((s:ℤ)+1)=x+(m:ℤ)+(s:ℤ)+1 := by omega
      rw [hq,hr]
      omega
  have h := walk m
  rw [show x+(m:ℤ)+(m:ℤ)=x+2*(m:ℤ) by omega] at h
  omega

/-- A backward walk decrements the level by an entire modulus only when
jumping from the first point of a level to the last point of the next
level with the same residue. Such a jump skips no site of its residue. -/
theorem levelFactor (m : ℕ) (hm : 0< m) (p : ℤ→Bool)
    (hp : ∀ x, p (x+(m:ℤ))= !(p x)) (L : ℤ→Bool)
    (inv : ∀ x, L (if p x then x-2*(m:ℤ)-1 else x-1)=L x) :
    ∃ K : ℤ→Bool, Function.Periodic K ((m:ℤ)+1) ∧
      ∀ x, L x=K (levelH p x) := by
  let N := (m:ℤ)+1
  let h := levelH p
  let W (x : ℤ) := if p x then x-2*(m:ℤ)-1 else x-1
  have dec (x : ℤ) : W x< x := by unfold W; split_ifs <;> omega
  have plateau (x : ℤ) (hp0 : p x=false) : h (x-1)=h x := by
    have hs := levelStep p (x-1)
    rw [show x-1+1=x by omega,hp0] at hs
    simp [indicator] at hs
    change levelH p (x-1)=levelH p x
    omega
  have p1 (x : ℤ) (hp1 : p x=true) :
      h (x-1)=h x-1 := by
    have hs := levelStep p (x-1)
    rw [show x-1+1=x by omega,hp1] at hs
    simp [indicator] at hs
    change levelH p (x-1)=levelH p x-1
    omega
  have drift (x : ℤ) : h (x-2*(m:ℤ))=h x-(m:ℤ) := by
    have hh := levelDrift p m hp (x-2*(m:ℤ))
    rw [show x-2*(m:ℤ)+2*(m:ℤ)=x by omega] at hh
    change levelH p (x-2*(m:ℤ))=levelH p x-(m:ℤ)
    omega
  have hW (x : ℤ) : h (W x)%N=h x%N := by
    by_cases he : p x=true
    · have ww : W x=(x-1)-2*(m:ℤ) := by unfold W; rw [if_pos he]; omega
      rw [ww,drift,p1 x he]
      apply (sameRem_iff _ _ _).mpr
      refine ⟨-1,?_⟩
      dsimp [N]
      omega
    · have he' : p x=false := by cases hp : p x <;> simp_all
      unfold W
      rw [if_neg he,plateau x he']
  have noSkip (x y : ℤ) (hxy : W x< y) (hyx : y< x) (hres : h y%N=h x%N) : False := by
    by_cases he : p x=true
    · have w0 : W x+1=x-2*(m:ℤ) := by unfold W; rw [if_pos he]; omega
      have low : h (W x+1)≤ h y := levelNondecr p (by omega)
      have high : h y≤ h (x-1) := levelNondecr p (by omega)
      rw [w0,drift] at low
      rw [p1 x he] at high
      obtain ⟨q,hq⟩ := (sameRem_iff _ _ _).mp hres
      have hqneg : q<0 := by
        by_contra! hn
        have ht : 0≤ q*N := mul_nonneg hn (by dsimp [N]; omega)
        omega
      have hw : q*N≤(-1:ℤ)*N :=
        mul_le_mul_of_nonneg_right (by omega) (by dsimp [N]; omega)
      rw [neg_one_mul] at hw
      dsimp [N] at hq hw
      omega
    · have w0 : W x=x-1 := by unfold W; rw [if_neg he]
      omega
  have forward (x : ℤ) (i : ℕ) :
      h (orbit W x i)%N=h x%N ∧ L (orbit W x i)=L x := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      change h (W (orbit W x i))%N=h x%N ∧ L (W (orbit W x i))=L x
      exact ⟨(hW _).trans ih.1,(inv _).trans ih.2⟩
  have walk (x : ℤ) (n : ℕ) : orbit W x n≤ x-(n:ℤ) := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have he := dec (orbit W x n)
      change W (orbit W x n) ≤ x-(Nat.succ n:ℤ)
      rw [Nat.cast_succ]
      omega
  have directed (x y : ℤ) (hy : y≤ x) (hres : h y%N=h x%N) : L y=L x := by
    by_cases e : y=x
    · rw [e]
    have hn : orbit W x (x-y).toNat≤ y := by have := walk x (x-y).toNat; omega
    obtain ⟨i,hi,hl,hr⟩ := firstCross (fun i=> -orbit W x i) (x-y).toNat (-y)
      (by change -x < -y; omega) (by omega)
    change -W (orbit W x i) ≥ -y at hr
    change -orbit W x i < -y at hl
    have hh : W (orbit W x i)=y := by
      by_contra! hnot
      exact noSkip _ _ (by omega) (by omega) (hres.trans (forward x i).1.symm)
    have he := (forward x (i+1)).2
    change L (W (orbit W x i))=L x at he
    rwa [hh] at he
  have fL (x y : ℤ) (he : h x%N=h y%N) : L x=L y := by
    rcases le_total x y with hx|hy
    · exact directed y x hx he
    · exact (directed x y hy he.symm).symm
  classical
  let K (r : ℤ) : Bool := if h0 : ∃ x, h x%N=r%N then L (Classical.choose h0) else false
  have key' (x r : ℤ) (he : h x%N=r%N) : L x=K r := by
    have h0 : ∃ z, h z%N=r%N := ⟨x,he⟩
    unfold K
    rw [dif_pos h0]
    exact fL _ _ (he.trans (Classical.choose_spec h0).symm)
  refine ⟨K,?_ , fun x=> key' x (h x) rfl⟩
  intro r
  have hmod : (r+N)%N=r%N := by
    rw [show r+N=r+N*1 by omega,Int.add_mul_emod_self_left]
  by_cases h0 : ∃ x, h x%N=r%N
  · obtain ⟨x,he⟩ := h0
    exact (key' x _ (he.trans hmod.symm)).symm.trans (key' x _ he)
  · have h1 : ¬∃ x, h x%N=(r+N)%N := by simpa [hmod] using h0
    unfold K
    rw [dif_neg h0,dif_neg h1]


end ThirdOneLucky

namespace ThirdOneLucky

theorem indRange (b : Bool) : 0≤ indicator b ∧ indicator b≤1 := by cases b <;> decide

theorem affineNat (f : ℤ→ℤ) (P R : ℤ) (h : ∀ x, f (x+P)=f x+R)
    (x : ℤ) (i : ℕ) : f (x+(i:ℤ)*P)=f x+(i:ℤ)*R := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,h,ih]
    ring

theorem stepConst (f : ℤ→ℤ) (h : ∀ x, f (x+1)=f x) :
    ∀ x, f x=f 0 := by
  intro x
  have hh (y : ℤ) (n : ℕ) : f (y+(n:ℤ))=f y := by
    simpa using (affineNat f 1 0 (fun z => by simpa using h z) y n)
  by_cases e : 0≤ x
  · have ex : x=0+(x.toNat:ℤ) := by omega
    rw [ex,hh]
  · have ex : x+((-x).toNat:ℤ)=0 := by omega
    have e0 := hh x (-x).toNat
    rw [ex] at e0
    exact e0.symm

theorem levelKDrift (K : ℤ→Bool) (N : ℤ) (hK : Function.Periodic K N) (x : ℤ) :
    levelH K (x+N)-levelH K x=levelH K N-levelH K 0 := by
  suffices hh : ∀ z, levelH K (z+1+N)-levelH K (z+1)=levelH K (z+N)-levelH K z by
    simpa only [zero_add] using stepConst (fun z=> levelH K (z+N)-levelH K z) hh x
  intro z
  have he : z+1+N=z+N+1 := by omega
  change levelH K (z+1+N)-levelH K (z+1)=levelH K (z+N)-levelH K z
  rw [he]
  have ha := levelStep K (z+N)
  rw [show z+N+1=z+1+N by omega, hK (z+1)] at ha
  rw [show z+1+N=z+N+1 by omega] at ha
  have hb := levelStep K z
  omega

/-- Count the two disjoint long-start tracks by telescoping in level
space rather than enumerating the ambient physical offset period. -/
theorem adjacentHoles (m : ℕ) (heven : m%2=0) (p L K : ℤ→Bool)
    (hp : ∀ x, p (x+(m:ℤ))= !(p x))
    (hK : Function.Periodic K ((m:ℤ)+1))
    (hLK : ∀ x, L x=K (levelH p x))
    (hd : ∀ x, ¬ (L x=true ∧ L (x+((m:ℤ)+1))=true)) :
    let r := levelH K ((m:ℤ)+1)-levelH K 0
    2*r<(m:ℤ)+1 ∧ ∃ j, K j=false ∧ K (j+1)=false := by
  let N := (m:ℤ)+1
  let h := levelH p
  let u := levelH K
  let r := u N-u 0
  have hShift (x : ℤ) : h (x+2*(m:ℤ))=h x+(m:ℤ) := by
    have e := levelDrift p m hp x
    change levelH p (x+2*(m:ℤ))=levelH p x+(m:ℤ)
    omega
  have uShift (x : ℤ) : u (x+N)=u x+r := by
    have e := levelKDrift K N hK x
    change levelH K (x+N)=levelH K x+(levelH K N-levelH K 0)
    omega
  have Lsite (x : ℤ) (i : ℕ) : L (x+(i:ℤ)*(2*(m:ℤ)))=K (h x-(i:ℤ)) := by
    have e := affineNat h _ _ hShift x i
    rw [hLK]
    change K (h (x+(i:ℤ)*(2*(m:ℤ))))=K (h x-(i:ℤ))
    rw [e]
    have eq : h x+(i:ℤ)*(m:ℤ)=h x-(i:ℤ)+(i:ℤ)*N := by dsimp [N]; ring
    rw [eq]
    simpa using hK.int_mul (i:ℤ) (h x-(i:ℤ))
  let T (i : ℕ) := u (h 0-(i:ℤ))+u (h N-(i:ℤ))
  have Tcap (i : ℕ) : T i-T (i+1)≤1 := by
    have w0 := Lsite 0 i
    have w1 := Lsite N i
    have dis := hd ((i:ℤ)*(2*(m:ℤ)))
    rw [show (i:ℤ)*(2*(m:ℤ))+((m:ℤ)+1)=N+(i:ℤ)*(2*(m:ℤ)) by dsimp [N]; omega] at dis
    have w0' : L ((i:ℤ)*(2*(m:ℤ)))=K (h 0-(i:ℤ)) := by simpa only [zero_add] using w0
    rw [w0',w1] at dis
    have h0 := levelStep K (h 0-(i:ℤ)-1)
    have h1 := levelStep K (h N-(i:ℤ)-1)
    rw [show h 0-(i:ℤ)-1+1=h 0-(i:ℤ) by omega] at h0
    rw [show h N-(i:ℤ)-1+1=h N-(i:ℤ) by omega] at h1
    have ind : indicator (K (h 0-(i:ℤ)))+indicator (K (h N-(i:ℤ)))≤1 := by
      cases e0 : K (h 0-(i:ℤ)) <;> cases e1 : K (h N-(i:ℤ)) <;> simp_all [indicator]
    unfold T
    rw [Nat.cast_succ,show h 0-((i:ℤ)+1)=h 0-(i:ℤ)-1 by omega,
        show h N-((i:ℤ)+1)=h N-(i:ℤ)-1 by omega]
    change u (h 0-(i:ℤ))+u (h N-(i:ℤ))-(u (h 0-(i:ℤ)-1)+u (h N-(i:ℤ)-1))≤1
    change u (h 0-(i:ℤ))-u (h 0-(i:ℤ)-1)=_ at h0
    change u (h N-(i:ℤ))-u (h N-(i:ℤ)-1)=_ at h1
    omega
  have Ttot (n : ℕ) : T 0-T n≤(n:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Tcap n
      rw [Nat.cast_succ]
      omega
  have Tc := Ttot (m+1)
  have t0 := uShift (h 0-N)
  have t1 := uShift (h N-N)
  rw [show h 0-N+N=h 0 by omega] at t0
  rw [show h N-N+N=h N by omega] at t1
  change T 0-T (m+1) ≤ ((m+1:ℕ):ℤ) at Tc
  unfold T at Tc
  simp only [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one] at Tc
  change u (h 0)+u (h N)-(u (h 0-N)+u (h N-N))≤ N at Tc
  have hr : 2*r< N := by dsimp [N] at *; omega
  refine ⟨hr,?_⟩
  by_contra! no
  let S (x : ℤ) := u x+u (x+1)
  have Sstep (x : ℤ) : S (x+1)-S x≥1 := by
    have h0 := levelStep K x
    have h1 := levelStep K (x+1)
    have ind : 1≤ indicator (K (x+1))+indicator (K (x+1+1)) := by
      have he := no (x+1)
      cases e0 : K (x+1) <;> cases e1 : K (x+1+1) <;> simp_all [indicator]
    unfold S
    change u (x+1)-u x=_ at h0
    change u (x+1+1)-u (x+1)=_ at h1
    omega
  have Stot (i : ℕ) : S (i:ℤ)-S 0≥(i:ℤ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := Sstep (i:ℤ)
      rw [Nat.cast_succ]
      omega
  have hN : S N-S 0≥ N := by simpa [N] using Stot (m+1)
  have h2 := uShift 0
  have h3 := uShift 1
  unfold S at hN
  rw [zero_add] at h2
  rw [add_comm (1:ℤ) N] at h3
  simp only [zero_add] at hN
  omega

def secondProfile (m : ℕ) (p K : ℤ→Bool) (x : ℤ) : ℤ :=
  x-levelH K (levelH p (x-1))-levelH K (levelH p (x+((m:ℤ)+1)-1))

def phaseA (p K : ℤ→Bool) (x : ℤ) : Bool := p x && K (levelH p x)

theorem layerIncrement (p K : ℤ→Bool) (x : ℤ) :
    levelH K (levelH p x)-levelH K (levelH p (x-1))=indicator (phaseA p K x) := by
  have h := levelStep p (x-1)
  rw [show x-1+1=x by omega] at h
  cases hp : p x
  · simp [hp,indicator] at h
    rw [sub_eq_zero.mp h]
    simp [phaseA,hp,indicator]
  · simp [hp,indicator] at h
    have e : levelH p (x-1)+1=levelH p x := by omega
    have hh := levelStep K (levelH p (x-1))
    rw [e] at hh
    simpa [phaseA,hp] using hh

theorem secondProfileStep (m : ℕ) (p K : ℤ→Bool) (x : ℤ) :
    secondProfile m p K (x+1)-secondProfile m p K x =
      1-indicator (phaseA p K x)-indicator (phaseA p K (x+(m:ℤ)+1)) := by
  have h0 := layerIncrement p K x
  have h1 := layerIncrement p K (x+(m:ℤ)+1)
  unfold secondProfile
  rw [show x+1-1=x by omega,show x+1+((m:ℤ)+1)-1=x+(m:ℤ)+1 by omega,
      show x+((m:ℤ)+1)-1=x+(m:ℤ)+1-1 by omega]
  omega


end ThirdOneLucky

namespace ThirdOneLucky

/-- Exact length-N difference of the second profile, telescoped on the
level clock. This replaces a case count over all physical vertices. -/
theorem secondProfileJump (m : ℕ) (p K : ℤ→Bool)
    (hp : ∀ x, p (x+(m:ℤ))= !(p x))
    (hK : Function.Periodic K ((m:ℤ)+1)) (x : ℤ) :
    let N := (m:ℤ)+1
    let r := levelH K N-levelH K 0
    let Q := N-r
    secondProfile m p K (x+N)-secondProfile m p K x =
      Q+indicator (K (levelH p x))*(1-indicator (p x)-indicator (p (x+1))) := by
  let N := (m:ℤ)+1
  let h := levelH p
  let u := levelH K
  let r := u N-u 0
  let Q := N-r
  change secondProfile m p K (x+N)-secondProfile m p K x =
    Q+indicator (K (h x))*(1-indicator (p x)-indicator (p (x+1)))
  have uShift (z : ℤ) : u (z+N)=u z+r := by
    have e := levelKDrift K N hK z
    change levelH K (z+N)=levelH K z+(levelH K N-levelH K 0)
    omega
  have hx0 := levelStep p (x-1)
  rw [show x-1+1=x by omega] at hx0
  change h x-h (x-1)=indicator (p x) at hx0
  have hx1 := levelStep p x
  change h (x+1)-h x=indicator (p (x+1)) at hx1
  have hh : h (x+N+N-1)=h (x+1)+(m:ℤ) := by
    have he := levelDrift p m hp (x+1)
    rw [show x+1+2*(m:ℤ)=x+N+N-1 by dsimp [N]; omega] at he
    change h (x+N+N-1)-h (x+1)=(m:ℤ) at he
    omega
  have telesc :
      secondProfile m p K (x+N)-secondProfile m p K x =
      N-(u (h (x+N+N-1))-u (h (x-1))) := by
    unfold secondProfile
    change x+N-u (h (x+N-1))-u (h (x+N+N-1))-
      (x-u (h (x-1))-u (h (x+N-1)))=_
    ring
  rw [telesc,hh]
  cases a : p x <;> cases b : p (x+1) <;>
    simp [indicator,a,b] at hx0 hx1 ⊢
  · have he : h (x+1)+(m:ℤ)+1=h x+N := by dsimp [N]; omega
    have ht := levelStep K (h (x+1)+(m:ℤ))
    rw [he,hK (h x)] at ht
    change u (h x+N)-u (h (x+1)+(m:ℤ))=indicator (K (h x)) at ht
    rw [uShift (h x)] at ht
    have h0 : h (x-1)=h x := by omega
    rw [h0]
    dsimp [Q]
    cases he' : K (h x) <;> simp [he',indicator] at ht ⊢ <;> omega
  · have he : h (x+1)+(m:ℤ)=h (x-1)+N := by dsimp [N]; omega
    rw [he,uShift]
    dsimp [Q]
    cases K (h x) <;> simp <;> omega
  · have he : h (x+1)+(m:ℤ)=h (x-1)+N := by dsimp [N]; omega
    rw [he,uShift]
    dsimp [Q]
    cases K (h x) <;> simp <;> omega
  · have he : h (x+1)+(m:ℤ)=h x+N := by dsimp [N]; omega
    have ht := levelStep K (h (x-1))
    have e : h (x-1)+1=h x := by omega
    rw [e] at ht
    change u (h x)-u (h (x-1))=indicator (K (h x)) at ht
    rw [he,uShift]
    dsimp [Q]
    cases he' : K (h x) <;> simp [he',indicator] at ht ⊢ <;> omega

theorem secondProfileDrift (m : ℕ) (p K : ℤ→Bool)
    (hp : ∀ x, p (x+(m:ℤ))= !(p x))
    (hK : Function.Periodic K ((m:ℤ)+1)) (x : ℤ) :
    let N := (m:ℤ)+1
    let P := 2*(m:ℤ)*N
    let Q := N-(levelH K N-levelH K 0)
    secondProfile m p K (x+P)=secondProfile m p K x+2*(m:ℤ)*Q := by
  let N := (m:ℤ)+1
  let P := 2*(m:ℤ)*N
  let h := levelH p
  let u := levelH K
  let r := u N-u 0
  let Q := N-r
  change secondProfile m p K (x+P)=secondProfile m p K x+2*(m:ℤ)*Q
  have dh (z : ℤ) : h (z+2*(m:ℤ))=h z+(m:ℤ) := by
    have e := levelDrift p m hp z
    change levelH p (z+2*(m:ℤ))=levelH p z+(m:ℤ)
    omega
  have du (z : ℤ) : u (z+N)=u z+r := by
    have e := levelKDrift K N hK z
    change levelH K (z+N)=levelH K z+(levelH K N-levelH K 0)
    omega
  have hP (z : ℤ) : h (z+P)=h z+N*(m:ℤ) := by
    have e := affineNat h _ _ dh z (m+1)
    rw [Nat.cast_add,Nat.cast_one] at e
    rw [show (z+((m:ℤ)+1)*(2*(m:ℤ)))=z+P by dsimp [P,N]; ring] at e
    exact e
  have uN (z : ℤ) : u (z+N*(m:ℤ))=u z+(m:ℤ)*r := by
    have e := affineNat u _ _ du z m
    simpa only [mul_comm N (m:ℤ)] using e
  unfold secondProfile
  change x+P-u (h (x+P-1))-u (h (x+P+N-1)) =
    x-u (h (x-1))-u (h (x+N-1))+2*(m:ℤ)*Q
  rw [show x+P-1=x-1+P by omega,show x+P+N-1=x+N-1+P by omega,hP,hP,uN,uN]
  dsimp [Q,P]
  ring


end ThirdOneLucky


namespace ThirdOneLucky

def framePhase (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) : Bool := decide (F 0 x=x+m)

theorem framePhase_anti {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m)
    (h : BandFrame m P F s) (x : ℤ) :
    framePhase m F (x+(m:ℤ))= !(framePhase m F x) := by
  rcases firstPair h x with ⟨h0,_⟩|⟨h0,_⟩
  · have he := h.inv 0 (by omega) x
    rw [h0] at he
    have e : ¬ F 0 (x+(m:ℤ))=x+(m:ℤ)+m := by omega
    simp [framePhase,h0,e]
  · have eh : ¬F 0 x=x+m := by omega
    rcases firstPair h (x+m) with ⟨he,_⟩|⟨he,_⟩
    · simp [framePhase,he,eh]
    · have e : F 0 (x+m)=x := by omega
      have h1 := h.inv 0 (by omega) (x+m)
      rw [e,h0] at h1
      omega

theorem compByPhase (m : ℕ) (F : ℕ→ℤ→ℤ) (x : ℤ) :
    compF m F x = if framePhase m F x then x-m else x+m := by
  simp [compF,framePhase]

theorem frameLFactor {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 1≤ s) (h : BandFrame m P F s) :
    ∃ K : ℤ→Bool, Function.Periodic K ((m:ℤ)+1) ∧
      ∀ x, longG m F x=K (levelH (framePhase m F) x) := by
  apply levelFactor m hm (framePhase m F) (framePhase_anti hm h) (longG m F)
  intro x
  have e := compLongConserved hm hP hs h x
  rw [compByPhase] at e
  split_ifs at e ⊢ with q
  · rwa [show x-(m:ℤ)-(m:ℤ)-1=x-2*(m:ℤ)-1 by omega] at e
  · rwa [show x+(m:ℤ)-(m:ℤ)-1=x-1 by omega] at e

theorem frameGDisjoint {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hs : 1≤ s)
    (h : BandFrame m P F s) (x : ℤ) :
    ¬ (longG m F x=true ∧ longG m F (x+((m:ℤ)+1))=true) := by
  rintro ⟨hx,hy⟩
  apply secondLongDisjoint hs h (x+((m:ℤ)+1))
  refine ⟨hy,?_⟩
  rwa [show x+((m:ℤ)+1)-(m:ℤ)-1=x by omega]

theorem profileOnShort
    {m P s : ℕ} {F : ℕ→ℤ→ℤ} (hm : 0< m) (hP : 0< P)
    (hs : 1≤ s) (hFrame : BandFrame m P F s)
    (K : ℤ→Bool) (hK : Function.Periodic K ((m:ℤ)+1))
    (hFac : ∀ x, longG m F x=K (levelH (framePhase m F) x)) (x : ℤ) :
    let p := framePhase m F
    let N := (m:ℤ)+1
    let Q := N-(levelH K N-levelH K 0)
    secondProfile m p K (nextShort m F x)-secondProfile m p K x =
      Q*(1-2*indicator (phaseA p K x)) := by
  let p := framePhase m F
  let h := levelH p
  let g := secondProfile m p K
  let A := phaseA p K
  let L := longG m F
  let U := nextShort m F
  let N := (m:ℤ)+1
  let Q := N-(levelH K N-levelH K 0)
  have AA (z : ℤ) : A z = (p z && L z) := by unfold A phaseA L; rw [hFac]
  have hp := framePhase_anti hm hFrame
  have jp (z : ℤ) : g (z+N)-g z = Q+indicator (L z)*(1-indicator (p z)-indicator (p (z+1))) := by
    have e := secondProfileJump m p K hp hK z
    dsimp only at e
    have hl : L z=K (h z) := hFac z
    rw [hl]
    exact e
  have step (z : ℤ) : g (z+1)-g z=1-indicator (A z)-indicator (A (z+N)) := by
    have he := secondProfileStep m p K z
    change g (z+1)-g z=1-indicator (A z)-indicator (A (z+(m:ℤ)+1)) at he
    rw [show z+(m:ℤ)+1=z+N by dsimp [N]; omega] at he
    exact he
  change g (U x)-g x=Q*(1-2*indicator (A x))
  by_cases l0 : L x=true
  · have isEnd : L (compF m F x-(m:ℤ)-1)=true :=
      (compLongConserved hm hP hs hFrame x).trans l0
    have nL : L (compF m F x)=false := by
      by_contra! he
      have htrue : L (compF m F x)=true := by cases heq : L (compF m F x) <;> simp_all
      exact secondLongDisjoint hs hFrame _ ⟨htrue,isEnd⟩
    have ue : U x=compF m F x := by unfold U nextShort L at *; rw [if_pos l0]
    by_cases p0 : p x=true
    · have ux : U x=x-(m:ℤ) := by rw [ue,compByPhase,if_pos p0]
      have aaa : A x=true := by simp [AA,p0,l0]
      have nn : L (x+N)=false := by
        by_contra! he
        have htrue : L (x+N)=true := by cases eq : L (x+N) <;> simp_all
        exact frameGDisjoint hs hFrame x ⟨l0,htrue⟩
      have aa1 : A (x+N)=false := by simp [AA,nn]
      have hg1 := step x
      rw [aaa,aa1] at hg1
      have eg : g (x+1)=g x := by simp [indicator] at hg1; omega
      have hh := jp (U x)
      have ll : L (U x)=false := by rwa [ue]
      rw [show U x+N=x+1 by dsimp [N]; omega,ll,eg] at hh
      simp [indicator,aaa] at hh ⊢
      linarith only [hh]
    · have pfalse : p x=false := by cases heq : p x <;> simp_all
      have ux : U x=x+(m:ℤ) := by rw [ue,compByPhase,if_neg p0]
      have aaa : A x=false := by simp [AA,pfalse]
      have AA0 : A (U x)=false := by rw [AA,ue,nL]; simp
      have AA1 : A (U x+N)=p (x+1) := by
        have e : U x+N=x+1+2*(m:ℤ) := by dsimp [N]; omega
        rw [e,AA,anti_period2 p (m:ℤ) hp (x+1)]
        cases pu : p (x+1)
        · simp
        · have hh := levelDrift p m hp (x+1)
          change h (x+1+2*(m:ℤ))-h (x+1)=(m:ℤ) at hh
          have he := levelStep p x
          rw [pu] at he
          simp [indicator] at he
          change h (x+1)-h x=1 at he
          have e0 : h (x+1+2*(m:ℤ))=h x+N := by dsimp [N]; omega
          simp only [Bool.true_and]
          change longG m F (x+1+2*(m:ℤ))=true
          rw [hFac,show levelH p (x+1+2*(m:ℤ))=h x+N from e0,
            hK (h x),←hFac x]
          exact l0
      have hg1 := step (U x)
      rw [show U x+1=x+N by dsimp [N]; omega, AA0,AA1] at hg1
      have hgg := jp x
      rw [l0,pfalse] at hgg
      have e0 : indicator false=0 := rfl
      have e1 : indicator true=1 := rfl
      rw [e0] at hg1
      rw [e1,e0] at hgg
      simp only [sub_zero,one_mul] at hgg hg1
      rw [aaa,e0,mul_zero,sub_zero,mul_one]
      omega
  · have lfalse : L x=false := by cases heq : L x <;> simp_all
    have ue : U x=x+N := by unfold U nextShort; rw [if_neg l0]; dsimp [N]; omega
    have e := jp x
    rw [lfalse] at e
    rw [ue]
    simpa [AA,lfalse,indicator] using e


end ThirdOneLucky


namespace ThirdOneLucky

theorem affineInt (g : ℤ→ℤ) (P B : ℤ) (hp : ∀ x, g (x+P)=g x+B)
    (x k : ℤ) : g (x+k*P)=g x+k*B := by
  by_cases c : 0≤ k
  · let n := k.toNat
    have hn : (n:ℤ)=k := by dsimp [n]; omega
    have e := affineNat g P B hp x n
    rwa [hn] at e
  · let n := (-k).toNat
    have hn : (n:ℤ)=-k := by dsimp [n]; omega
    have e := affineNat g P B hp (x+k*P) n
    rw [hn,show x+k*P+(-k)*P=x by ring,neg_mul] at e
    omega

/-- The discrete profile attains every level and has a finite last site
at that level if a positive shift strictly increases the profile. -/
theorem lastAtLevel (g : ℤ→ℤ) (P B : ℤ) (hP : 0< P) (hB : 0< B)
    (hp : ∀ x, g (x+P)=g x+B) (step : ∀ x, g (x+1)≤ g x+1) (a : ℤ) :
    ∃ x, g x=a ∧ g (x+1)=a+1 := by
  let k := max (a-g 0) (g 0-a)+2
  let lo := (-k)*P
  let hi := k*P
  have hk : 0< k := by dsimp [k]; omega
  have q0 : g lo=g 0-k*B := by
    have e := affineInt g P B hp 0 (-k)
    rw [zero_add,neg_mul] at e
    change g ((-k)*P)=g 0-k*B
    rw [neg_mul,sub_eq_add_neg]
    simpa only [neg_mul] using e
  have q1 : g hi=g 0+k*B := by
    have e := affineInt g P B hp 0 k
    rw [zero_add] at e
    exact e
  have cap : k≤ k*B := by
    have h : k*1≤ k*B := mul_le_mul_of_nonneg_left (by omega) (by omega)
    simpa using h
  have k0 : a-g 0+2≤ k := by dsimp [k]; omega
  have k1 : g 0-a+2≤ k := by dsimp [k]; omega
  have h0 : g lo< a+1 := by omega
  have h1 : a+1≤ g hi := by omega
  have l0 : lo≤ hi := by
    have e := mul_nonneg (by omega : 0≤ k) (by omega : 0≤ P)
    dsimp [lo,hi]
    rw [neg_mul]
    omega
  let n := (hi-lo).toNat
  have en : lo+(n:ℤ)=hi := by dsimp [n]; omega
  obtain ⟨j,jlt,j0,j1⟩ := firstCross (fun i=> g (lo+(i:ℤ))) n (a+1)
    (by simpa using h0) (by simpa only [en] using h1)
  change g (lo+(j:ℤ))< a+1 at j0
  change a+1≤ g (lo+((j+1:ℕ):ℤ)) at j1
  rw [Nat.cast_succ,←add_assoc] at j1
  have h := step (lo+(j:ℤ))
  exact ⟨lo+(j:ℤ), by omega, by omega⟩

theorem factorColor
    (g U : ℤ→ℤ) (B c : ℤ→Bool) (Q P R : ℤ) (hP : 0< P) (hR : 0< R)
    (advance : ∀ x, g (x+P)=g x+R)
    (climb : ∀ x, g x≤ g (x+1) ∧ g (x+1)≤ g x+1)
    (route : ∀ x, g (U x)-g x=Q*(1-2*indicator (B x)))
    (out : ∀ x, g (x+1)=g x+1 → B x=false)
    (flat : ∀ x, g (x+1)=g x → U (U x)=x+1)
    (flip : ∀ x, c (U x)= !(c x)) :
    ∃ f : ℤ→Bool, (∀ a, f (a+Q)= !(f a)) ∧ ∀ x, f (g x)=c x := by
  have monotone : Monotone g := by
    intro x y hxy
    have e : x+((y-x).toNat:ℤ)=y := by omega
    have walk (n : ℕ) : g x≤ g (x+(n:ℤ)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,←add_assoc]
        exact le_trans ih (climb _).1
    have hl := walk (y-x).toNat
    rwa [e] at hl
  have same0 (x y : ℤ) (hxy : x≤ y) (he : g x=g y) : c x=c y := by
    let n := (y-x).toNat
    have hn : x+(n:ℤ)=y := by dsimp [n]; omega
    have go (j : ℕ) (hj : j≤ n) : c (x+(j:ℤ))=c x := by
      induction j with
      | zero => simp
      | succ j ih =>
        let z := x+(j:ℤ)
        have h0 : x≤ z := by dsimp [z]; omega
        have h1 : z+1≤ y := by dsimp [z]; omega
        have h2 := monotone h0
        have h3 := monotone h1
        have h4 := (climb z).1
        have eq : g (z+1)=g z := by omega
        have ew := flat z eq
        have hs0 := flip z
        have hs1 := flip (U z)
        rw [ew,hs0,Bool.not_not] at hs1
        rw [Nat.cast_succ,←add_assoc]
        exact hs1.trans (ih (by omega))
    have e := go n le_rfl
    rw [hn] at e
    exact e.symm
  have same (x y : ℤ) (he : g x=g y) : c x=c y := by
    rcases le_total x y with e|e
    · exact same0 x y e he
    · exact (same0 y x e he.symm).symm
  have localLast (a : ℤ) : ∃ x, g x=a ∧ g (x+1)=a+1 :=
    lastAtLevel g P R hP hR advance (fun x=>(climb x).2) a
  classical
  let f (a : ℤ) := c (Classical.choose (localLast a))
  have f0 (x : ℤ) : f (g x)=c x :=
    same _ x (Classical.choose_spec (localLast (g x))).1
  refine ⟨f,?_ ,f0⟩
  intro a
  let z := Classical.choose (localLast a)
  have z0 : g z=a := (Classical.choose_spec (localLast a)).1
  have z1 : g (z+1)=a+1 := (Classical.choose_spec (localLast a)).2
  have bz := out z (by rw [z0,z1])
  have t := route z
  rw [bz] at t
  simp [indicator] at t
  have gu : g (U z)=a+Q := by omega
  rw [←gu,f0,flip]


end ThirdOneLucky


namespace ThirdOneLucky

/-- An even-width filled band cannot create a longest edge in the third
greedy matching. This is the independent integer theorem needed by
the exact conditional Left to Solve H2 statement. -/
theorem evenFrameNoLong (m P : ℕ) (F : ℕ→ℤ→ℤ) (hm : 1< m) (heven : m%2=0)
    (hP : 0< P) (frame : BandFrame m P F 2) (a : ℤ) :
    F 2 a≤ a+(m:ℤ)+1 := by
  let M := (m:ℤ)
  let N := M+1
  let P0 := 2*M*N
  let p := framePhase m F
  let L := longG m F
  let U := nextShort m F
  let J := jumpLong m F
  let D := longH m F
  let b := colorH m F
  obtain ⟨K,hK,fac⟩ := frameLFactor (by omega) hP (by omega) frame
  let h := levelH p
  let g := secondProfile m p K
  let A := phaseA p K
  let r := levelH K N-levelH K 0
  let Q := N-r
  have hp : ∀ x, p (x+M)= !(p x) := framePhase_anti (by omega) frame
  have hLf (x : ℤ) : L x=K (h x) := fac x
  have ldis (x : ℤ) : ¬ (L x=true ∧ L (x+N)=true) :=
    frameGDisjoint (by omega) frame x
  have auxA (x : ℤ) : A x=(p x && L x) := by unfold A phaseA; rw [hLf]
  have aTrue (x : ℤ) : A x=true ↔ p x=true ∧ L x=true := by rw [auxA]; simp
  have aFalseP (x : ℤ) (hx : p x=false) : A x=false := by simp [auxA,hx]
  have aFalseL (x : ℤ) (hx : L x=false) : A x=false := by simp [auxA,hx]
  obtain ⟨rUpper,holes⟩ := adjacentHoles m heven p L K hp hK fac ldis
  have hQ : 0< Q := by
    have h : 2*r< N := rUpper
    have hN : 0< N := by dsimp [N,M]; omega
    dsimp [Q]
    omega
  have QN : 0< N := by dsimp [N,M]; omega
  have p0pos : 0< P0 := mul_pos (by dsimp [M]; omega) QN
  have drPos : 0<2*M*Q := mul_pos (by dsimp [M]; omega) hQ
  have gdr (x : ℤ) : g (x+P0)=g x+2*M*Q := secondProfileDrift m p K hp hK x
  have hmd (x : ℤ) : h (x+2*M)=h x+M := by
    have hh := levelDrift p m hp x
    change h (x+2*M)-h x=M at hh
    omega
  have hdr (x : ℤ) : h (x+P0)=h x+M*N := by
    have hh := affineInt h (2*M) M hmd x N
    rw [show N*(2*M)=P0 by unfold P0; ring,mul_comm N M] at hh
    exact hh
  have hbwd (x : ℤ) : h (x-2*M)=h x-M := by
    have hh := hmd (x-2*M)
    rw [show x-2*M+2*M=x by omega] at hh
    omega
  have h1 (x : ℤ) : h x-h (x-1)=indicator (p x) := by
    have hh := levelStep p (x-1)
    rw [show x-1+1=x by omega] at hh
    exact hh
  have gs (x : ℤ) : g (x+1)-g x=1-indicator (A x)-indicator (A (x+N)) := by
    have e := secondProfileStep m p K x
    change g (x+1)-g x=1-indicator (A x)-indicator (A (x+(m:ℤ)+1)) at e
    rw [show x+(m:ℤ)+1=x+N by dsimp [N,M]; omega] at e
    exact e
  have gp (x : ℤ) : g (x+N)-g x=Q+indicator (L x)*(1-indicator (p x)-indicator (p (x+1))) := by
    rw [hLf]
    exact secondProfileJump m p K hp hK x
  have route (x : ℤ) : g (U x)-g x=Q*(1-2*indicator (A x)) :=
    profileOnShort (by omega) hP (by omega) frame K hK fac x
  have Ushape (x : ℤ) : U x=if L x then (if p x then x-M else x+M) else x+N := by
    unfold U nextShort L
    rw [compByPhase,show x+(m:ℤ)+1=x+N by dsimp [N,M]; omega]
  have Jdef (x : ℤ) : J x=U x-N-1 := by
    change U x-(m:ℤ)-2=U x-N-1
    dsimp [N,M]; omega
  have jCases (x : ℤ) : J x=if A x then x-2*N else if L x then x-2 else x-1 := by
    rw [Jdef,Ushape,auxA]
    cases hL : L x <;> cases hpx : p x <;> simp [hL,hpx] <;> dsimp [N] <;> omega
  have jdec (x : ℤ) : J x< x := by
    rw [jCases]
    split_ifs <;> omega
  have Ulow (x : ℤ) (hp0 : p x=true) (hL0 : L x=true) : U x=x-M := by
    simp [Ushape,hp0,hL0]
  have Uend (x : ℤ) (hL0 : L x=true) : L (U x)=false := by
    have hU : U x=compF m F x := by unfold U nextShort L at *; rw [if_pos hL0]
    have e : L (U x-M-1)=true := by
      rw [hU]
      exact (compLongConserved (by omega) hP (by omega) frame x).trans hL0
    by_contra! z
    have zz : L (U x)=true := by cases z0 : L (U x) <;> simp_all
    exact secondLongDisjoint (by omega) frame _ ⟨zz,e⟩
  have Uno (x : ℤ) (hx : L x=false) : U x=x+N := by simp [Ushape,hx]
  have adis (x : ℤ) : ¬ (A x=true ∧ A (x+N)=true) := by
    rintro ⟨a0,a1⟩
    exact ldis x ⟨((aTrue x).mp a0).2,((aTrue (x+N)).mp a1).2⟩
  have gSlopes (x : ℤ) : g x≤ g (x+1) ∧ g (x+1)≤ g x+1 := by
    have e := gs x
    have he := adis x
    cases a0 : A x <;> cases a1 : A (x+N)
    · simp [a0,a1,indicator] at e
      omega
    · simp [a0,a1,indicator] at e
      omega
    · simp [a0,a1,indicator] at e
      omega
    · exact False.elim (he ⟨a0,a1⟩)
  have growA (x : ℤ) (he : g (x+1)=g x+1) : A x=false := by
    have e := gs x
    have e1 := indRange (A (x+N))
    cases a0 : A x
    · rfl
    · simp [a0,indicator] at e
      omega
  have flatA (x : ℤ) (he : g (x+1)=g x) : U (U x)=x+1 := by
    have e := gs x
    by_cases a0 : A x=true
    · obtain ⟨e0,e1⟩ := (aTrue x).mp a0
      have q := Ulow x e0 e1
      rw [Uno (U x) (Uend x e1),q]
      dsimp [N]
      omega
    · have ha0 : A x=false := by
        cases z : A x
        · rfl
        · exact False.elim (a0 z)
      rw [ha0] at e
      have a1 : A (x+N)=true := by
        cases z : A (x+N)
        · simp [z,indicator] at e
          omega
        · rfl
      obtain ⟨e0,e1⟩ := (aTrue (x+N)).mp a1
      have l0 : L x=false := by
        by_contra! zz
        have zl : L x=true := by cases z : L x <;> simp_all
        exact ldis x ⟨zl,e1⟩
      rw [Uno x l0,Ulow (x+N) e0 e1]
      dsimp [N]
      omega
  have flips : ∀ x, b (U x)= !(b x) := colorHFlip (by omega) hP (by omega) frame
  obtain ⟨f,flip,factors⟩ := factorColor g U A b Q P0 (2*M*Q) p0pos drPos
    gdr gSlopes route growA flatA flips
  have hres (x : ℤ) :
      h x-h (J x)-N*indicator (A x)≤1 := by
    have e0 := h1 x
    have e1 := h1 (x-1)
    have b0 := indRange (p x)
    have b1 := indRange (p (x-1))
    by_cases a0 : A x=true
    · have px := ((aTrue x).mp a0).1
      have j0 : J x=(x-2)-2*M := by rw [jCases,if_pos a0]; dsimp [N]; omega
      rw [j0,hbwd,a0]
      rw [px] at e0
      rw [show x-1-1=x-2 by omega] at e1
      simp [indicator] at e0 ⊢
      dsimp [N]
      omega
    · cases hl : L x
      · rw [jCases,if_neg a0,if_neg (by simp [hl])]
        have aFalse := aFalseL x hl
        simp [indicator,aFalse]
        omega
      · rw [jCases,if_neg a0,if_pos hl]
        have px : p x=false := by
          cases he : p x
          · rfl
          · exact False.elim (a0 ((aTrue x).2 ⟨he,hl⟩))
        have aFalse := aFalseP x px
        simp [px,indicator] at e0
        simp [aFalse,indicator]
        have eq : x-1-1=x-2 := by omega
        rw [eq] at e1
        omega
  have gres (x : ℤ) :
      g x-g (J x)-2*Q*indicator (A x)≤2 := by
    let z := J x
    have e0 : U x=z+N+1 := by have := Jdef x; dsimp [z]; omega
    have hr := route x
    rw [e0] at hr
    have he : g x-g z-2*Q*indicator (A x)=g (z+N+1)-g z-Q := by
      nlinarith only [hr]
    have q0 := gp z
    have q1 := (gSlopes (z+N)).2
    have bd : indicator (L z)*(1-indicator (p z)-indicator (p (z+1)))≤1 := by
      cases a : L z <;> cases b : p z <;> cases c : p (z+1) <;> decide
    change g x-g z-2*Q*indicator (A x)≤2
    rw [he]
    omega
  have exchange (x : ℤ) (h0 : K (h x)=false) (h2 : K (h (J x))=false)
      (h1x : h x-h (J x)-N*indicator (A x)=1) :
      g x-g (J x)-2*Q*indicator (A x)=1 := by
    have l0 : L x=false := (hLf x).trans h0
    have l1 : L (J x)=false := (hLf (J x)).trans h2
    have a0 := aFalseL x l0
    have a1 := aFalseL (J x) l1
    have jq : J x=x-1 := by simp [jCases,a0,l0]
    have hs0 := h1 x
    rw [jq,a0] at h1x
    simp [indicator] at h1x
    have px : p x=true := by
      cases he : p x
      · simp [he,indicator] at hs0
        exfalso
        omega
      · rfl
    have pn : p (J x+N)=false := by
      have e : x-1+N=x+M := by dsimp [N]; omega
      rw [jq,e,hp,px]
      rfl
    have a2 := aFalseP (J x+N) pn
    have e := gs (J x)
    rw [show J x+1=x by omega,a1,a2] at e
    simpa [a0,indicator] using e
  by_contra! ha
  have fb := frame.outer 2 (by omega) a
  have ade : D a=true := (longHForward m F a).mpr (by omega)
  have dCons (x : ℤ) : D (J x)=D x := longHConserved (by omega) hP (by omega) frame x
  have dKeep (x : ℤ) (hd : D x=true) (i : ℕ) : D (orbit J x i)=true := by
    induction i with
    | zero => exact hd
    | succ i ih => exact (dCons _).trans ih
  let PP := 2*m*(m+1)
  have ppPos : 0< PP := by
    dsimp [PP]
    exact mul_pos (by omega) (by omega)
  have eqPP : (PP:ℤ)=P0 := by simp [PP,P0,N,M]
  obtain ⟨i,k,hk,w,hw,close⟩ := closingSegment J PP ppPos jdec a
  let z := orbit J a i
  let t (j : ℕ) := orbit J z j
  let aa (j : ℕ) := A (t j)
  have htail : t 0=t k+w*P0 := by
    rw [eqPP] at close
    exact close
  have tnext (j : ℕ) : t (j+1)=J (t j) := rfl
  have dtrue (j : ℕ) : D (t j)=true := dKeep z (dKeep a ade i) j
  have hturn : h (t 0)=h (t k)+w*(M*N) := by
    rw [htail]
    exact affineInt h P0 (M*N) hdr (t k) w
  have gturn : g (t 0)=g (t k)+w*(2*M*Q) := by
    rw [htail]
    exact affineInt g P0 (2*M*Q) gdr (t k) w
  have aStep (j : ℕ) (hj : j< k) (he : aa j=true) : t (j+1)=t j-2*N := by
    rw [tnext,jCases,if_pos he]
  have short := cycleHasShort (m/2) (by omega) M N P0 w (by dsimp [M]; omega)
      rfl rfl hw t k aa p hp (fun j _ he => ((aTrue (t j)).mp he).1) aStep htail
  have Mpos : 0< M := by dsimp [M]; omega
  have stepX (j : ℕ) (_ : j< k) : 2*N*indicator (aa j)≤ t j-t (j+1) := by
    rw [tnext,jCases]
    change 2*N*indicator (A (t j)) ≤ _
    cases h0 : A (t j) <;> cases h1 : L (t j) <;> simp [indicator,h0,h1] <;> omega
  have strX : ∃ j< k, 2*N*indicator (aa j)< t j-t (j+1) := by
    obtain ⟨j,hj,he⟩ := short
    refine ⟨j,hj,?_⟩
    change 2*N*indicator (A (t j)) < _
    change A (t j)=false at he
    rw [tnext,jCases]
    cases hL : L (t j) <;> simp [indicator,he,hL]
  apply corrected_cycle_conflict M N Q P0 w Mpos QN hQ rfl t k aa K f h g hK flip
    htail hturn gturn stepX strX
  · intro j hj
    rw [tnext]
    exact hres (t j)
  · intro j hj
    rw [tnext]
    exact gres (t j)
  · intro j hj
    rw [factors]
    exact longColor (dtrue j)
  · exact holes
  · intro j hj h0 h2 he
    rw [tnext] at h2 he ⊢
    exact exchange (t j) h0 h2 he

theorem officialH2 :
  ∀ C : ℕ → ℕ → ℕ,
    ((∀ i, C 0 i = (if i = 0 then 2 else if i = 2 then 0 else i) ∧
             C i 0 = (if i = 0 then 2 else if i = 2 then 0 else i)) ∧
      ∀ i j : ℕ, 0 < i → 0 < j →
        IsLeast {v : ℕ | (∀ a < i, C a j ≠ v) ∧ (∀ b < j, C i b ≠ v)} (C i j)) →
    ∀ k : ℕ, 2 ≤ k →
      let m := 4*k
      let t := 8*k-1
      (∃ N, ∀ a < t, ∀ j, N ≤ C a j → C a j < j+m) →
      ∃ B, ∀ j, B ≤ C (t+1+1) j → C (t+1+1) j ≤ j+(m+1) := by
  intro C hc k hk
  exact exactH2_of_evenFrame evenFrameNoLong hc k hk


end ThirdOneLucky

theorem OMA.solution : OMA.R_oeis_a006018_R1_H2_R1.H2 := ThirdOneLucky.officialH2
