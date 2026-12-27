import FormalConjectures.Millennium.PvsNP

/-!
The deterministic simulation ignores random bits. Original proof by
@ashnewmanjones (#469), with prior refinements by @dmae97, @MMexicann and @taco2815.
Shortening by @science-prince from upstream c78e962c.
The preparation phases clear their temporary option before jumping. This removes
it from their invariants; exact phase lengths leave the time inequality to the end.
-/
-- Credit: @ashnewmanjones, @dmae97, @MMexicann, @taco2815, @science-prince
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_subset_BPP.lean

open Turing Computability ComplexityTheory
open Function BitstringEncoding TM2 List
open Polynomial hiding update

namespace PS

abbrev LB := List Bool
abbrev OB := Option Bool

def R {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  (flip bind f)^[m] (some a) = b

lemma R.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂}
    (h₁ : R f a (some b) m₁) (h₂ : R f b c m₂) : R f a c (m₂ + m₁) := by
  unfold R at *; rw [iterate_add_apply, h₁, h₂]

inductive Ph | p | r | m deriving DecidableEq
instance : Fintype Ph := ⟨{.p,.r,.m}, by rintro (_|_|_) <;> simp⟩

variable (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool)

abbrev G : Bool ⊕ M.K → Type := fun k => Sum.casesOn k (fun _ => Bool) M.Γ
abbrev St := ∀ k, List (M.Γ k)

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

abbrev Q := Stmt (G M) (M.Λ ⊕ Ph) (M.σ × OB)

@[local simp] def popB (k : Bool) : Q M → Q M :=
  .pop (.inl k) (fun v o => (v.1, o))

@[local simp] def go (l : M.Λ ⊕ Ph) : Q M :=
  .load (fun v => (v.1, none)) (.goto fun _ => l)

@[local simp] def prg : M.Λ ⊕ Ph → Q M
  | .inl l => lS M (M.m l)
  | .inr .p =>
    popB M false <| .branch (·.2 == some true)
      (popB M false <| .push (.inl true) (·.2.getD false) (go M (.inr .p)))
      (go M (.inr .r))
  | .inr .r =>
    popB M false <| .branch (·.2.isSome) (go M (.inr .r)) (go M (.inr .m))
  | .inr .m =>
    popB M true <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (fun v => e.symm (v.2.getD false)) (go M (.inr .m)))
      (go M (.inl M.main))

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin
  { K := Bool ⊕ M.K, k₀ := .inl false, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr .p, σ := M.σ × OB, initialState := (M.initialState, none),
    Γk₀Fin := inferInstanceAs (Fintype Bool), m := prg M e }

@[local simp] def mk (i a : LB) (S : St M) : ∀ k : Bool ⊕ M.K, List (G M k)
  | .inl false => i | .inl true => a | .inr k => S k

variable {M e}

@[simp] lemma upd (i a : LB) (S : St M) :
    (∀ i', update (mk M i a S) (.inl false) i' = mk M i' a S) ∧
    (∀ a', update (mk M i a S) (.inl true) a' = mk M i a' S) ∧
    (∀ k v, update (mk M i a S) (.inr k) v = mk M i a (update S k v)) := by
  refine ⟨fun i' => ?_, fun a' => ?_, fun k v => ?_⟩ <;>
    (funext k'; rcases k' with (_ | _) | _ <;> simp [update, mk])
  split <;> subst_vars <;> rfl

@[local simp] def lC (c : M.Cfg) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] [] c.stk⟩
@[local simp] def cf (l : Ph) (i a : LB) (S : St M) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState, none), mk M i a S⟩

lemma sA (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : St M) :
    stepAux (lS M q) (v, none) (mk M [] [] S) = lC (e := e) (stepAux q v S) := by
  induction q generalizing v S <;> simp only [lS, stepAux, upd] <;>
    try first | rfl | apply_assumption
  case branch f _ _ i j => cases f v <;> first | exact i v S | exact j v S

lemma it (n : ℕ) (o : Option M.Cfg) :
    (flip bind (N M e).step)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC := by
  refine ((Semiconj.iterate_right ?_ n) o).symm
  rintro (_ | ⟨_ | l, v, S⟩) <;> [rfl; rfl; exact congrArg some (sA (M.m l) v S).symm]

lemma st1 (l : Ph) (i a : LB) (S : St M) {d : (N M e).Cfg}
    (h : stepAux (prg M e (.inr l)) (M.initialState, none) (mk M i a S) = d) :
    R (N M e).step (cf l i a S) (some d) 1 := congrArg some h

lemma rp (s r a : LB) (S : St M) :
    R (N M e).step (cf .p (delimit s ++ r) a S)
      (some (cf .r r (s.reverse ++ a) S)) (s.length + 1) := by
  induction s generalizing a with
  | nil => exact st1 .p _ a S (by simp <;> rfl)
  | cons c s ih =>
    simpa [delimit, reverse_cons, append_assoc] using
      (st1 .p _ a S (by simp <;> rfl)).tr (ih (c :: a))

lemma rr (t a : LB) (S : St M) :
    R (N M e).step (cf .r t a S) (some (cf .m [] a S)) (t.length + 1) := by
  induction t with
  | nil => exact st1 .r [] a S (by simp <;> rfl)
  | cons b t ih =>
    simpa using (st1 .r (b :: t) a S (by simp <;> rfl)).tr ih

lemma rm (a : LB) (S : St M) :
    R (N M e).step (cf .m [] a S)
      (some (lC ⟨some M.main, M.initialState, update S M.k₀ ((a.map e.symm).reverse ++ S M.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing S with
  | nil => simpa using st1 .m [] [] S (by simp <;> rfl)
  | cons c a ih =>
    have := (st1 .m [] (c :: a) S (by simp <;> rfl)).tr (ih _)
    simpa [update_idem, reverse_cons, append_assoc] using this

lemma hl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC, haltList]; congr 1; funext k
  rcases k with (_ | _) | k <;> [rfl; rfl; skip]
  simp only [mk]
  split <;> split <;> subst_vars <;> first | rfl | simp_all [N]
  rename_i h e
  exact (h (Sum.inr_injective e)).elim

end PS

open PS in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  let tm := M.tm
  let ia := M.inputAlphabet
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N tm ia, inputAlphabet := Equiv.refl Bool,
    outputAlphabet := M.outputAlphabet, time := X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1
  let t := bitEncode p.2
  let E := delimit s ++ t
  have hi : initList (N tm ia) (delimit s ++ t) =
      cf .p (delimit s ++ t) [] (fun _ => []) := by
    simp only [initList, cf]; congr 1; funext k; rcases k with (_ | _) | _ <;> rfl
  have hM : update (fun _ => []) tm.k₀ (s.map ia.symm) =
      (initList tm (s.map ia.invFun)).stk := by
    funext k
    simp only [initList]
    split <;> subst_vars <;> simp [update, *]
  obtain ⟨⟨k, hk⟩, hkl⟩ := M.outputsFun p.1
  change k ≤ M.time.eval s.length at hkl
  have h4 := it (M := tm) (e := ia) k (some (initList tm (s.map ia.invFun)))
  erw [hk] at h4
  simp only [Option.map_some, hl] at h4
  have h1 := rp (M := tm) (e := ia) s t [] (fun _ => [])
  have h2 := rr (M := tm) (e := ia) t s.reverse (fun _ => [])
  have h3 := rm (M := tm) (e := ia) s.reverse (fun _ => [])
  simp only [append_nil, map_reverse, reverse_reverse, length_reverse] at h1 h2 h3
  rw [hM] at h3
  have hrun := hi ▸ ((h1.tr h2).tr h3).tr (m₂ := k) h4
  have hb : k + (s.length + 1 + (t.length + 1 + (s.length + 1))) ≤
      (X + 2 + M.time).eval E.length := by
    rw [Nat.add_comm k]
    simp only [E, length_append, length_delimit, eval_add, eval_X, eval_ofNat]
    refine Nat.add_le_add (by omega) (le_trans hkl ?_)
    simp_rw [eval_eq_sum_range]
    gcongr; omega
  change TM2OutputsInTime (N tm ia) (List.map id E) _ _
  rw [List.map_id]
  exact Classical.choice ⟨⟨⟨_, hrun⟩, hb⟩⟩
