import FormalConjectures.Millennium.PvsNP

/-!
Based on the verified shortening by @science-prince at bfc51568 and the
prior work of @ashnewmanjones (#469), @dmae97, @MMexicann and @taco2815.
Use the original input stack for both phases of its lifecycle. Only one
new stack is needed; it reverses the data while the residue is cleared.
-/
-- Credit: @ashnewmanjones, @dmae97, @MMexicann, @taco2815, @science-prince
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_subset_BPP.lean

open Turing Computability ComplexityTheory Function BitstringEncoding TM2 List
open Polynomial hiding update

namespace PS

def R {σ} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) :=
  (flip bind f)^[m] (some a) = b

lemma R.tr {σ} {f : σ → Option σ} {a b : σ} {c : Option σ} {m n}
    (h : R f a (some b) m) (k : R f b c n) : R f a c (n + m) := by
  unfold R at *; rw [iterate_add_apply, h, k]

abbrev Ph := Fin 3

variable (M : FinTM2)

abbrev A := M.Γ M.k₀
abbrev G : Unit ⊕ M.K → Type := Sum.elim (fun _ => A M) M.Γ
abbrev S := ∀ k, List (M.Γ k)
abbrev V := M.σ × Option (A M)

def lS : Stmt M.Γ M.Λ M.σ → Stmt (G M) (M.Λ ⊕ Ph) (V M)
  | .push k f q => .push (.inr k) (fun v => f v.1) (lS q)
  | .peek k f q => .peek (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .pop k f q => .pop (.inr k) (fun v o => (f v.1 o, v.2)) (lS q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lS q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (lS q₁) (lS q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

variable (e : A M ≃ Bool)

abbrev Q := Stmt (G M) (M.Λ ⊕ Ph) (V M)
@[local simp] def pl : Q M → Q M := .pop (.inr M.k₀) (fun v o => (v.1,o))
@[local simp] def prg : M.Λ ⊕ Ph → Q M
  | .inl l => lS M (M.m l)
  | .inr ⟨0,_⟩ =>
    pl M <| .branch (fun v => v.2.map e == some true)
      (pl M <|
        .push (.inl ()) (·.2.getD (e.symm false)) <| .goto fun _ => .inr 0)
      (.goto fun _ => .inr 1)
  | .inr ⟨1,_⟩ =>
    pl M <|
      .branch (·.2.isSome) (.goto fun _ => .inr 1) (.goto fun _ => .inr 2)
  | .inr _ =>
    .pop (.inl ()) (fun v o => (v.1,o)) <| .branch (·.2.isSome)
      (.push (.inr M.k₀) (·.2.getD (e.symm false)) <| .goto fun _ => .inr 2)
      (.goto fun _ => .inl M.main)

def N : FinTM2 :=
  letI := M.kFin; letI := M.ΛFin; letI := M.σFin; letI := M.Γk₀Fin
  { K := Unit ⊕ M.K, k₀ := .inr M.k₀, k₁ := .inr M.k₁, Γ := G M, Λ := M.Λ ⊕ Ph,
    main := .inr 0, σ := V M, initialState := (M.initialState, none), Γk₀Fin := M.Γk₀Fin,
    m := prg M e }

@[local simp] def mk (a : List (A M)) (s : S M) : ∀ k : Unit ⊕ M.K, List (G M k)
  | .inl _ => a | .inr k => s k

@[simp] lemma upd (a : List (A M)) (s : S M) :
    (∀ a', update (mk M a s) (.inl ()) a' = mk M a' s) ∧
    (∀ k v, update (mk M a s) (.inr k) v = mk M a (update s k v)) := by
  constructor <;> intros <;> funext j <;> rcases j with (⟨⟩|j) <;> simp [update,mk] <;> split <;>
    subst_vars <;> rfl

variable {M e}

def lC (c : M.Cfg) : (N M e).Cfg := ⟨c.l.map .inl, (c.var, none), mk M [] c.stk⟩
@[local simp] def cf (l : Ph) (o : Option (A M)) (i a : List (A M)) : (N M e).Cfg :=
  ⟨some (.inr l), (M.initialState,o), mk M a (update (fun _ => []) M.k₀ i)⟩

lemma sA (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : S M) :
    stepAux (lS M q) (v, none) (mk M [] s) = lC (e := e) (stepAux q v s) := by
  induction q generalizing v s <;> simp only [lS, stepAux, upd] <;>
    try first | rfl | apply_assumption
  case branch f _ _ i j => cases f v <;> first | exact i v s | exact j v s

lemma it (n : ℕ) (o : Option M.Cfg) :
    (flip bind (N M e).step)^[n] (o.map lC) = ((flip bind M.step)^[n] o).map lC := by
  refine ((Semiconj.iterate_right ?_ n) o).symm
  rintro (_ | ⟨_ | l, v, s⟩) <;> [rfl; rfl; exact congrArg some (sA (M.m l) v s).symm]

lemma st (l : Ph) (o : Option (A M)) (i a : List (A M)) {d : (N M e).Cfg}
    (h : (N M e).step (cf l o i a) = some d) :
    R (N M e).step (cf l o i a) (some d) 1 := h

lemma rp (s : List Bool) (r a : List (A M)) (o : Option (A M)) :
    R (N M e).step (cf 0 o ((delimit s).map e.symm ++ r) a)
      (some (cf 1 (some (e.symm false)) r ((s.map e.symm).reverse ++ a))) (s.length + 1) := by
  induction s generalizing a o with
  | nil => exact st 0 o _ a (by simp [N,delimit,update_idem] <;> rfl)
  | cons b s ih =>
    simpa [delimit, reverse_cons, append_assoc] using
      (st 0 o ((delimit (b :: s)).map e.symm ++ r) a
        (by simp [N,delimit,update_idem] <;> rfl)).tr
          (ih (e.symm b :: a) (some (e.symm b)))

lemma rm (a i : List (A M)) (o : Option (A M)) :
    R (N M e).step (cf 2 o i a) (some (lC (initList M (a.reverse ++ i)))) (a.length + 1) := by
  induction a generalizing o i with
  | nil =>
    have h : (initList M i).stk = update (fun _ => []) M.k₀ i := by
      funext k; rcases eq_or_ne k M.k₀ with rfl|h <;> simp [initList,update,*]
    simp only [reverse_nil,nil_append,lC,h]
    exact st 2 o i [] (by simp [N,initList] <;> rfl)
  | cons b a ih =>
    simpa [reverse_cons,append_assoc] using
      (st 2 o i (b :: a) (by simp [N,update_idem] <;> rfl)).tr (ih (b :: i) (some b))

lemma rr (t a : List (A M)) (o : Option (A M)) :
    R (N M e).step (cf 1 o t a) (some (lC (initList M a.reverse)))
      (a.length + 1 + (t.length + 1)) := by
  induction t generalizing o with
  | nil => simpa using (st 1 o [] a (by simp [N,update_idem] <;> rfl)).tr (rm a [] none)
  | cons b t ih =>
    exact (st 1 o (b :: t) a (by simp [N,update_idem] <;> rfl)).tr (ih (some b))

lemma il (i : List (A M)) : initList (N M e) i = cf 0 none i [] := by
  simp only [initList,cf]; congr 1; funext k
  rcases k with (⟨⟩|k)
  · rfl
  · rcases eq_or_ne k M.k₀ with rfl|h <;> simp [N,mk,update,*]

lemma hl (s : List (M.Γ M.k₁)) : lC (e := e) (haltList M s) = haltList (N M e) s := by
  simp only [lC,haltList]; congr 1; funext k
  rcases k with (⟨⟩|k)
  · rfl
  · rcases eq_or_ne k M.k₁ with rfl|h <;> simp [N,mk,*]

end PS

open PS in
theorem OMA.solution : type_of% @ComplexityTheory.P_subset_BPP := by
  intro L ⟨M⟩
  let tm := M.tm
  let ia := M.inputAlphabet
  refine ⟨0, fun q => L q.1, ⟨{
    tm := N tm ia, inputAlphabet := ia,
    outputAlphabet := M.outputAlphabet, time := X + 2 + M.time,
    outputsFun := fun p => ?_ }⟩, by simp; norm_num⟩
  let s := bitEncode p.1
  let t := bitEncode p.2
  let E := delimit s ++ t
  obtain ⟨⟨k,hk⟩,hkl⟩ := M.outputsFun p.1
  change k ≤ M.time.eval s.length at hkl
  have h4 := it (e := ia) k (some (initList tm (s.map ia.symm)))
  rw [hk] at h4
  simp only [Option.map_some,hl] at h4
  have h := (rp (e := ia) s (t.map ia.symm) [] none).tr
    (rr (t.map ia.symm) ((s.map ia.symm).reverse ++ []) (some (ia.symm false)))
  simp only [append_nil,reverse_reverse,length_reverse,length_map] at h
  have hrun := h.tr (n := k) h4
  have hb : k + ((s.length + 1) + (t.length + 1) + (s.length + 1)) ≤
      (X + 2 + M.time).eval E.length := by
    simp only [E,length_append,length_delimit,eval_add,eval_X,eval_ofNat]
    rw [Nat.add_comm k]
    refine Nat.add_le_add (by omega) (le_trans hkl ?_)
    simp_rw [eval_eq_sum_range]
    gcongr; omega
  change TM2OutputsInTime (N tm ia) ((delimit s ++ t).map ia.symm) _ _
  rw [map_append]
  exact Classical.choice ⟨⟨⟨_, il _ ▸ hrun⟩,hb⟩⟩
