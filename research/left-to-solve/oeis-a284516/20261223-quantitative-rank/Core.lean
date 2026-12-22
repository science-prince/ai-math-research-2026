import Lean

namespace DecimalRank

def Inj {A B : Type} (f : A → B) : Prop :=
  ∀ i j, f i = f j → i = j

theorem fin_injection_le (n : Nat) :
    ∀ m (f : Fin n → Fin m), Inj f → n ≤ m := by
  induction n with
  | zero =>
    intros
    omega
  | succ n ih =>
    intro m f hf
    cases m with
    | zero => exact (f ⟨0, Nat.zero_lt_succ n⟩).elim0
    | succ m =>
      let z : Fin (m + 1) := f ⟨0, by omega⟩
      let e (i : Fin n) : Fin (n + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
      have ne (i : Fin n) : (f (e i)).val ≠ z.val := by
        intro h
        have he : e i = ⟨0, by omega⟩ := hf _ _ (Fin.ext h)
        have hx := congrArg Fin.val he
        change i.val + 1 = 0 at hx
        omega
      let dep (i : Fin n) := (f (e i)).val
      let g (i : Fin n) : Fin m :=
        ⟨if dep i < z.val then dep i else dep i - 1, by
          have h := (f (e i)).isLt
          have hz := z.isLt
          have hne := ne i
          change dep i < m + 1 at h
          change dep i ≠ z.val at hne
          split <;> omega⟩
      have hg : Inj g := by
        intro i j h
        have he := congrArg Fin.val h
        change (if dep i < z.val then dep i else dep i - 1) =
          (if dep j < z.val then dep j else dep j - 1) at he
        have hi := ne i
        have hj := ne j
        change dep i ≠ z.val at hi
        change dep j ≠ z.val at hj
        have hsame : dep i = dep j := by split at he <;> split at he <;> omega
        have hh := congrArg Fin.val (hf (e i) (e j) (Fin.ext hsame))
        change i.val + 1 = j.val + 1 at hh
        exact Fin.ext (by omega)
      have := ih m g hg
      omega

def NoEarlier (a : Nat → Nat) (n x : Nat) : Prop :=
  ∀ j, j < n → a j ≠ x

def Greedy (a : Nat → Nat) (eligible : Nat → Nat → Prop) : Prop :=
  ∀ n x, 0 < n → NoEarlier a n x → eligible n x → a n ≤ x

/-- Quantitative bridge charging. Apart from the latest index (handled by
    directly offering the target), every spent bridge charges its successor,
    which must be smaller than the target if the latter is still missing. -/
theorem bridge_bound
    (a rank : Nat → Nat) (eligible : Nat → Nat → Prop)
    {n m cap r : Nat} (hn : 0 < n) (hmcap : m ≤ cap)
    (greedy : Greedy a eligible) (unique : Inj a)
    (missing : NoEarlier a n m)
    (b : Fin (r + 1) → Nat) (distinct : Inj b)
    (available : ∀ i, eligible n (b i)) (bounded : ∀ i, b i ≤ cap)
    (suffix : ∀ i j, a j = b i → eligible (j + 1) m)
    (rankBound : ∀ j, j < n → a j < m → rank (a j) < r)
    (rankInj : ∀ j k, j < n → k < n → a j < m → a k < m →
      rank (a j) = rank (a k) → a j = a k) : a n ≤ cap := by
  apply Classical.byContradiction
  intro hcap
  have used (i : Fin (r+1)) : ∃ j, j < n ∧ a j = b i := by
    apply Classical.byContradiction
    intro h
    have unused : NoEarlier a n (b i) := by
      intro j hj hbj
      exact h ⟨j,hj,hbj⟩
    exact hcap (Nat.le_trans (greedy n (b i) hn unused (available i)) (bounded i))
  let at_ (i : Fin (r+1)) := Classical.choose (used i)
  have ht (i : Fin (r+1)) : at_ i < n ∧ a (at_ i) = b i :=
    Classical.choose_spec (used i)
  have hnext (i : Fin (r+1)) : at_ i + 1 < n := by
    have hb := (ht i).1
    apply Classical.byContradiction
    intro hx
    have he : at_ i + 1 = n := by omega
    have hvalid := suffix i (at_ i) (ht i).2
    rw [he] at hvalid
    exact hcap (Nat.le_trans (greedy n m hn missing hvalid) hmcap)
  have smaller (i : Fin (r+1)) : a (at_ i + 1) < m := by
    have hu : NoEarlier a (at_ i+1) m := by
      intro j hj
      exact missing j (Nat.lt_trans hj (hnext i))
    have hle := greedy (at_ i+1) m (by omega) hu (suffix i (at_ i) (ht i).2)
    have hne := missing (at_ i+1) (hnext i)
    omega
  let charge (i : Fin (r+1)) : Fin r :=
    ⟨rank (a (at_ i + 1)),rankBound (at_ i+1) (hnext i) (smaller i)⟩
  have hi : Inj charge := by
    intro i j h
    have hh := rankInj (at_ i+1) (at_ j+1) (hnext i) (hnext j)
      (smaller i) (smaller j) (congrArg Fin.val h)
    have hj := unique _ _ hh
    have he : at_ i = at_ j := by omega
    apply distinct
    exact (ht i).2.symm.trans ((congrArg a he).trans (ht j).2)
  have := fin_injection_le (r+1) r charge hi
  omega

/-- Number of bounded terms yields a hitting-time bound without assuming
    separately that the target will ever be generated. Zero-based indexing. -/
theorem bounded_prefix_hits
    (a countRank : Nat → Nat) {m cap N : Nat}
    (hseed : a 0 ≤ cap) (unique : Inj a)
    (whileMissing : ∀ j, 0 < j → NoEarlier a j m → a j ≤ cap)
    (hcount : ∀ j, a j ≤ cap → countRank (a j) < N)
    (hinj : ∀ j k, a j ≤ cap → a k ≤ cap →
      countRank (a j) = countRank (a k) → a j = a k) :
    ∃ j < N, a j = m := by
  apply Classical.byContradiction
  intro h
  have hcap (j : Fin (N+1)) : a j.val ≤ cap := by
    by_cases hj : j.val = 0
    · simpa only [hj] using hseed
    · apply whileMissing j.val (by omega)
      intro k hk he
      exact h ⟨k,by have := j.isLt; omega,he⟩
  let f (j : Fin (N+1)) : Fin N := ⟨countRank (a j.val),hcount j.val (hcap j)⟩
  have hf : Inj f := by
    intro i j h
    exact Fin.ext (unique _ _ (hinj i.val j.val (hcap i) (hcap j) (congrArg Fin.val h)))
  have := fin_injection_le (N+1) N f hf
  omega

def led (s : List Nat) : Prop := ∃ x l, s = x::l ∧ x ≠ 0
def stripZero (s : List Nat) : List Nat := s.dropWhile (fun x => x == 0)

theorem zero_padding_remove (k : Nat) (payload : List Nat) (h : led payload) :
    stripZero (List.replicate k 0 ++ payload) = payload := by
  rcases h with ⟨x,l,rfl,hx⟩
  induction k with
  | zero => simp [stripZero,hx]
  | succ k ih => simpa [List.replicate_succ,stripZero] using ih

theorem take_drop_extract (left word right : List Nat) :
    ((left ++ word ++ right).drop left.length).take word.length = word := by
  simp

/-- Prefix tag fixes the two external lengths; the leading-zero run then
    fixes the alignment without encoding either the concrete graph state
    or the decimal word length. -/
theorem bridge_strip_injective
    {p q l l' w w' r r' : List Nat} {k k' : Nat}
    (hl : led (l ++ w ++ r)) (hr : led (l' ++ w' ++ r'))
    (hTag : p.length = q.length)
    (hCode : p = q → l.length = l'.length ∧ r.length = r'.length)
    (heq : p ++ List.replicate k 0 ++ (l ++ w ++ r) =
      q ++ List.replicate k' 0 ++ (l' ++ w' ++ r')) : w = w' := by
  have hpq : p = q := by
    have hh := congrArg (List.take p.length) heq
    simpa [List.append_assoc, ← hTag] using hh
  have hll := (hCode hpq).1
  have hrr := (hCode hpq).2
  have htail := congrArg (List.drop p.length) heq
  have he : List.replicate k 0 ++ (l ++ w ++ r) =
    List.replicate k' 0 ++ (l' ++ w' ++ r') := by
    simpa [List.append_assoc, ← hTag] using htail
  have hs := congrArg stripZero he
  rw [zero_padding_remove k _ hl, zero_padding_remove k' _ hr] at hs
  have hL := congrArg List.length hs
  simp only [List.length_append, hll, hrr] at hL
  have hw : w.length = w'.length := by omega
  have ht := congrArg (fun s => (s.drop l.length).take w.length) hs
  change ((l ++ w ++ r).drop l.length).take w.length =
    ((l' ++ w' ++ r').drop l.length).take w.length at ht
  rw [take_drop_extract l w r, hll, hw, take_drop_extract l' w' r'] at ht
  exact ht

#print axioms fin_injection_le
#print axioms bridge_bound
#print axioms bounded_prefix_hits
#print axioms zero_padding_remove
#print axioms take_drop_extract
#print axioms bridge_strip_injective

end DecimalRank
