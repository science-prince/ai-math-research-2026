import OMAReductions.R_oeis_a261314_R1

private lemma nonprime_pos_infinite : Set.Infinite {k : ℕ | 0 < k ∧ ¬ k.Prime} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * (m + 2)) ?_ ?_
  · intro x y h
    dsimp only at h
    omega
  · intro m
    refine ⟨by omega, ?_⟩
    intro hp
    have hdiv : 2 ∣ 2 * (m + 2) := ⟨m + 2, rfl⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h1 | h2
    · omega
    · omega

private lemma f_pos (n : ℕ) (_ : 1 ≤ n) : 1 ≤ OMA.S_oeis_a261314.f n := by
  unfold OMA.S_oeis_a261314.f
  split_ifs with h
  · have hp : Nat.Prime (Nat.nth Nat.Prime (n / 2 - 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact le_trans (by decide) hp.two_le
  · have hnp : 0 < Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((n + 1) / 2 - 1) ∧
        ¬ (Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((n + 1) / 2 - 1)).Prime :=
      Nat.nth_mem_of_infinite nonprime_pos_infinite _
    exact hnp.1

private lemma f_injOn : Set.InjOn OMA.S_oeis_a261314.f {n : ℕ | 1 ≤ n} := by
  intro m hm n hn hmn
  change 1 ≤ m at hm
  change 1 ≤ n at hn
  unfold OMA.S_oeis_a261314.f at hmn
  split_ifs at hmn with hm2 hn2
  · have heq := Nat.nth_injective Nat.infinite_setOfPred_prime hmn
    omega
  · exfalso
    have hp : Nat.Prime (Nat.nth Nat.Prime (m / 2 - 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hnp : 0 < Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((n + 1) / 2 - 1) ∧
        ¬ (Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((n + 1) / 2 - 1)).Prime :=
      Nat.nth_mem_of_infinite nonprime_pos_infinite _
    rw [hmn] at hp
    exact hnp.2 hp
  · exfalso
    have hp : Nat.Prime (Nat.nth Nat.Prime (n / 2 - 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hnp : 0 < Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((m + 1) / 2 - 1) ∧
        ¬ (Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) ((m + 1) / 2 - 1)).Prime :=
      Nat.nth_mem_of_infinite nonprime_pos_infinite _
    rw [← hmn] at hp
    exact hnp.2 hp
  · have heq := Nat.nth_injective nonprime_pos_infinite hmn
    omega

private lemma a_pos (n : ℕ) : 1 ≤ OMA.S_oeis_a261314.a n := by
  induction n with
  | zero =>
    change 1 ≤ 34
    omega
  | succ n ih =>
    have hstep :
        OMA.S_oeis_a261314.a (n + 1) = OMA.S_oeis_a261314.f (OMA.S_oeis_a261314.a n) :=
      Function.iterate_succ_apply' OMA.S_oeis_a261314.f n 34
    rw [hstep]
    exact f_pos (OMA.S_oeis_a261314.a n) ih

theorem OMA.solution : OMA.R_oeis_a261314_R1.H1 :=
  ⟨f_injOn, a_pos⟩
