import Std
namespace ApexRecolor

theorem exchange {V : Type} [DecidableEq V] (adj : V → V → Prop)
    (sym : ∀ {p q}, adj p q → adj q p) (loopless : ∀ p, ¬adj p p)
    (u z : V) (huz : u ≠ z) (c : V → Nat) (label fresh bound : Nat)
    (hl : label < bound) (hf : fresh < bound) (hdiff : label ≠ fresh)
    (hc : ∀ p, p ≠ u → c p < bound)
    (proper : ∀ p q, p ≠ u → q ≠ u → adj p q → c p ≠ c q)
    (unique : ∀ q, q ≠ u → q ≠ z → adj u q → c q ≠ label)
    (freshOK : ∀ q, q ≠ u → q ≠ z → adj z q → c q ≠ fresh) :
    ∃ d : V → Nat, (∀ p, d p < bound) ∧
      (∀ p q, adj p q → d p ≠ d q) ∧ d u = label ∧ d z = fresh := by
  let d : V → Nat := fun p => if p = u then label else if p = z then fresh else c p
  refine ⟨d, ?_, ?_, by simp [d], by simp [d, Ne.symm huz]⟩
  · intro p
    by_cases hpu : p = u
    · simp [d,hpu,hl]
    · by_cases hpz : p = z
      · simp [d,hpz,hf,Ne.symm huz]
      · simp [d,hpu,hpz,hc p hpu]
  · intro p q hpq
    by_cases hpu : p = u
    · subst p
      have hqu : q ≠ u := fun he => loopless u (he ▸ hpq)
      by_cases hqz : q = z
      · simp [d,hqz,hdiff,Ne.symm huz]
      · simpa [d,hqu,hqz] using (unique q hqu hqz hpq).symm
    · by_cases hqu : q = u
      · subst q
        by_cases hpz : p = z
        · simp [d,hpz,Ne.symm hdiff,Ne.symm huz]
        · simpa [d,hpu,hpz] using unique p hpu hpz (sym hpq)
      · by_cases hpz : p = z
        · subst p
          have hqz : q ≠ z := fun he => loopless z (he ▸ hpq)
          simpa [d,hpu,hqu,hqz] using (freshOK q hqu hqz hpq).symm
        · by_cases hqz : q = z
          · subst q
            simpa [d,hpu,hqu,hpz] using freshOK p hpu hpz (sym hpq)
          · simpa [d,hpu,hqu,hpz,hqz] using proper p q hpu hqu hpq

end ApexRecolor
#print axioms ApexRecolor.exchange
