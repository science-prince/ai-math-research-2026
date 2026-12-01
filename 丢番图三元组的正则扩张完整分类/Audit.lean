import Proof
import Baseline

-- Parent type is checked without using the open conjecture as a proof.
example : (type_of% @_root_.DiophantineTuple.hasUniqueExtension_of_forall) =
    _root_.DiophantineTuple.HasUniqueExtensionOfForall := rfl

example (a b c r s t d : ℤ)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1) ↔
      d = a + b + c + 2 * a * b * c + 2 * r * s * t ∨
      d = a + b + c + 2 * a * b * c - 2 * r * s * t :=
  _root_.DiophantineTuple.RegularCompletion.classification a b c r s t d hr hs ht

example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    ({a, b, c, _root_.DiophantineTuple.regularExtension a b c} : Finset ℕ).card = 4 ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c :=
  _root_.DiophantineTuple.RegularCompletion.regularExtension_four_tuple
example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    ({a, b, c, _root_.DiophantineTuple.regularExtension a b c} : Finset ℕ).card = 4 ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c :=
  _root_.DiophantineTuple.RegularCompletionBaseline.regularExtension_four_tuple

-- Exact unfolded H1 proposed in upstream PR147956; no assumption from that PR is used.
example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c := by
  intro a b c hc ht
  obtain ⟨hfour, _, hmax⟩ :=
    _root_.DiophantineTuple.RegularCompletion.regularExtension_four_tuple a b c hc ht
  exact ⟨hfour, hmax⟩
#print axioms DiophantineTuple.RegularCompletion.plus_square
#print axioms DiophantineTuple.RegularCompletion.minus_square
#print axioms DiophantineTuple.RegularCompletion.classification
#print axioms DiophantineTuple.RegularCompletion.branch_certificates
#print axioms DiophantineTuple.RegularCompletion.regularExtension_four_tuple
#print axioms DiophantineTuple.RegularCompletionBaseline.regularExtension_four_tuple
