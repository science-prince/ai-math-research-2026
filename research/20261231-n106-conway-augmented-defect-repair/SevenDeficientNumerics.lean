import Init
namespace SevenDeficientNumerics
theorem exteriorBound (r dW dD dU : Nat) (hr : r ≤ 3)
    (hcover : dW+dD ≤ 2*r) (hdegree : dW+dD+dU = 14) : 8 ≤ dU := by omega
theorem unitPartnerImpossible (r ePartner dU : Nat) (hr : r≤3)
    (he : ePartner ≤ r+1) (hU : 14-2*r ≤ dU) (cap : dU ≤ 2+ePartner) : False := by omega
theorem complementImpossible (eOutside eSelf dU : Nat) (h0 : 8≤dU)
    (h1 : eOutside≤2) (h2 : eSelf≤3) (hcap : dU≤2*eOutside+eSelf) : False := by omega
theorem almostAllPrivate (s a b : Nat) (h : s=7) (ha : 2≤a) (hb : 2≤b)
    (hMass : a+b+s-2 ≤ 8) : False := by omega
#print axioms exteriorBound
#print axioms unitPartnerImpossible
#print axioms complementImpossible
#print axioms almostAllPrivate
end SevenDeficientNumerics
