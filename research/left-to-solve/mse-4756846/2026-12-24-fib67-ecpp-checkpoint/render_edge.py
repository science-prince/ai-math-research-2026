import ast
from pathlib import Path
from verify_edge import jac_add
from verify import next_prime
row=ast.literal_eval(Path("fib67-first-edge.cm").read_text())[0]
n,t,s,a,(x,y)=row
q=next_prime(row)
A=None
for bit in bin(s)[2:]:
    A=jac_add(A,A,a,n)
    if bit=="1":
        A=jac_add(A,(x,y,1),a,n)
u,v,z=A
root=Path("ProjectiveCore.lean").read_text().removesuffix("end Fib67Check\n")
print("import Mathlib.Data.Nat.Fib.Basic")
print(root)
print(f"""
private abbrev fibCandidate : Nat := {n}
private abbrev firstChild : Nat := {q}
private abbrev firstA : ZMod fibCandidate := {a}
private abbrev firstX : ZMod fibCandidate := {x}
private abbrev firstY : ZMod fibCandidate := {y}
private abbrev firstQ : JT (ZMod fibCandidate) := ⟨{u}, {v}, {z}⟩

private theorem exactNumericReduction :
    ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) =
      fibCandidate := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel
#print axioms exactNumericReduction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem checkedCofactor :
    jMul firstA (some ⟨firstX,firstY,1⟩) {s} = some (some firstQ) := by
  decide +kernel
#print axioms checkedCofactor

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem checkedChildOrder :
    jMul firstA (some firstQ) firstChild = some none := by
  decide +kernel
#print axioms checkedChildOrder

theorem exactRoot_if_firstChild (h : Nat.Prime firstChild) :
    Nat.Prime ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) := by
  rw [exactNumericReduction]
  exact checkPrimeJ (s := {s}) (a := firstA) (x := firstX) (y := firstY) (Q := firstQ)
    (by decide) h (by decide +kernel) (by decide +kernel)
    checkedCofactor checkedChildOrder
#print axioms exactRoot_if_firstChild
end Fib67Check
""")
