import WiderH2MemoKnownDataV1
import WiderH2OrdinaryMemoV3

namespace WiderH2MemoKnownNewV4
open WiderH2MemoKnownDataV1
open WiderH2Route WiderResidualData WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler


def forward (code : Nat) : Bool := (code-2)%2==0

def checksLiteral (e : E) : Bool :=
  if e.code < 2 then true else
    decide (e.divisors = ranks (WiderFrontBaseline.smallRow e.n (forward e.code)).lower smooth1001)

def cheaper (e : E) : Bool :=
  if e.code < 2 then WiderH2OrdinaryMemoV3.basic e.n (e.code==0)
  else
    let z := e.code-2
    let W := wheelOf (z/32)
    (W != 0) && WiderH2OrdinaryMemoV3.dyadic e.n (forward e.code) W (z%32/2+1) e.divisors

theorem cheaper_eq (e : E) (h : checksLiteral e = true) : cheaper e = WiderH2Route.check e.n e.code := by
  by_cases h0 : e.code < 2
  · simp only [cheaper,WiderH2Route.check,if_pos h0,WiderH2OrdinaryMemoV3.basic_eq]
  · have hv : e.divisors = ranks (WiderFrontBaseline.smallRow e.n (forward e.code)).lower smooth1001 := by
      exact of_decide_eq_true (by simpa only [checksLiteral,if_neg h0] using h)
    have eq := WiderH2OrdinaryMemoV3.dyadic_eq e.n (forward e.code)
      (wheelOf ((e.code-2)/32)) ((e.code-2)%32/2+1) e.divisors hv
    simp only [cheaper,WiderH2Route.check,if_neg h0]
    exact congrArg (fun z : Bool => (wheelOf ((e.code-2)/32) != 0) && z) eq

#print axioms cheaper_eq

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input0 : rows0.all checksLiteral = true := by decide +kernel
#print axioms input0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast0 : rows0.all cheaper = true := by decide +kernel
#print axioms fast0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input1 : rows1.all checksLiteral = true := by decide +kernel
#print axioms input1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast1 : rows1.all cheaper = true := by decide +kernel
#print axioms fast1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input2 : rows2.all checksLiteral = true := by decide +kernel
#print axioms input2
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast2 : rows2.all cheaper = true := by decide +kernel
#print axioms fast2

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input3 : rows3.all checksLiteral = true := by decide +kernel
#print axioms input3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast3 : rows3.all cheaper = true := by decide +kernel
#print axioms fast3

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input4 : rows4.all checksLiteral = true := by decide +kernel
#print axioms input4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast4 : rows4.all cheaper = true := by decide +kernel
#print axioms fast4

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input5 : rows5.all checksLiteral = true := by decide +kernel
#print axioms input5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast5 : rows5.all cheaper = true := by decide +kernel
#print axioms fast5

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input6 : rows6.all checksLiteral = true := by decide +kernel
#print axioms input6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast6 : rows6.all cheaper = true := by decide +kernel
#print axioms fast6

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem input7 : rows7.all checksLiteral = true := by decide +kernel
#print axioms input7
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem fast7 : rows7.all cheaper = true := by decide +kernel
#print axioms fast7

end WiderH2MemoKnownNewV4
