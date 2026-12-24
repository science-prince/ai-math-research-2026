import Std

namespace FiveCycleCensus628

def edgeBit (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  1 <<< (b*(b-1)/2+a)

def bit (i : Nat) : Nat := 1 <<< i

def adj (mask i j : Nat) : Bool :=
  if i = j then false
  else if i < 12 && j < 12 then mask &&& edgeBit i j == 0
  else if 12 ≤ i && 12 ≤ j then ((i + 5 - j) % 5 == 1) || ((j + 5 - i) % 5 == 1)
  else
    let u := min i j
    let c := max i j - 12
    u / 2 != c

def nbrs (mask i : Nat) : Nat :=
  ((List.range 17).filter (adj mask i)).foldl (fun r j => r ||| bit j) 0

def support (s : Nat) : List Nat := (List.range 17).filter (s.testBit ·)

def indepChoices (mask : Nat) (xs : List Nat) : List Nat :=
  xs.foldl
    (fun ss v => ss ++ ((ss.filter (fun s => s &&& nbrs mask v == 0)).map
      (fun s => s ||| bit v))) [0]

def cover (mask : Nat) : Nat → Nat → Bool
  | 0, s => s == 0
  | k+1, s =>
      if s == 0 then true else
      let v := (support s).headD 0
      let free := (support s).filter (fun u => u != v && !adj mask v u)
      (indepChoices mask free).any (fun t => cover mask k (s ^^^ (t ||| bit v)))

def witness (mask b x y z : Nat) : Bool :=
  adj mask x y && adj mask x z && adj mask y z &&
  !(cover mask (b-1) (131071 ^^^ (bit x ||| bit y ||| bit z)))

set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

theorem orbit6_0 : witness 623900986532046928 6 0 1 2 = true := by decide
theorem orbit6_1 : witness 2495639062048841858 6 0 1 3 = true := by decide
theorem orbit6_2 : witness 36893494034289170066 6 0 1 10 = true := by decide
theorem orbit6_3 : witness 36929557946960712336 6 0 1 2 = true := by decide
theorem orbit6_4 : witness 36893494034297432402 6 0 1 10 = true := by decide
theorem orbit6_5 : witness 36929557946968975632 6 0 1 2 = true := by decide
theorem orbit7_0 : witness 36893489333975385360 7 0 1 2 = true := by decide

#print axioms orbit6_0
#print axioms orbit6_1
#print axioms orbit6_2
#print axioms orbit6_3
#print axioms orbit6_4
#print axioms orbit6_5
#print axioms orbit7_0

end FiveCycleCensus628

