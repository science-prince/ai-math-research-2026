from verify import MATCH,TRI
print('import Lean\nnamespace J835Checks\nset_option maxHeartbeats 3000000')
print(r'''
abbrev Edge := Nat × Nat
abbrev Triple := Nat × Nat × Nat
def reflectedEdge (e : Edge) : Edge := (17-e.2,17-e.1)
def reflectedTriple (t : Triple) : Triple := (17-t.2.2,17-t.2.1,17-t.1)
def edgeKey (e : Edge) : Nat := 17*e.1+e.2
def tripleEdges (t : Triple) : List Edge :=
  [(t.1,t.2.1),(t.1,t.2.2),(t.2.1,t.2.2)]
def validTriple (t : Triple) : Bool :=
  decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 17)
def edgeDist (e : Edge) : Nat := min (e.2-e.1) (17-(e.2-e.1))
def tripleKey (t : Triple) : Nat :=
  let a := t.2.1-t.1
  let b := t.2.2-t.2.1
  let c := 17-(t.2.2-t.1)
  let key := fun a b c => a*289+b*17+c
  min (key a b c) (min (key b c a) (key c a b))
def both (m : List Edge) : List Edge := m ++ m.map reflectedEdge
def antipodes : List Edge := (List.range 8).map fun i => (i+1,16-i)
def pivotTriples : List Triple := (List.range 8).map fun i => (0,i+1,16-i)
def checkMatch (m : List Edge) : Bool :=
  m.length == 8 &&
  ((m.flatMap fun e => [e.1,e.2]).eraseDups.length == 16) &&
  ((m.map edgeDist).eraseDups.length == 8) &&
  m.all (fun e => decide (0 < e.1 ∧ e.1 < e.2 ∧ e.2 < 17))
def checkTriples (m : List Edge) (ts : List Triple) : Bool :=
  let t := pivotTriples ++ ts ++ ts.map reflectedTriple
  let es := (t.flatMap tripleEdges).map edgeKey
  let blocked := (both m).map edgeKey
  ts.length == 16 &&
  ts.all (fun s => decide (0 < s.1)) &&
  t.all validTriple &&
  (t.map tripleKey).eraseDups.length == 40 &&
  es.eraseDups.length == 120 &&
  es.all (fun e => !(blocked.contains e))
''')
def lit(R): return '['+','.join('('+','.join(map(str,e))+')' for e in R)+']'
for i,(m,t) in enumerate(zip(MATCH,TRI)):
    print(f'def m{i} : List Edge := {lit(m)}')
    print(f'def t{i} : List Triple := {lit(t)}')
    print(f'theorem match{i} : checkMatch m{i} = true := by decide')
    print(f'theorem row{i} : checkTriples m{i} t{i} = true := by decide')
    print(f'#print axioms row{i}')
print('theorem antipodeMatch : checkMatch antipodes = true := by decide')
print('def full : List Edge := antipodes ++ '+' ++ '.join(f'both m{i}' for i in range(7)))
print('theorem factors : (full.map edgeKey).eraseDups.length = 120 := by decide')
print('#print axioms factors\nend J835Checks')
