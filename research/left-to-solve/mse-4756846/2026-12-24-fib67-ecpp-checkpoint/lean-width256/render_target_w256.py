from pathlib import Path
from verify import load_rows,next_prime,target
from argparse import ArgumentParser
a=ArgumentParser();a.add_argument('--blocks',type=int,default=8);a.add_argument('--row',type=int,default=0);a.add_argument('--full',action='store_true');args=a.parse_args()
rows=load_rows(Path('fib67-219.sieve23.cm'))
assert rows[0][0]==target()
with open('TargetRow0-w256.trace') as f:
 for i,row in enumerate(rows):
  n,t,s,aa,(x,y)=row;q=next_prime(row)
  assert f.readline().split()==['ROW',str(n),str(q)]
  groups=[]
  for k in (s,q):
   krows=[f.readline().split() for _ in range(int(f.readline()))]
   assert ''.join(z[0] for z in krows)==bin(k)[2:]
   groups.append(krows)
  assert f.readline().strip()=='ENDROW'
  if i==args.row:break
else_ = None
core=Path('ProjectiveCore.lean').read_text().removesuffix('end Fib67Check\n')
block=Path('BlockSmoke.lean').read_text().split('private def bitSuffix',1)[1].split('private theorem testSC0',1)[0]
print(f'''import Mathlib.Data.Nat.Fib.Basic
{core}private def bitSuffix{block}
set_option maxRecDepth 60000
set_option maxHeartbeats 2500000
private abbrev n0 : Nat := {n}
private abbrev a0 : ZMod n0 := {aa%n}
private abbrev x0 : ZMod n0 := {x%n}
private abbrev y0 : ZMod n0 := {y%n}
private abbrev start0 : JF (ZMod n0) := some ⟨x0,y0,1⟩''')
parent='start0'
last=[]
for part,g in enumerate(groups):
 prefix=0;prev='(by rfl)';prevP='none'
 for j,(bits,*p) in enumerate(g if part==0 or args.full else g[:args.blocks]):
  v='none' if p==['none'] else 'some ⟨'+', '.join(p)+'⟩'
  T=f'S_{part}_{j}';H=f'calc_{part}_{j}';S=f'prefix_{part}_{j}'
  nxt=(prefix<<len(bits))+int(bits,2)
  bs='['+', '.join('true' if v=='1' else 'false' for v in bits)+']'
  print(f'''
private abbrev {T} : JF (ZMod n0) := {v}
private theorem {H} :
  jBlock a0 {parent} {prevP} {bs} = some {T} := by decide +kernel
private theorem {S} :
  jMul a0 {parent} {nxt} = some {T} := by
    exact jMul_of_block a0 {parent} {bs} {prefix} {prev} {H}''')
  prev,prevP,prefix=S,T,nxt
 if part==0:
  assert len(p)==3
  print('private abbrev rawQ0 : JT (ZMod n0) := ⟨'+', '.join(p)+'⟩')
  parent=prevP
 last.append(prev)
 print('#print axioms '+prev)
if args.full:
 print(f'''theorem actual_edge (hq : Nat.Prime {q}) : Nat.Prime n0 := by
  exact checkPrimeJ (s := {s}) (a := a0) (x := x0) (y := y0) (Q := rawQ0)
    (by decide) hq (by decide +kernel) (by decide +kernel) {last[0]} {last[1]}
#print axioms actual_edge''')
print('end Fib67Check')
