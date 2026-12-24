"""Untrusted renderer. Each individual edge theorem is checked by the Lean kernel.
The only cross-row assumption of edge_i is primality of its exact successor.
"""
from pathlib import Path
from verify import load_rows,next_prime,target,check_terminal
import json,re,argparse
p=argparse.ArgumentParser()
p.add_argument('--pilot',action='store_true',help='Generate only row0 from the existing one-row trace')
p.add_argument('--out',default='modular256')
args=p.parse_args()
out=Path(args.out)
mod=out/'FibECPP';mod.mkdir(parents=True,exist_ok=True)
rows=load_rows(Path('fib67-219.sieve23.cm'));assert rows[0][0]==target()
core=Path('ProjectiveCore.lean').read_text().removesuffix('end Fib67Check\n')
block=Path('BlockSmoke.lean').read_text().split('private def bitSuffix',1)[1].split('private theorem testSC0',1)[0]
text='import Mathlib.Data.Nat.Fib.Basic\n'+core+'private def bitSuffix'+block+'\nend Fib67Check\n'
# Expose common definitions and proved lemmas; remove private visibility only.
text=re.sub(r'(?m)^private ', '',text)
(mod/'Core.lean').write_text(text)
def render_one(i,n,s,a,x,y,q,groups):
 r=['import FibECPP.Core','namespace Fib67Check','set_option maxRecDepth 60000','set_option maxHeartbeats 2500000',
 f'private abbrev n0 : Nat := {n}',f'private abbrev a0 : ZMod n0 := {a%n}',f'private abbrev x0 : ZMod n0 := {x%n}',f'private abbrev y0 : ZMod n0 := {y%n}',
 'private abbrev start0 : JF (ZMod n0) := some ⟨x0,y0,1⟩']
 parent='start0';last=[]
 for part,g in enumerate(groups):
  prefix=0;prev='(by rfl)';prevP='none'
  for j,(bits,*coords) in enumerate(g):
   T=f'S_{part}_{j}';H=f'calc_{part}_{j}';S=f'prefix_{part}_{j}'
   if coords==['none']:v='none'
   else:
    assert len(coords)==3 and all(0<=int(x)<n for x in coords)
    v='some ⟨'+', '.join(coords)+'⟩'
   nxt=(prefix<<len(bits))+int(bits,2)
   bs='['+', '.join('true' if v=='1' else 'false' for v in bits)+']'
   r.extend([f'private abbrev {T} : JF (ZMod n0) := {v}',f'private theorem {H} : jBlock a0 {parent} {prevP} {bs} = some {T} := by decide +kernel',
   f'private theorem {S} : jMul a0 {parent} {nxt} = some {T} := by\n  exact jMul_of_block a0 {parent} {bs} {prefix} {prev} {H}'])
   prev,prevP,prefix=S,T,nxt
  if part==0:
   assert len(coords)==3
   r.append('private abbrev rawQ0 : JT (ZMod n0) := ⟨'+', '.join(coords)+'⟩')
   parent=prevP
  else:assert coords==['none']
  last.append(prev)
 r.extend([f'theorem edge_{i:03} (hq : Nat.Prime {q}) : Nat.Prime {n} := by\n  exact checkPrimeJ (s := {s}) (a := a0) (x := x0) (y := y0) (Q := rawQ0)\n    (by decide) hq (by decide +kernel) (by decide +kernel) {last[0]} {last[1]}',f'#print axioms edge_{i:03}','end Fib67Check'])
 return '\n\n'.join(r)+'\n'
with open('TargetRow0-w1024.trace' if args.pilot else 'Target1024.trace') as f:
 for i,(n,t,s,a,(x,y)) in enumerate(rows[:1] if args.pilot else rows):
  q=next_prime(rows[i]);assert q==(rows[i+1][0] if i+1<len(rows) else next_prime(rows[-1]))
  assert f.readline().split()==['ROW',str(n),str(q)]
  groups=[]
  for k in (s,q):
   data=[f.readline().split() for _ in range(int(f.readline()))]
   assert ''.join(z[0] for z in data)==bin(k)[2:]
   assert all(1<=len(z[0])<=1024 for z in data)
   groups.append(data)
  assert f.readline().strip()=='ENDROW'
  (mod/f'Row{i:03}.lean').write_text(render_one(i,n,s,a,x,y,q,groups))
 assert not f.read().strip()
if not args.pilot:
 tail=next_prime(rows[-1]);term=json.loads(Path('target.term.json').read_text());check_terminal(tail,term)
 r=['import FibECPP.Core','namespace Fib67Check','set_option maxRecDepth 60000','set_option maxHeartbeats 2500000']
 names={2:'Nat.prime_two'}
 for n in sorted(map(int,term)):
  a,F=term[str(n)];fs=sorted((int(p),e) for p,e in F.items());fst='['+', '.join(f'({p}, {e})' for p,e in fs)+']'
  name=f'small_{n}';r.extend([f'private theorem {name} : Nat.Prime {n} := by',f'  apply checkedLucas {n} {a} {fst}','  · decide +kernel'])
  for thm in ('prime','power'):
   r.extend(['  · intro x hx','    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'])
   if len(fs)>1:r.append('    rcases hx with '+' | '.join('h' for _ in fs))
   for pp,_ in fs:r.append('    '+('· rw [h]; ' if len(fs)>1 else 'rw [hx]; ')+('exact '+names[pp] if thm=='prime' else 'decide +kernel'))
   if thm=='prime':r.append('  · decide +kernel')
  names[n]=name
 r.extend([f'theorem terminalPrime : Nat.Prime {tail} := {names[tail]}','#print axioms terminalPrime','end Fib67Check'])
 (mod/'Terminal.lean').write_text('\n'.join(r)+'\n')
 r=['import FibECPP.Terminal']+[f'import FibECPP.Row{i:03}' for i in range(len(rows))]
 r+=['namespace Fib67Check','set_option maxRecDepth 60000','set_option maxHeartbeats 2500000',
 'theorem targetPrime : ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)).Prime := by',
 f'  have h{len(rows)} := terminalPrime']
 for i in range(len(rows)-1,-1,-1):r.append(f'  have h{i} := edge_{i:03} h{i+1}')
 r.extend([f'  suffices ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) = {rows[0][0]} by','    rw [this]','    exact h0','  rw [Nat.fib_eq_fastFib]','  decide +kernel','#print axioms targetPrime','end Fib67Check'])
 (mod/'Final.lean').write_text('\n'.join(r)+'\n')
print('Generated',len(list(mod.glob('*.lean'))),'modules.')
