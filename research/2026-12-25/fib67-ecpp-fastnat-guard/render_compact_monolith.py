"""Untrusted source generator: every row proof uses kernel-checked rawNPass_sound.
No metaprogram or untrusted native evaluation inside the generated Lean proof.
"""
from pathlib import Path
from verify import load_rows,next_prime,target
rows=load_rows(Path('fib67-219.sieve23.cm')); assert len(rows)==247 and rows[0][0]==target()
for i,r in enumerate(rows[:-1]): assert next_prime(r)==rows[i+1][0]
base=Path('modular1024/FibECPP/Core.lean').read_text().removesuffix('end Fib67Check\n')
fast=Path('modular1024/FibECPP/FastNatAccumV2.lean').read_text().split('namespace Fib67Check\n',1)[1].removesuffix('end Fib67Check\n')
term=Path('modular1024/FibECPP/Terminal.lean').read_text().split('namespace Fib67Check\n',1)[1].removesuffix('end Fib67Check\n')
def no_audit(s):return '\n'.join(l for l in s.splitlines() if not l.lstrip().startswith('#print axioms'))+'\n'
out=[no_audit(base),no_audit(fast),no_audit(term),'set_option maxRecDepth 60000','set_option maxHeartbeats 2500000']
for i,r in enumerate(rows):out.append(f'private abbrev p{i:03} : Nat := {r[0]}')
out.append(f'private abbrev p{len(rows):03} : Nat := {next_prime(rows[-1])}')
for i,(n,t,s,a,(x,y)) in enumerate(rows):
 out += [f'private abbrev s{i:03} : Nat := {s}',f'private abbrev a{i:03} : Nat := {a%n}',f'private abbrev x{i:03} : Nat := {x%n}',f'private abbrev y{i:03} : Nat := {y%n}',f'private theorem compactEdge{i:03} (hq : Nat.Prime p{i+1:03}) : Nat.Prime p{i:03} := by\n  exact rawNPass_sound p{i:03} s{i:03} p{i+1:03} a{i:03} x{i:03} y{i:03} (by decide) hq (by decide +kernel) (by decide +kernel) (by decide +kernel)']
out+=['theorem targetPrimeCompact : ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)).Prime := by',f'  have h{len(rows)} : Nat.Prime p{len(rows):03} := terminalPrime']
for i in range(len(rows)-1,-1,-1):out.append(f'  have h{i} := compactEdge{i:03} h{i+1}')
out += ['  suffices ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) = p000 by','    rw [this]','    exact h0','  rw [Nat.fib_eq_fastFib]','  decide +kernel','end Fib67Check']
text='\n\n'.join(out)+'\n'
Path('CompactMonolith-local.draft.lean').write_text(text+'\n#print axioms Fib67Check.targetPrimeCompact\n')
parent='OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1'
statement='OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1'
Path('CompactMonolith-official-size-draft.lean').write_text('import '+parent+'\n'+text+'\ntheorem OMA.solution : '+statement+' := Fib67Check.targetPrimeCompact\n')
