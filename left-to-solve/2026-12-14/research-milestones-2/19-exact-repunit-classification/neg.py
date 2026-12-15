from pathlib import Path
from itertools import count
ps=[3,7,11,13,47,127,149,181,619,929]
factors=dict(tuple(map(int,l.split())) for l in Path('divs').read_text().splitlines())
freq={}
def witness(k):
 n=(5**k-1)//4
 if k in ps or n<2: return 1
 if k in factors:q=factors[k]
 else:
  u=next((i for i in range(2,k) if k%i==0),0)
  if u:q=(5**u-1)//4
  elif k in [2,5,17,19]:q={2:2,5:11,17:409,19:191}[k]
  else:return 0
 if not 1<q<n or n%q!=0:
  print('fallback',k,q);return 0
 return q
def joined(ls):
 if len(ls)==1:return ls[0]
 a=len(ls)//2
 return f'(combine {joined(ls[:a])} {joined(ls[a:])})'
allw=[witness(k) for k in range(3407)]
print('Fermat,divisors,trivial:',allw.count(0),len(allw)-allw.count(0)-allw.count(1),allw.count(1))
common=['open F22 R19','namespace VerifiedTen','set_option exponentiation.threshold 3500','set_option maxHeartbeats 6000000','set_option maxRecDepth 32000']
modules=[];spans=[]
for m,i in enumerate(range(0,len(allw),320)):
 j=min(i+320,len(allw))
 out=['import Block']+common;terms=[]
 for t in range(i,j,20):
  w=allw[t:min(t+20,j)]; u=t+len(w)
  out.append(f'theorem s{t} : span {t} {u} := sound _ _ {w} rfl (by decide +kernel)')
  terms.append(f's{t}')
 out.append(f'theorem range{m} : span {i} {j} := {joined(terms)}')
 out.append(f'#print axioms range{m}\nend VerifiedTen')
 Path('Part%02d.lean'%m).write_text('\n'.join(out)+'\n')
 modules.append('import Part%02d'%m);spans.append(f'range{m}')
out=modules+['import Nine','import Prime619']+common+[
  f'theorem all3406 : span 0 3407 := {joined(spans)}',
  'theorem knownPrime {k : Nat} (h : known k) : Pr (M k) := by',
  '  rcases h with '+'|'.join('rfl' for k in ps)]+['  · exact '+('Checked619.' if k==619 else '')+f'prime{k}' for k in ps]+[
  'theorem exact3406 (k : Nat) (h : k<3407) : Pr ((5^k-1)/4) ↔ known k :=',
  '  ⟨all3406 k (Nat.zero_le _) h, knownPrime⟩',
  'theorem divisors3406 (k : Nat) (h : k<3407) :',
  '    let n := (5^k-1)/4',
  '    (1<n ∧ ∀ d : Nat, d ∣ n → d=1 ∨ d=n) ↔',
  '    k=3 ∨ k=7 ∨ k=11 ∨ k=13 ∨ k=47 ∨ k=127 ∨ k=149 ∨ k=181 ∨ k=619 ∨ k=929 := by',
  '  change (1<M k ∧ ∀ d : Nat, d ∣ M k → d=1 ∨ d=M k) ↔ known k',
  '  rw [← exact3406 k h]',
  '  constructor',
  '  · rintro ⟨hn,hd⟩',
  '    exact irr hn (fun d lt dv => (hd d dv).resolve_left (Nat.ne_of_gt lt))',
  '  · intro hp',
  '    have hn := hp.1',
  '    refine ⟨hn,?_⟩',
  '    intro d dv',
  '    by_cases one : d=1',
  '    · exact Or.inl one',
  '    have pos : 0 < d := Nat.pos_of_dvd_of_pos dv (Nat.lt_trans Nat.zero_lt_one hp.1)',
  '    exact Or.inr (primeDivisor hp dv (by omega))',
  '#print axioms exact3406', '#print axioms divisors3406', 'end VerifiedTen']
Path('Complete.lean').write_text('\n'.join(out)+'\n')
