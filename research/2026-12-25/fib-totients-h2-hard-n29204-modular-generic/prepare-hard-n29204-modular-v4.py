"""Split the exact quotient-coprime modulus into bounded independently checked groups."""
from pathlib import Path
from hashlib import sha256
from math import gcd,prod,lcm,isqrt
import json,os,re,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
a=(P/'hard-n29204-modular-v3-static.raw.log').read_bytes()
assert sha(a)=='02729f9bed832f880e3f71339042e4c656b43ea54fdc0592c7a9b02b06bfe7aa'
es=json.loads(a)['primeExponentPairs'];Z=prod(p**e for p,e in es);LP=prod(p for p,e in es)
c=(P/'h2-local-adaptive-core-v75/WiderH2AdaptiveDevCore.lean').read_bytes()
assert sha(c)=='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
Q=int(re.search(rb'^def q1001 : Nat := (\d+)$',c,re.M)[1]);assert Q==lcm(*range(1,1002))
def isp(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def ppower(p):
    q=p
    while p*q<=1001:q*=p
    return q
powers=[ppower(p) for p in range(2,1002) if isp(p)]
assert len(powers)==168 and prod(powers)==Q
blocks=[];cur=1
for q in powers:
    if cur>1 and (cur*q).bit_length()>132:
        blocks.append(cur);cur=1
    cur*=q
if cur>1:blocks.append(cur)
blocks.append(LP)
assert len(blocks)==13 and prod(blocks)==Q*LP
n=29204;a,b=0,1
for _ in range(n):a,b=b,a+b
F=a
def residue(M):
    a,b=0,1
    for bit in bin(n)[2:]:
        u=a*(2*b-a)%M;v=(a*a+b*b)%M
        a,b=(u,v) if bit=='0' else (v,(u+v)%M)
    assert a==F%M
    return a
assert residue(Z)==0 and F%Z==0
vals=[]
for x in blocks:
    v=residue(Z*x);assert v%Z==0 and gcd(v//Z,x)==1 and v//Z==F//Z%x
    vals.append([x,x.bit_length(),(Z*x).bit_length(),sha(str(v).encode()),gcd(v//Z,x)])
p=D/'WiderModularStrip29204V3.lean';raw=p.read_bytes()
assert sha(raw)=='084ea4f96222d5d5d8a104af393dc32b60ce0e42cd439c0a9bd14c7fe88922fb'
s=raw.decode().replace('WiderModularStrip29204V3','WiderModularStrip29204V4')
fix='''  have cp : 0 < C := by
    by_cases cz : C = 0
    · have fz : F = 0 := by rw [←e,cz,Nat.mul_zero]
      exact False.elim ((Nat.ne_of_gt fp) fz)
    · exact Nat.pos_of_ne_zero cz'''
old='''  have cp : 0 < C := by
    by_contra h0
    have cz : C = 0 := by omega
    have fz : F = 0 := by rw [←e,cz,Nat.mul_zero]
    exact (Nat.ne_of_gt fp) fz'''
assert s.count(old)==1;s=s.replace(old,fix)
gate=r'''
private theorem exactMod (m N : Nat) (hm : m < 2^15) :
    WiderFrontRankCore.resIter N 15 m = WiderRankFastCutoff.fastFib m % N := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hm,seqEq,WiderRankFastCutoff.fastFib_eq hm]

def smallBlock (m D k : Nat) : Prop :=
  (WiderFrontRankCore.resIter (D*k) 15 m / D).Coprime k

instance (m D k : Nat) : Decidable (smallBlock m D k) := by
  unfold smallBlock
  infer_instance

private theorem coprimeProduct (C : Nat) (xs : List Nat) (h : ∀ k ∈ xs, C.Coprime k) :
    C.Coprime xs.prod := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    exact Nat.coprime_mul_iff_right.mpr
      ⟨h k List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩

theorem splitCertificate {m Q : Nat} {es : Exponents} {ks : List Nat}
    (hm : m < 2^15) (eq : ks.prod = Q*(keys es).prod)
    (hd : WiderFrontRankCore.resIter (powers es) 15 m = 0)
    (hs : ∀ k ∈ ks, smallBlock m (powers es) k) : certificate m es Q := by
  let D := powers es
  let F := WiderRankFastCutoff.fastFib m
  let J := Q*(keys es).prod
  let C := F/D
  have d : D ∣ F := Nat.dvd_of_mod_eq_zero ((exactMod m D hm).symm ▸ hd)
  have ck : ∀ k ∈ ks, C.Coprime k := by
    intro k hk
    have h := hs k hk
    change Nat.Coprime (WiderFrontRankCore.resIter (D*k) 15 m / D) k at h
    have eqK : WiderFrontRankCore.resIter (D*k) 15 m / D = C % k := by
      rw [exactMod m (D*k) hm]
      exact Nat.mod_mul_right_div_self F D k
    rw [eqK] at h
    change C.gcd k = 1
    rw [Nat.gcd_comm C k,Nat.gcd_rec]
    exact h
  have cJ : C.Coprime J := eq ▸ coprimeProduct C ks ck
  constructor
  · change WiderFrontRankCore.resIter (D*J) 15 m % D = 0
    rw [exactMod m (D*J) hm]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (m:=F) (Nat.dvd_mul_right D J)).mpr d)
  · change Nat.Coprime (WiderFrontRankCore.resIter (D*J) 15 m / D) J
    rw [exactMod m (D*J) hm,Nat.mod_mul_right_div_self]
    change (C % J).gcd J = 1
    rw [←Nat.gcd_rec J C,Nat.gcd_comm J C]
    exact cJ

#print axioms splitCertificate

'''
mark='#print axioms stripManyExact';assert s.count(mark)==1
s=s.replace(mark,gate+mark)
a0=s.index('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem exactModularData')
a1=s.index('#print axioms exactModularData',a0)
lines=[]
groups=[blocks[k:k+2] for k in range(0,len(blocks),2)]
for i,x in enumerate(groups):
    lines.append(f'def part{i} : List Nat := {x}')
    lines.append('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in')
    lines.append(f'theorem modular{i} : part{i}.all (fun k => decide (smallBlock 29204 (powers ex) k)) = true := by')
    lines.append('  decide +kernel')
    lines.append(f'#print axioms modular{i}\n')
lines+=['def allBlocks : List Nat := '+' ++ '.join(f'part{i}' for i in range(len(groups))),
        'theorem factorsExact : allBlocks.prod = WiderRankFastCutoff.q1001 * (keys ex).prod := by decide +kernel',
        'theorem dSmall : WiderFrontRankCore.resIter (powers ex) 15 29204 = 0 := by decide +kernel',
        '#print axioms dSmall\n',
        'theorem exactModularData : certificate 29204 ex WiderRankFastCutoff.q1001 := by',
        '  apply splitCertificate (by decide) factorsExact dSmall',
        '  intro k hk',
        '  have h : allBlocks.all (fun j => decide (smallBlock 29204 (powers ex) j)) = true := by',
        '    simp only [allBlocks,List.all_append, '+', '.join(f'modular{i}' for i in range(len(groups)))+', Bool.true_and]',
        '  exact of_decide_eq_true ((List.all_eq_true.mp h) k hk)','']
s=s[:a0]+'\n'.join(lines)+'\n'+s[a1:]
out=(D/'WiderModularStrip29204V4.lean')
out.open('x').write(s)
print(json.dumps({'scope':'exact split modular input replay only; no Lean', 'source':[out.name,len(out.read_bytes()),sha(out.read_bytes())],
 'caseIndex':n,'divisorBits':Z.bit_length(),'fullFibBits':F.bit_length(),'quotientResidueBlocks':vals,
 'blockCount':len(vals),'maxModulusBits':max(t[2] for t in vals),'previousUnsplitModulusBits':(Z*Q*LP).bit_length(),
 'groups':len(groups),'gcdRemainders':[t[-1] for t in vals],'isFullRow':False},sort_keys=True))
