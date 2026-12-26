from pathlib import Path
from hashlib import sha256
import json,sys
r=Path(__file__).resolve().parent
base=r/'h2-single-residual-ratio-growth-v22.verified.lean'
table=r/'rank-residual-upper-trim.table.json'
ind=r/'h2-wheel-prefix-191-independent.actual.json'
def read(p,d):
 t=p.read_bytes(); assert sha256(t).hexdigest()==d; return t
s=read(base,'082c2a37f9257730b2e969440ed1419d530ab9ae4a67df33a641f9538b6f3f45').decode()
raw=json.loads(read(table,'9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18'))
st=json.loads(read(ind,'f05c489333be1b2b14b589f156ef468b0b6bcc278dffbc6c42cda6acd45d2173'))
ids=[int(x) for x in sys.argv[2:]]
assert 1<=len(ids)<=8 and sorted(set(ids))==ids and all(n in st['still'] for n in ids)
rows={t[0]:t for t in raw}
assert len(rows)==454
s=s[:s.index('def only4549 : WiderResidualData.Row')] + s[s.index('private def quickList (f cut'):s.index('private def L := only4549')]+'end WiderOneResidual\n'
s+="""
namespace WiderResidualBatch

open WiderResidualData

private def primeLists (r : Row) : Bool :=
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.lower) r.cutoff r.lowerPrimes &&
  WiderOneResidual.quickList (WiderRankFastCutoff.fastFib r.upper) r.cutoff r.upperPrimes

private def smallCoprime (r : Row) : Prop :=
  (WiderRankStripped.stripMany 64 r.lowerPrimes (WiderRankFastCutoff.fastFib r.lower)).Coprime
    WiderRankFastCutoff.q1001

private instance (r : Row) : Decidable (smallCoprime r) := by unfold smallCoprime; infer_instance

private def wheeled (r : Row) : Bool :=
  WiderRankFastCutoff.checks r.lower 64 1001 r.cutoff 30030 r.lowerPrimes

theorem certifiedRow (r : Row) (hn : 4501 ≤ r.n ∧ r.n ≤ 31504)
    (hcut : 1001 ≤ r.cutoff) (hfour : r.cutoff % 4 = 1)
    (hP : primeLists r = true) (hC : smallCoprime r) (hW : wheeled r = true) (hG : r.cheapGap) :
    (Nat.fib r.n).totient ≠ (Nat.fib (r.n+1)).totient := by
  unfold primeLists at hP
  obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp hP
  have hl := WiderOneResidual.quickList_sound hL
  have hu := WiderOneResidual.quickList_sound hU
  exact WiderResidualData.row_sound r
    (WiderResidualData.accepted_of_cheap r hn hcut hfour hl hu hC hW hG)
    WiderResidualData.large_prime_fib_mod4

#print axioms certifiedRow
"""
used=[]
for n in ids:
 row,B,m,L,U,Mr=rows[n]
 assert m in (n,n+1) and 4501<=n<=31504 and B%4==1 and all(p<=B for p in L+U)
 direction='true' if m==n+1 else 'false'
 used.append([n,B,m,L,U,Mr])
 s+=f"""
def r{n} : Row := ⟨{n},{B},{direction},{L},{U}⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem primes_{n} : primeLists r{n} = true := by decide +kernel
#print axioms primes_{n}

set_option maxRecDepth 60000 in
theorem small_{n} : smallCoprime r{n} := by decide +kernel
#print axioms small_{n}

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem wheels_{n} : wheeled r{n} = true := by decide +kernel
#print axioms wheels_{n}

set_option maxRecDepth 60000 in
theorem margin_{n} : r{n}.cheapGap := by decide +kernel
#print axioms margin_{n}

theorem exact_{n} : (Nat.fib {n}).totient ≠ (Nat.fib {n+1}).totient :=
  certifiedRow r{n} (by decide) (by decide) (by decide)
    primes_{n} small_{n} wheels_{n} margin_{n}
#print axioms exact_{n}
"""
s+='\nend WiderResidualBatch\n'
out=r/sys.argv[1]
assert out.parent==r and out.suffix=='.lean'
b=s.encode()
with out.open('xb') as f:f.write(b)
print(json.dumps(dict(source=out.name,bytes=len(b),sha256=sha256(b).hexdigest(),rows=used),separators=(',',':')))
