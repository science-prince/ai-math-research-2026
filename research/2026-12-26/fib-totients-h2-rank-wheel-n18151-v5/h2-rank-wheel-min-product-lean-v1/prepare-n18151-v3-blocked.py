"""Generate exact short product certificates with half-open AP slices."""
from hashlib import sha256
from math import gcd,prod
from pathlib import Path
import json
P=Path(__file__).resolve().parent
original=P/'WiderRankWheel18151V2.lean'
b=original.read_bytes()
assert sha256(b).hexdigest()=='04b8cc1acd77fc0482eac8c690e5f5a4ed2c1856e01ea34f5d7d3f10a9aa609e'
s=b.decode().replace('WiderRankWheel18151V2','WiderRankWheel18151V3')
u=s.index('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem candidate_count')
v=s.index('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem budget_exact',u)
out=r"""
private def runSlice (a base len : ℕ) : List ℕ :=
  ((List.range' base len).map (fun j => a + 4538*j)).filter pass

private theorem runSlice_join (a base k l : ℕ) :
    runSlice a base (k+l) = runSlice a base k ++ runSlice a (base+k) l := by
  simp only [runSlice,List.range'_append_1,List.map_append,List.filter_append]

private def runChunks (a base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => runSlice a base 45 ++ runChunks a (base+45) k

private theorem runChunks_eq_slice (a base k : ℕ) :
    runChunks a base k = runSlice a base (45*k) := by
  induction k generalizing base with
  | zero => simp [runChunks,runSlice]
  | succ k ih =>
    rw [runChunks,ih,Nat.mul_succ,Nat.add_comm (45*k) 45,runSlice_join]

private theorem run_eq_chunks (a : ℕ) : run a = runChunks a 0 18 := by
  rw [runChunks_eq_slice]
  simp only [run,runSlice,List.range_eq_range']

private abbrev Stats := ℕ × ℕ × ℕ
private def stats (l : List ℕ) : Stats :=
  (l.length,l.prod,(l.map (fun p => p-1)).prod)
private def merge (a b : Stats) : Stats :=
  (a.1+b.1,a.2.1*b.2.1,a.2.2*b.2.2)
private theorem stats_append (a b : List ℕ) :
    stats (a++b) = merge (stats a) (stats b) := by
  simp only [stats,merge,List.length_append,List.prod_append,List.map_append]
private theorem stats_nil : stats [] = (0,1,1) := rfl

"""
large=[]
startCode='set_option maxRecDepth 20000 in\nset_option maxHeartbeats 4000000 in\n'
for a,label in [(1,'L'),(4537,'R')]:
    names=[]
    blocks=[]
    for i in range(18):
        lo=i*45
        qs=[a+4538*j for j in range(lo,lo+45) if 1001 < a+4538*j < 3671243 and gcd(a+4538*j,30030)==1]
        large+=qs
        c,d,n=len(qs),prod(qs),prod(q-1 for q in qs)
        nm=f'box{label}{i}'
        names.append(nm)
        blocks.append(f'stats{label}{i}')
        out += f'private def {nm} : Stats := ({c},{d},{n})\n'
        out += startCode + f'private theorem stats{label}{i} : stats (runSlice {a} {lo} 45) = {nm} := by decide +kernel\n\n'
    roll='(0,1,1)'
    for n in reversed(names):roll='(merge '+n+' '+roll+')'
    out+=f'private def summary{label} : Stats := {roll}\n'
    out+=f"""private theorem statsRun{label} : stats (run {a}) = summary{label} := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,{','.join(blocks)},stats_nil,summary{label}]

"""
out+=r"""
private def summary : Stats := merge summaryL summaryR
private theorem exactStats : stats xs = summary := by
  simp only [xs,stats_append,statsRunL,statsRunR,summary]
theorem candidate_count : xs.length = 622 := by
  have h := congrArg (fun z : Stats => z.1) exactStats
  change xs.length = summary.1 at h
  exact h.trans (by decide +kernel)
#print axioms candidate_count

private def D : ℕ := summary.2.1
private def N : ℕ := summary.2.2
private theorem dProd : (∏ q ∈ Q,q) = D := by
  have e := List.prod_toFinset (fun z : ℕ => z) nodupXs
  have h : xs.prod = D := congrArg (fun z : Stats => z.2.1) exactStats
  exact (by simpa only [Q,List.map_id_fun] using e).trans h
private theorem nProd : (∏ q ∈ Q,(q-1)) = N := by
  have h : (xs.map (fun z => z-1)).prod = N := congrArg (fun z : Stats => z.2.2) exactStats
  exact (List.prod_toFinset (fun z : ℕ => z-1) nodupXs).trans h

"""
S=sorted(set(large))
assert len(S)==len(large)==622
assert sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest()=='014e2f7aa5386a2ac8225b38f940a63fd3a0c3ddde9548557933e5e49877e365'
assert prod(S)*3671243>2**12706
assert 1000000*12*3*7*prod(S)<1618033*2*6*13*prod(z-1 for z in S)
part=(s[:u]+out+s[v:]).encode()
path=P/'WiderRankWheel18151V3.lean'
path.open('xb').write(part)
print(json.dumps({'scope':'Static V3 change: symbolic distinctness, 36 small exact integer slices; no runnable verdict yet.',
   'source':[path.name,len(part),sha256(part).hexdigest()],'auditedSlices':36,'candidates':len(S),
   'minimumCandidate':S[0],'maximumCandidate':S[-1],'maxTermsPerSlice':max(
        sum(1001<a+4538*j<3671243 and gcd(a+4538*j,30030)==1 for j in range(i*45,(i+1)*45)) for a in (1,4537) for i in range(18)
        )},sort_keys=True))
