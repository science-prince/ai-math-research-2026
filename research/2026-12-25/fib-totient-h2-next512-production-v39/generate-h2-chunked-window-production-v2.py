import json,sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parent
def get(n,h):
 b=(root/n).read_bytes(); assert sha256(b).hexdigest()==h, n
 return b
core=get('h2-next256-packed-mixed-v36.verified.lean','c04e87ad9410191e6ebc5c03f2acd78ae8f25eeb1fdb499ed94b12d28f74e5ad').decode()
route=get('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
higher={r[0]:r for r in json.loads(get('rank-residual-upper-trim.table.json','9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18'))}
# Private candidate only: generic verified core + separately checkable 4-row residual groups
# and 32-index route words. No import of an unmerged official declaration.
x,y,filename=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
assert 4501<=x<=y<=31504
assert filename.startswith('h2-') and filename.endswith('.draft.lean') and '/' not in filename
first=core[:core.index('def pilotRows : List Row')]
middle=core[core.index('namespace WiderH2VerifiedChunk'):core.index('namespace WiderH2SecondPilot')]
def strip(s):
 return '\n'.join(line for line in s.splitlines() if not line.strip().startswith('#print axioms'))+'\n'
s=strip(first)
source0=route[x-4501:y-4500]; seq=bytes(255 if z>=66 else z for z in source0)
holes=[x+i for i,v in enumerate(seq) if v==255]
s+="""
structure Packet where
  indices : List Nat
  sound : ∀ n ∈ indices, (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient

def unite (A B : Packet) : Packet :=
  ⟨A.indices++B.indices, fun n hn =>
    (List.mem_append.mp hn).elim (A.sound n) (B.sound n)⟩

def emptyPacket : Packet := ⟨[], fun _n hn => (List.not_mem_nil hn).elim⟩

"""
groups=[]
for i in range(0,len(holes),4):
 key=i//4; group=holes[i:i+4]; tags=[]
 for n in group:
  t,B,m,L,U,_=higher[n]
  assert t==n and m in (n,n+1)
  tags.append(f'  ⟨{n},{B},{"true" if m==n+1 else "false"},{L},{U}⟩')
 s+=f'def rows{key} : List Row := [\n'+',\n'.join(tags)+'\n]\n'
 for name,pred in [('bounds','staticBounds'),('primes','primeLists'),('copri','(fun r => decide (smallCoprime r))'),('wheel','wheeled'),('gap','(fun r => decide r.cheapGap)')]:
  s+=f"""
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem {name}{key} : rows{key}.all {pred} = true := by decide +kernel
"""
 s+=f"""
def packet{key} : Packet :=
  ⟨rows{key}.map Row.n, allCertified rows{key} bounds{key} primes{key} copri{key} wheel{key} gap{key}⟩
"""
 groups.append(f'packet{key}')
def combine(name,items,blank=None):
 if not items: return blank
 if len(items)==1:return items[0]
 i=len(items)//2
 return '('+name+' '+combine(name,items[:i])+' '+combine(name,items[i:])+')'
s+='\ndef residual : Packet := '+combine('unite',groups,'emptyPacket')+'\n\nend WiderResidualBatch\n\n'
s+=strip(middle)
s+="""
namespace WiderH2WindowProd

def Claim (l h : Nat) : Prop := ∀ n, l ≤ n → n ≤ h →
  (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient

theorem glue {a b c : Nat} (L : Claim a b) (R : Claim (b+1) c) : Claim a c := by
  intro n hl hh
  by_cases h : n ≤ b
  · exact L n hl h
  · exact R n (by omega) hh

"""
words=[]
for j in range(0,len(seq),32):
 k=x+j; w=seq[j:j+32]; e=len(w); val=int.from_bytes(w,'little')
 assert val.to_bytes(e,'little')==w
 s+=f"""
def word{k} : Nat := {val}
set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem checked{k} : WiderH2Route.verifyBlock {k} {e} word{k} = true := by decide +kernel
private theorem marked{k} : WiderH2VerifiedChunk.markerOK {k} {e} word{k} WiderResidualBatch.residual.indices = true := by decide +kernel
theorem interval{k} : Claim {k} {k+e-1} := by
  intro n lo hi
  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked{k} marked{k}
    WiderResidualBatch.residual.sound (n-{k}) (by omega)
  have hn : {k}+(n-{k})=n := by omega
  simpa only [hn] using h
"""
 words.append(f'interval{k}')
s+=f'\ntheorem covered : Claim {x} {y} := '+combine('glue',words)+'\n\n#print axioms covered\nend WiderH2WindowProd\n'
out=s.encode();p=root/filename
assert len(out)<512*1024, f'exceeds official source byte budget: {len(out)}'
with p.open('xb') as q: q.write(out)
print(json.dumps({'range':[x,y],'n':len(seq),'bytes':len(out),'sha256':sha256(out).hexdigest(),'file':p.name,'words':len(words),'residual_groups':len(groups),'residual_count':len(holes),'remapped_wheel_count':sum(66<=c<255 for c in source0),'class_counts':dict(sorted(Counter(0 if c<2 else 1 if c<34 else 2 if c<66 else 3 for c in seq).items())),'scope':'static prototype only; no Lean run or official claim'},sort_keys=True))
