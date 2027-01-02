from pathlib import Path
import json
def generate(l):
 x=l-1; factors=[]
 for k in range(2,x+1):
  if k*k>x:break
  if x%k==0:
   factors.append(k)
   while x%k==0:x//=k
 if x>1:factors.append(x)
 g=next(g for g in range(2,l) if all(pow(g,(l-1)//f,l)!=1 for f in factors))
 assert len({pow(g,k,l) for k in range(l-1)})==l-1
 return (l,g,pow(24,-1,l))
for raw in Path('generator.actual.log').read_text().splitlines():
 a=json.loads(raw); d,e,J,w=a['D'],a['phase'],a['J'],a['width']
 moduli=[generate(l) for l in a['moduli']]
 ts=','.join('⟨'+','.join(map(str,t))+'⟩' for t in moduli)
 name=f'TableBench{d}w{w}'
 Path(name+'.lean').write_text(f"""import PowerTable
namespace {name}
open CubicPowerTable
set_option maxRecDepth 48000
set_option maxHeartbeats 80000000
theorem exact_word_checksum :
    listMask {d} {J} {w} {e} [{ts}] % {a['hash_mod']}={a['hash']} := by decide +kernel
#print axioms exact_word_checksum
end {name}
""")
