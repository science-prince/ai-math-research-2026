from pathlib import Path
from hashlib import sha256
import json,sys
h=Path(__file__).resolve().parent
def data(n,d):
 p=(h/n).read_bytes()
 assert sha256(p).hexdigest()==d,n
 return p
core=data('h2-next128-packed-mixed-v35.verified.lean','9c8abfda6d307aca216b4b6ef26de81a771599d670a6348903b16a852d1c93a9').decode()
core=core[:core.index('namespace WiderH2Next128')]
orig=data('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
trim=json.loads(data('rank-residual-upper-trim.table.json','9637326dd1a1a65f638c4c71cf796eee3069718990a9ae2da82d9d5cbbdfba18'))
trim={r[0]:r for r in trim}
base,width=int(sys.argv[2]),int(sys.argv[3])
assert 0<width<=512 and 4501<=base and base+width<=31505
before=orig[base-4501:base-4501+width]
rows=bytes(255 if v>=66 else v for v in before)
holes=[base+i for i,x in enumerate(rows) if x==255]
assert len(holes)<=8 and all(n in trim for n in holes)
s=core[:core.index('def pilotRows : List Row')]
j=core.index('set_option maxRecDepth',core.index('def pilotRows : List Row'))
q=[]
for n in holes:
 p,B,m,L,U,M=trim[n]
 assert p==n and m in (n,n+1)
 q.append(f'  ⟨{n},{B},{"true" if m==n+1 else "false"},{L},{U}⟩')
s+='def pilotRows : List Row := [\n' + ',\n'.join(q)+'\n]\n\n'+core[j:]
s+="""
namespace WiderH2SecondPilot

def later : List Nat := WiderResidualBatch.pilotRows.map WiderResidualData.Row.n

"""
blocks=[]
for i in range(0,width,32):
 b=rows[i:i+32]; x=base+i; w=len(b); z=int.from_bytes(b,'little')
 assert z.to_bytes(w,'little')==b
 blocks.append((x,w))
 s+=f"""def word{x} : Nat := {z}

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem checked{x} : WiderH2Route.verifyBlock {x} {w} word{x} = true := by decide +kernel
#print axioms checked{x}

theorem marked{x} : WiderH2VerifiedChunk.markerOK {x} {w} word{x} later = true := by decide +kernel
#print axioms marked{x}

theorem covers{x} (i : Nat) (hi : i<{w}) :
    (Nat.fib ({x}+i)).totient ≠ (Nat.fib ({x}+i+1)).totient :=
  WiderH2VerifiedChunk.sound (by decide) (by decide) checked{x} marked{x} WiderResidualBatch.pilotAll i hi
#print axioms covers{x}

"""
s+=f"""theorem covers_all (n : Nat) (hLo : {base} ≤ n) (hHi : n ≤ {base+width-1}) :
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by
"""
def proof(xs,tab):
 if len(xs)==1:
  x,w=xs[0]
  return tab+f'have h := covers{x} (n-{x}) (by omega)\n'+tab+f'have e : {x}+(n-{x})=n := by omega\n'+tab+'simpa only [e] using h\n'
 mid=len(xs)//2
 c=xs[mid][0]-1
 return tab+f'by_cases h{c} : n≤{c}\n'+tab+'·\n'+proof(xs[:mid],tab+'  ')+tab+'·\n'+proof(xs[mid:],tab+'  ')
s+=proof(blocks,'  ')+'\n#print axioms covers_all\nend WiderH2SecondPilot\n'
p=h/sys.argv[1]; assert p.parent==h and p.suffix=='.lean'
raw=s.encode()
with p.open('xb') as f:f.write(raw)
left=[[base+i,old] for i,(old,new) in enumerate(zip(before,rows)) if old<255 and new==255]
print(json.dumps(dict(source=p.name,bytes=len(raw),sha256=sha256(raw).hexdigest(),interval=[base,base+width-1],blocks=len(blocks),markers=holes,switched_from_large_wheel=left,counts=[sum(x<2 for x in rows),sum(2<=x<34 for x in rows),sum(34<=x<255 for x in rows),len(holes)])))
