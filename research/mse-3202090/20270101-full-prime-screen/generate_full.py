from pathlib import Path
from math import isqrt
from sys import argv
import json
from bands_src import lean_groups,groups
J,B,W=2944,524288,8554514
N=(W+B-1)//B
cut=isqrt(205379000-1)
ps=[]
for l in range(5,cut+1):
    if l%2 and l%3 and all(l%p for p in ps if p*p<=l):ps.append(l)
fs=[(d,(-25*pow(24,-1,d))%d) for d in ps]
a=['import ScreenJoin','namespace CubicPrimeStrips',
   'open CubicFactorBands',
   'set_option maxRecDepth 100000','set_option maxHeartbeats 200000000',
   'def allBands : List FactorBand := '+lean_groups(fs,240000),
   'end CubicPrimeStrips','']
Path('AllScreenBands.lean').write_text('\n'.join(a))
indices=range(N) if argv[1]=='all' else map(int,argv[1:])
for k in indices:
    assert 0<=k<N
    start=J+B*k
    xs=bytearray(b'\x01')*B
    for d,r in fs:
        a=(r-start)%d
        xs[a::d]=bytes(len(xs[a::d]))
    jpg=bytes(sum(x<<b for b,x in enumerate(xs[t:t+8])) for t in range(0,B,8))
    Path(f'block{k}.bits').write_bytes(jpg)
    ks=[hex(int.from_bytes(jpg[i:i+4096],'little')) for i in range(0,len(jpg),4096)]
    b=['import AllScreenBands','namespace CubicPrimeStrips',
       'open CubicSavedPrimeScreen CubicFactorBands CubicScreenJoin CubicGridBitGate',
       'set_option maxRecDepth 100000','set_option maxHeartbeats 380000000',
       f'def bits{k} : Nat := concatChunks 32768 [',',\n'.join(ks)+']',
       f'theorem exact{k} : bits{k}=unmarked {B} (blocks {start} {B} allBands) := by decide +kernel',
       f'def piece{k} : Part {J} {B} := ⟨{k},fromFactorBands {start} {B} allBands bits{k} exact{k}⟩',
       f'#print axioms exact{k}','end CubicPrimeStrips','']
    Path(f'ScreenBlock{k}.lean').write_text('\n'.join(b))
    count=sum(xs[:min(B,W-k*B)])
    print(json.dumps(dict(index=k,start=start,width=B,in_range=min(B,W-k*B),cut=cut,divisors=len(ps),bands=len(groups(fs,240000)),prospective_prime_lanes=count)))
