import json
from pathlib import Path
Z=[]
for x in range(5,5001):
    if all(x%d for d in Z if d*d<=x) and x%2 and x%3:
        Z.append(x)
assert len(Z)==667 and max(Z)==4999
groups=[[] for _ in range(24)]
for x in reversed(Z): min(groups,key=sum).append(x)
data={}
for i,g in enumerate(groups):
    a=['import ImageMemo','namespace CubicUniversalMemo','open CubicImageMemo CubicSyntheticPeriods',
       'set_option maxRecDepth 42500','set_option maxHeartbeats 72000000']
    for l in sorted(g):
        w=hex(sum(1<<v for v in {(x*x*x-x)%l for x in range(l)}))
        data[l]=w
        a += [f'def readyWord{l} : Nat := {w}',
              f'theorem exact{l} : readyWord{l}=cubicImage {l} := by decide +kernel',
              f'def cache{l} : CachedImage := ⟨{l},readyWord{l},by decide,exact{l}⟩',
              f'#print axioms exact{l}']
    Path(f'UniversalImage{i}.lean').write_text('\n'.join(a+['end CubicUniversalMemo','']))
a=[f'import UniversalImage{i}' for i in range(len(groups))]
a += ['namespace CubicUniversalMemo','open CubicImageMemo',
    'set_option maxRecDepth 30000','set_option maxHeartbeats 15000000',
    'def allSmallImages : Array CachedImage := #['+','.join(f'cache{l}' for l in Z)+']',
    'theorem exactModulusCount : allSmallImages.size=667 := by decide +kernel',
    'theorem exactOrderedModuli : (allSmallImages.toList.map CachedImage.modulus)='+str(Z)+' := by decide +kernel',
    '#print axioms exactModulusCount','#print axioms exactOrderedModuli','end CubicUniversalMemo','']
Path('ImageAtlas5000.lean').write_text('\n'.join(a))
Path('images.tsv').write_text(''.join(f'{l}\t{data[l]}\n' for l in Z))
print(json.dumps(dict(moduli=len(Z),upper=4999,cubic_inputs=sum(Z),slices=len(groups),group_load=[sum(g) for g in groups])))
