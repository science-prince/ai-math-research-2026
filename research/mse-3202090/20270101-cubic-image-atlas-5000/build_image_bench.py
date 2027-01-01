from pathlib import Path
import re
raw=Path('../greedy-coarse/GreedyMarks0.lean').read_text()
mark=re.findall(r'^def markBits(\d+) : Marks := .bits (0x[0-9a-f]+)$',raw,re.M)
assert len(mark)==39
a=['import ImageMemo','namespace CachedFixture0','open CubicImageMemo CubicSyntheticPeriods',
   'set_option maxRecDepth 40000','set_option maxHeartbeats 52000000']
b=['import ImageMemoFixture0','namespace CachedFixture0','open CubicImageMemo CubicForbiddenGroupBit CubicCompactTail',
   'set_option maxRecDepth 40000','set_option maxHeartbeats 52000000']
js=[]
for ls,ms in mark:
    l=int(ls)
    w=sum(1<<v for v in {(x*x*x-x)%l for x in range(l)})
    a += [f'def imageWord{l} : Nat := {hex(w)}',
          f'theorem exactImage{l} : imageWord{l}=cubicImage {l} := by decide +kernel',
          f'def memo{l} : CachedImage := ⟨{l},imageWord{l},by decide,exactImage{l}⟩',
          f'#print axioms exactImage{l}']
    b += [f'theorem empty{l} : excludes memo{l} {ms}=true := by decide +kernel',
          f'def transfer{l} : CheckedMark := viaMemo memo{l} {ms} empty{l}',
          f'#print axioms empty{l}']
    assert int(ms,16)&w==0
    js.append((l,hex(w),ms))
a += ['end CachedFixture0','']
b += ['end CachedFixture0','']
Path('ImageMemoFixture0.lean').write_text('\n'.join(a))
Path('ImageMemoReuse0.lean').write_text('\n'.join(b))
Path('bench-image-data.tsv').write_text(''.join(f'{l}\t{w}\t{m}\n' for l,w,m in js))
Path('ImageMemoDirectControl0.lean').write_text(raw.replace('CubicGreedyCoarseMarks','ImageMemoDirectControl0'))
print('MODULI',len(mark),'RAW_CUBE_VALUES',sum(int(n) for n,_ in mark))
