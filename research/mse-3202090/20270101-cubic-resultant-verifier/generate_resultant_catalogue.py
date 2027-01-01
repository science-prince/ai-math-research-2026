from pathlib import Path
from collections import defaultdict
import json
r=json.loads(Path('../cover-all.json').read_text()); assert r['D']==2520 and not r['missing']
p=defaultdict(set)
for s in r['covered']:
    q,e,g,ws=(s[k] for k in ('q','e','g','ws'))
    for b,(l,h) in enumerate(ws):
        for u in range(h//g):
            p[l].add((pow(q,e+2520*(b+g*u),l)-q)%l)
assert len(p)==178 and sum(map(len,p.values()))==1617
s=['import Frobenius','import CompactTail','namespace CubicResultantCatalogue',
   'open CubicFrobenius CubicForbiddenGroupBit CubicCompactTail',
   'set_option maxRecDepth 14000','set_option maxHeartbeats 4000000']
for l,ys in sorted(p.items()):
    s+=[f'def residues{l} : List Nat := '+json.dumps(sorted(ys),separators=(',',':')),
        f'theorem checked{l} : readyCompact {l} (.listed residues{l})=true :=',
        f'  ready_by_resultant {l} residues{l} (by norm_num) (by decide +kernel)',
        f'def ready{l} : CheckedMark := ⟨{l},.listed residues{l},checked{l}⟩',
        f'#print axioms checked{l}']
s += ['def resultantMarks : Array CheckedMark := #['+','.join(f'ready{l}' for l in sorted(p))+']',
      'theorem catalogue_size : resultantMarks.size=178 := by decide +kernel', '#print axioms catalogue_size',
      'end CubicResultantCatalogue','']
Path('ResultantCatalogue.lean').write_text('\n'.join(s))
a=Path('../tail-lean-v2/TailPacket00.lean').read_text().replace('import TailMarksJoin','import ResultantCatalogue').replace('namespace CubicGlobalTails','namespace CubicResultantReplay').replace('end CubicGlobalTails','end CubicResultantReplay').replace('allMarks','CubicResultantCatalogue.resultantMarks')
Path('ResultantReplay.lean').write_text(a)
