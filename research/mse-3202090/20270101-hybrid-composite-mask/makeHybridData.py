from pathlib import Path
import json
raw=Path('../raw-survivors-all-q-after2944.tsv').read_text().splitlines()
rows=[tuple(map(int,r.split())) for r in raw[1:]]
assert len(rows)==9643 and all(q==25+24*j and 2944<=j<8557458 and (d==0 or q%d==0) for j,q,e,d in rows)
pr=[(j,q,e) for j,q,e,d in rows if d==0]; a=[(j,q,e,d) for j,q,e,d in rows if d>151]
assert len(pr)==1023 and len(a)==1054
ref=[tuple(map(int,r.split())) for r in Path('../residual-independent.tsv').read_text().splitlines()[1:]]
assert pr==[r for r in ref if r[0]>=2944]
point=sorted({(j,d) for j,q,e,d in a}); assert len(point)==900
divs=[l for l in range(5,152) if all(l%d for d in range(2,int(l**0.5)+1))]
seeds=[(d,next(r for r in range(d) if (25+24*r)%d==0)) for d in divs]; assert len(seeds)==34
Path('hybrid-points.json').write_text(json.dumps(dict(points=point,seeds=seeds,extra_phases=a),separators=(',',':'))+'\n')
s=['import GridHybrid','namespace CubicHybridData','open CubicHybridComposite CubicPeriodicComposite CubicInitPhaseBlock',
   'set_option maxRecDepth 18000','set_option maxHeartbeats 18000000']
keys=[]
for i in range(0,len(point),100):
 a=point[i:i+100]; n='corrections'+str(i//100); keys.append(n)
 s+=['def '+n+' : List PointFactor := ['+','.join(f'⟨{j},{d}⟩' for j,d in a)+']',
     'theorem '+n+'_ok : '+n+'.all checked=true := by decide +kernel',
     '#print axioms '+n+'_ok']
s+=['def corrections : List PointFactor := '+' ++ '.join(keys),
    'def seeds : List FactorSeed := ['+','.join(f'⟨{d},{r}⟩' for d,r in seeds)+']',
    'theorem correctionCount : corrections.length=900 := by decide +kernel',
    'theorem seedCount : seeds.length=34 := by decide +kernel',
    'theorem allSeeds : seeds.all (seedOK 2944)=true := by decide +kernel',
    'theorem allCorrections : corrections.all checked=true := by',
    '  simp only [corrections,List.all_append,'+','.join(k+'_ok' for k in keys)+',Bool.and_self]',
    '#print axioms correctionCount','#print axioms seedCount','#print axioms allSeeds','#print axioms allCorrections',
    'end CubicHybridData','']
Path('GridHybridData.lean').write_text('\n'.join(s))
print(json.dumps(dict(corrections=len(point),small_periodic_seeds=len(seeds),extra_phases=len(a),prime_phases=len(pr))))
