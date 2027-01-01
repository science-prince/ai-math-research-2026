from pathlib import Path
from collections import defaultdict
import json
from tree_src import tree_src
selected=[20,140,86,326,158,278,56,176,62,302,196,316]
T={e:json.loads(Path(f'data{e}.json').read_text()) for e in selected}
marks=defaultdict(set)
for e,d in T.items():
    assert (d['J'],d['W'],d['D'],d['phase'])==(2944,8554514,360,e)
    assert d['candidates']==[x[0] for x in d['rules']]
    for l,r in d['marks']: marks[l].update(r)
moduli=sorted(marks)
ind={l:i for i,l in enumerate(moduli)}
slices=[[] for _ in range(6)]
for l in sorted(moduli,reverse=True):
    min(slices,key=sum).append(l)
for g,ls in enumerate(slices):
    a=['import ImageAtlas5000','namespace CubicPrimeCoarseMarks',
       'open CubicImageMemo CubicUniversalMemo CubicForbiddenGroupBit CubicCompactTail',
       'set_option maxRecDepth 35000','set_option maxHeartbeats 35000000']
    for l in sorted(ls):
        z=hex(sum(1<<i for i in marks[l]))
        a += [f'def newBits{l} : Nat := {z}',
              f'theorem verifiedMark{l} : excludes cache{l} newBits{l}=true := by decide +kernel',
              f'def cl{l} : CheckedMark := viaMemo cache{l} newBits{l} verifiedMark{l}',
              f'#print axioms verifiedMark{l}']
    a += ['end CubicPrimeCoarseMarks','']
    Path(f'PrimeMarks{g}.lean').write_text('\n'.join(a))
a=['import DirectCertificate','import SevenFinePhases',*[f'import PrimeMarks{g}' for g in range(len(slices))]]
a+=['namespace CubicPrimeCoarseMarks','open CubicCompactTail',
    'def unionMarks : Array CheckedMark := #['+','.join(f'cl{l}' for l in moduli)+']',
    'end CubicPrimeCoarseMarks','']
Path('PrimeUnionMarks.lean').write_text('\n'.join(a))
for e,d in T.items():
    fs=d['rules']
    pack=[fs[i:i+64] for i in range(0,len(fs),64)]
    G=(len(pack)+4)//5
    kk=tree_src(d['candidates'])
    a=['import FullPrimeScreen','import CoarsePackedData',f'namespace PrimeCoarse{e}',
       'open CubicBalancedCover CubicPacked360Fixture CubicSavedPrimeScreen CubicPrimeStrips',
       'set_option maxRecDepth 80000','set_option maxHeartbeats 130000000',*kk, f'def extras : List Nat := {d["extra_moduli"]}',
       f'theorem coverage : covered (screened 2944 8554514 360 {e} primeScreenFull atlas extras) 8554514 coverKeys=true :=',
       '  by decide +kernel','#print axioms coverage',f'end PrimeCoarse{e}','']
    Path(f'PrimeCover{e}.lean').write_text('\n'.join(a))
    for g in range(G):
        a=['import PrimeUnionMarks',f'namespace PrimeCoarse{e}','open CubicSevenFinePhases CubicDirectCertificate CubicPrimeCoarseMarks',
           'set_option maxRecDepth 45000','set_option maxHeartbeats 42000000']
        for i in range(5*g,min(5*g+5,len(pack))):
            ps=pack[i]
            vs=[]
            for _,kind,*y in ps:
                if kind=='factor': raise ValueError('a certified prime is required')
                elif kind=='direct': vs.append(f'.immediate cl{y[0]} {y[1]}')
                elif kind=='refined':
                    sub=['.tail' if v[0]=='tail' else f'.certified cl{v[1]} {v[2]}' for v in y[0]]
                    assert len(sub)==7
                    vs.append('.refine7 #['+','.join(sub)+']')
                else: raise ValueError(kind)
            a.extend([f'def ks{i} : List Nat := '+str([r[0] for r in ps]),
                      f'def certs{i} : List CubicDirectCertificate.Decision := ['+','.join(vs)+']',
                      f'theorem packet{i} : batch 2944 {e} ks{i} certs{i}=true := by decide +kernel',
                      f'def obj{i} : CheckedCoarse 2944 {e} := CubicDirectCertificate.pack 2944 {e} ks{i} certs{i} packet{i}',
                      f'#print axioms packet{i}'])
        Path(f'PrimeCert{e}_{g}.lean').write_text('\n'.join(a+[f'end PrimeCoarse{e}','']))
    a=[f'import PrimeCover{e}',*[f'import PrimeCert{e}_{g}' for g in range(G)],
       'import PrefixEntire2944','import RemainingH1',f'namespace PrimeCoarse{e}',
       'open CubicBalancedCover CubicSevenFinePhases CubicPrimeStrips CubicPacked360Fixture CubicInitPhaseBlock',
       'set_option maxRecDepth 75000','set_option maxHeartbeats 85000000',
       f'def packages : List (CheckedCoarse 2944 {e}) := ['+','.join(f'obj{i}' for i in range(len(pack)))+']',
       'theorem exactWordKeyLink : coverKeys.positions=packages.flatMap CheckedCoarse.keys := by decide +kernel',
       f'''theorem wholeGrid (p m j : Nat) (hi : j<8557458) (phase : m%360={e})
    (hp : NoFactors (25+24*j)) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have fm : m%6={e}%6 := by rw [←phase,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · let i := j-2944
    have z : qAt 2944 i=25+24*j := by unfold qAt; omega
    rw [←z] at hp ⊢
    exact CubicSavedPrimeScreen.screened_closed p m 2944 8554514 {e} i primeScreenFull atlas extras
      coverKeys packages (by omega) phase hp exactWordKeyLink coverage
theorem unbounded (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (phase : m%360={e}){' (big : 14≤m)' if e==8 else ''} :
    p^3≠q^m+(p-q) := by
  intro eqn
  have m0 : m%360≤m := Nat.mod_le _ _
  have hm : 14≤m := {'big' if e==8 else 'by omega'}
  have ev : m%2=0 := by rw [←Nat.mod_mod_of_dvd m (show 2∣360 by decide),phase]
  obtain ⟨j,hj⟩ := DeeperExactCubicH1.even_base_grid hq op oq qp ev eqn
  have upper := Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn
  have bound : j<8557458 := by omega
  have pn : CubicInitPhaseBlock.NoFactors (25+24*j) :=
    CubicRemainingH1.prime_noFactors _ (hj ▸ hq)
  apply wholeGrid p m j bound phase pn
  rw [←hj]
  omega
#print axioms exactWordKeyLink
#print axioms wholeGrid
#print axioms unbounded
end PrimeCoarse{e}
''']
    Path(f'PrimeEnd{e}.lean').write_text('\n'.join(a))
    out=[]; tails=[]
    for j,c,*vals in fs:
        if c=='factor': z=f'{j} f {vals[0]} 0'
        elif c=='direct': z=f'{j} d {vals[0]} {vals[1]}'
        else:
            args=[]
            for b,v in enumerate(vals[0]):
                if v[0]=='tail':
                    tails.append((25+24*(2944+j),e+360*b));args.append('t 0 0')
                else: args.append(f'p {v[1]} {v[2]}')
            z=f'{j} r 0 0 '+' '.join(args)
        out.append(z)
    Path(f'extras{e}.tsv').write_text(' '.join(map(str,d['extra_moduli']))+'\n')
    Path(f'flat{e}.tsv').write_text('\n'.join(out)+'\n')
    Path(f'tails{e}.tsv').write_text(''.join(f'{q} {a}\n' for q,a in tails))
print(json.dumps(dict(scope_mod360=selected,sources=len(moduli),marks=sum(map(len,marks.values())),preverified_prime_mask=True,
    groups=[len(g) for g in slices],max_modulus=max(moduli),
    prospects=sum(len(d['rules']) for d in T.values()),
    packet_counts={e:(len(d['rules'])+63)//64 for e,d in T.items()})))
