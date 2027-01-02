#!/usr/bin/env python3
import hashlib,json,re
from pathlib import Path
P=Path('.')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
timing={}
for l in (P/'timing.log').read_text().splitlines():
    if x:=re.fullmatch(r'([A-Za-z0-9_]+) EXIT=(\d+) NANOSEC=(\d+) OLEAN=(\d+)',l):
        timing[x[1]]=tuple(map(int,x.groups()[1:]))
E=[20,140,86,326,158,278,56,176,62,302,196,316]
files=[*[f'PrimeMarks{j}' for j in range(6)],'PrimeUnionMarks']
for e in E:
    files.extend([f'PrimeCover{e}',*[x.stem for x in sorted(P.glob(f'PrimeCert{e}_*.lean')) if '.v1.' not in x.name],f'PrimeEnd{e}'])
files+=['PrimeCombined','Receipt210']
assert len(files)==104,len(files)
allowed={'propext','Classical.choice','Quot.sound'}
audit_total=0
mods={}
for n in files:
    src=P/(n+'.lean');log=P/(n+'.actual.log');obj=P/(n+'.olean')
    assert timing[n][0]==0 and obj.stat().st_size==timing[n][2]>0,n
    s=log.read_text()
    assert not re.search(r'\b(error|sorryAx|warn(?:ing)?):|depends on axioms:[^\[]*\[[^\]]*sorryAx|uses .sorry.',s),n
    entries={}
    for m in re.finditer(r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s):
        a={x.strip() for x in (m[3] or '').split(',') if x.strip()}
        assert a<=allowed,(n,m[1],a)
        assert m[1] not in entries
        entries[m[1]]=sorted(a)
    assert len(entries)==src.read_text().count('#print axioms '),(n,len(entries))
    for d in entries: assert '#print axioms '+d.split('.')[-1] in src.read_text(),d
    audit_total+=len(entries)
    mods[n]=dict(seconds=timing[n][1]/1e9,exit=0,olean_bytes=timing[n][2],source_sha256=sha(src),
        log_sha256=sha(log),olean_sha256=sha(obj),axioms=entries)
assert audit_total==901,audit_total
counts={}
total_c=0
for e in E:
    t=json.loads((P/f'data{e}.json').read_text())
    log=(P/f'independent{e}.actual.log').read_text()
    checks=dict((a,int(b)) for a,b in re.findall(r'([A-Z_0-9]+)=(\d+)\b(?!\.)',log))
    clo=[e+360*j for j in range(7)]
    assert checks['WIDTH']==8554514 and checks['E360']==e and checks['E2520_CLASSES']==7 and checks['MISMATCH']==0
    assert checks['EXACT_PROSPECTS']==len(t['rules'])==len(t['candidates'])
    assert checks['FACTORS']+checks['DIRECT']+checks['REFINED_PARENT_ROWS']==len(t['rules'])
    assert checks['REFINED_MODULAR']+checks['VERIFIED_KNOWN_TAIL']==7*checks['REFINED_PARENT_ROWS']
    total_c+=checks['CUBIC_COMPARISONS']
    counts[e]=dict(fine_phases=clo,check=checks,producer_data_sha256=sha(P/f'data{e}.json'),
                   independent_log_sha256=sha(P/f'independent{e}.actual.log'))
assert total_c==26346814
source_tally=json.loads(Path('batch-generation.actual.log').read_text())
assert (source_tally['prospects'],source_tally['sources'],source_tally['marks'])==(21088,496,7292)
receipt=dict(pinned_lean='4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
    pinned_formal_conjectures='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    pinned_mathlib='0df444a360eaa60ab8c11dca51a86af692955474',
    phase_count_closed=210,phase_count_new=84,phase_count_legal=840,phase_count_remaining=630,
    coarse_mod360_closed=30,covered_mod120=[8,20,38,56,62,76,80,86,92,104],mod120_min_exponent=14,
    prior_certified_all_phase_prefix=7040,prior_certified_all_phase_primes=1889,
    external_literal_cube_comparisons=total_c,producer=source_tally,phases=counts,
    modules=mods,audits=audit_total,accepted_modules=len(mods),remote_jobs=0,remote_credits=0)
(P/'actual-receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps(dict(accepted_modules=len(mods),audits=audit_total,classes_new=84,remain=630)))
