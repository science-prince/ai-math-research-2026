from pathlib import Path
import json, re, hashlib, subprocess
from datetime import datetime
R=Path(__file__).resolve().parent
V=R/'verification'
AX={'propext','Classical.choice','Quot.sound'}
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path): return json.loads(path.read_text(encoding='utf-8-sig'))
for tag in ['original-import','exact-01','module-proof','module-exact']:
    d=read(V/f'{tag}.log.run.json')
    assert d['state']=='finished' and d['exit_code']==0, (tag,d)
logs={tag:(V/f'{tag}.log').read_text(encoding='utf-8') for tag in ['exact-01','module-proof','module-exact']}
axioms={}
for log in logs.values():
    assert 'sorryAx' not in log and 'error:' not in log and 'error(' not in log
    for name,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
        items=[a.strip() for a in raw.split(',') if a.strip()]
        assert set(items)<=AX,(name,items)
        axioms[name]=items
expected={f'PerfectNumbers.EulerSigma.{s}' for s in ['EulerShape','sigma_mod_four_iff','sigma_odd_iff_square','sigma_square_odd','original_euler_form']}
assert set(axioms)==expected
proof=(R/'Proof.lean').read_text(encoding='utf-8')
audit=(R/'ExactAudit.lean').read_text(encoding='utf-8')
assert (V/'ExactCombined.lean').read_text(encoding='utf-8')==proof+'\n'+audit.removeprefix('import Proof\n')
# Comments are not executable Lean. Reject prohibited proof commands in the submitted implementation.
code=re.sub(r'/\-.*?\-/','',proof+'\n'+audit,flags=re.S)
code=re.sub(r'--[^\n]*','',code)
assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide|unsafe|implemented_by|admit)\b',code)
assert proof.count('import FormalConjectures.Wikipedia.PerfectNumbers')==1
assert '_root_.PerfectNumbers.odd_perfect_number.euler_form' in audit
manifest=read(R/'lake-manifest.json')
fc_manifest=read(R/'source/fc-lake-manifest.json')
expected_deps={p['name']:p['rev'] for p in fc_manifest['packages']}
actual_deps={p['name']:p['rev'] for p in manifest['packages'] if p['name']!='formal_conjectures'}
assert actual_deps==expected_deps
fc=[p for p in manifest['packages'] if p['name']=='formal_conjectures']
assert len(fc)==1 and fc[0]['rev']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and not fc[0]['inherited']
receipt={
 'verdict':'accepted','exit_code':0,'checked_at':datetime.now().astimezone().isoformat(),
 'worker':'admin4-20261201-019','problem_id':'PerfectNumbers.EulerSigma.sigma_mod_four_iff',
 'source_problem_id':'PerfectNumbers.odd_perfect_number_conjecture',
 'source_pool':'find a proof','scope':'independent complete criterion; parent conjecture not solved',
 'lean_toolchain':'leanprover/lean4:v4.33.1','fc_pin':fc[0]['rev'],
 'proof_sha256':sha(R/'Proof.lean'),'audit_sha256':sha(R/'ExactAudit.lean'),
 'combined_sha256':sha(V/'ExactCombined.lean'),'original_import_sha256':sha(R/'source/PerfectNumbers.lean'),
 'original_import':'FormalConjectures.Wikipedia.PerfectNumbers',
 'proof_module_compiled':True,'separate_imported_exact_audit_passed':True,
 'expanded_root_guards':True,'original_euler_type_guard':True,'parent_guard':'type only',
 'axioms':axioms,'static_prohibited_construct_scan':'passed',
 'shared_mutex':r'Local\AI4MATHSmallProblemsLeanCompiler','module_thread_flag':'-j1',
 'manifest_dependency_closure':'matches pinned FC manifest plus direct pinned FC dependency',
 'fresh_dependency_build_executed':False,'personal_ci':'not_configured_no_success_claim',
 'official_status':'not_required_per_user',
 'limitations':['Classical theorem; no novelty or shortest-proof claim.',
 'Related PR 164002 already has the general forward decomposition; contribution is an independent public equivalence interface.',
 'Original odd-perfect-number conjecture unresolved.',
 'Comparison is scoped; recursive upstream tree was truncated.']}
(V/'local-exact-verdict.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
if (R.parent/'progress.json').is_file():
    progress=read(R.parent/'progress.json')
    progress.update(phase='verified_awaiting_publication',updated_at=receipt['checked_at'])
    progress['results'][0].update(proof_sha256=receipt['proof_sha256'],local_verdict='accepted',countable=False)
    (R.parent/'progress.json').write_text(json.dumps(progress,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'verdict':'accepted','proof_sha256':receipt['proof_sha256'],'axiom_declarations':len(axioms)},indent=2))
