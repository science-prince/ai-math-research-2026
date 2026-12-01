from pathlib import Path
import hashlib,json
case=Path(__file__).resolve().parent
proof=(case/'Proof.lean').read_text(encoding='utf-8-sig')
audit=(case/'ExactAudit.lean').read_text(encoding='utf-8-sig')
combined='import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1\n'+proof+'\n'+'\n'.join(x for x in audit.splitlines() if not x.startswith('import '))+'\n'
for name,src in [('BaselineMain','main-H1.lean'),('BaselinePR','pr-139543-H1.lean')]:
    body=(case/'source'/src).read_text(encoding='utf-8-sig')
    body='\n'.join(x for x in body.splitlines() if not x.startswith('import '))
    combined+=f'\nnamespace {name}\n'+body+f'\nend {name}\n'
    combined+=f'example : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := _root_.{name}.OMA.solution\n#print axioms {name}.OMA.solution\n'
(case/'verification'/'ExactCombined.lean').write_text(combined,encoding='utf-8',newline='\n')
files=['Proof.lean','ExactAudit.lean','verification/ExactCombined.lean','source/main-H1.lean','source/pr-139543-H1.lean','OMAReductions/R_ErdosMoser_erdos_moser_conjecture_R1.lean']
(case/'verification'/'audit-input-sha256.json').write_text(json.dumps({f:hashlib.sha256((case/f).read_bytes()).hexdigest() for f in files},indent=2)+'\n',encoding='utf-8')
print('Prepared one combined exact-target and baseline axiom audit.')
