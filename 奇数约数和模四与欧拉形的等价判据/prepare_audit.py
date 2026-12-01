from pathlib import Path
R=Path(__file__).resolve().parent
proof=(R/'Proof.lean').read_text(encoding='utf-8')
audit=(R/'ExactAudit.lean').read_text(encoding='utf-8')
assert audit.startswith('import Proof\n')
(R/'verification/ExactCombined.lean').write_text(proof+'\n'+audit.removeprefix('import Proof\n'),encoding='utf-8',newline='\n')
