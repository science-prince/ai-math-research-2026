"""Prepare the exact-root guard and transitive axiom audit used by check.sh."""
from pathlib import Path

root = Path(__file__).resolve().parent.parent
source = root / 'proofs/oeis-a000079.R1.H4.R1.H1.lean'
names = [
    'OMA.HailstoneCertificate.trace_sound',
    'OMA.HailstoneCertificate.trace_descent',
    'OMA.HailstoneCertificate.drops_sound',
    'OMA.HailstoneCertificate.stays_sound',
    'OMA.HailstoneCertificate.firstDrop_sound',
    'OMA.HailstoneCertificate.contracts_sound',
    'OMA.HailstoneCertificate.schedule_checked',
    'OMA.HailstoneCertificate.first_descent',
    'OMA.HailstoneCertificate.sharp_witness',
    'OMA.HailstoneCertificate.optimal_uniform_bound',
    'OMA.HailstoneCertificate.contraction_witness',
    'OMA.HailstoneCertificate.optimal_contraction_constant',
    'OMA.solution',
]
guard = '\nexample : _root_.OMA.R_oeis_a000079_R1_H4_R1.H1 := _root_.OMA.solution\n'
audit = '\n'.join('#print axioms ' + name for name in names) + '\n'
(root / 'verification/SubmissionAudit.lean').write_text(
    source.read_text(encoding='utf-8') + guard + audit, encoding='utf-8', newline='\n'
)
print(f'Prepared exact target guard and {len(names)} axiom audits')
