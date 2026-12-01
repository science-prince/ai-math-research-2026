#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check proof.sha256
mkdir -p verification
lake build .lake/packages/formal_conjectures/FormalConjectures/GreensOpenProblems/65.lean
cat Proof.lean Guard.lean > verification/CI-Audit.lean
lake env lean -j1 verification/CI-Audit.lean > verification/ci-audit.log 2>&1
cat verification/ci-audit.log
node --input-type=module <<'JS'
import fs from 'node:fs';
const log = fs.readFileSync('verification/ci-audit.log', 'utf8');
const allowed = new Set(['propext','Classical.choice','Quot.sound']);
for (const suffix of ['not_gap','separated','local_seven','interval_card_bound',
  'seven_block_bound','local_seven_sharp','integer_interval_bound']) {
  const name = 'Green65.PrimeMinusOneFinite.' + suffix;
  const escaped = name.replaceAll('.', '\\.');
  const m = log.match(new RegExp("'"+escaped+"' depends on axioms: \\[(.*?)\\]", 's'));
  if (!m || m[1].split(',').map(x=>x.trim()).filter(Boolean).some(x=>!allowed.has(x)))
    throw new Error('Missing or disallowed axiom audit: '+name);
}
console.log('All seven transitive axiom audits passed.');
JS
