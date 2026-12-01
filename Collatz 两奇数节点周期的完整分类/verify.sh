#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check proof.sha256
mkdir -p verification
cat Proof.lean AuditSuffix.lean > verification/CI-Audit.lean
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false verification/CI-Audit.lean \
  > verification/ci-audit.log 2>&1
cat verification/ci-audit.log
node --input-type=module <<'JS'
import fs from 'node:fs';
import crypto from 'node:crypto';
const target = 'CollatzConjecture.TwoOddCycle.classification';
const log = fs.readFileSync('verification/ci-audit.log', 'utf8');
const escaped = target.replaceAll('.', '\\.');
const match = log.match(new RegExp("'" + escaped + "' depends on axioms: \\[(.*?)\\]", 's'));
const axioms = match ? match[1].split(',').map(x => x.trim()).filter(Boolean).sort() : null;
const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
if (!axioms || axioms.some(x => !allowed.has(x))) throw new Error('Missing or disallowed axiom audit');
const proof = fs.readFileSync('Proof.lean');
const result = {verdict:'accepted', target, axioms, parent_conjecture_proved:false,
  proof_sha256:crypto.createHash('sha256').update(proof).digest('hex'),
  checked_at:new Date().toISOString(), toolchain:'leanprover/lean4:v4.33.1'};
fs.writeFileSync('verification/ci-verdict.json', JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify(result,null,2));
JS
