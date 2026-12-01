import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import assert from 'node:assert/strict';
const m = JSON.parse(readFileSync('manifest.json', 'utf8'));
const hash = p => createHash('sha256').update(readFileSync(p)).digest('hex');
assert.equal(hash(m.proof_path), m.proof_sha256, 'proof differs from locally checked source');
assert.equal(hash('Audit.lean'), m.audit_sha256, 'audit differs from locally checked source');
const proof = readFileSync(m.proof_path, 'utf8');
assert.equal(readFileSync('Audit.lean', 'utf8'), proof + '\n' + m.root_guard + '\n#print axioms OMA.solution\n');
if (process.argv.includes('--pins')) {
  for (const [name, pin] of [['formal_conjectures', m.formal_conjectures_pin], ['mathlib', m.mathlib_pin]]) {
    assert.equal(execFileSync('git', ['-C', '.lake/packages/' + name, 'rev-parse', 'HEAD'], {encoding:'utf8'}).trim(), pin);
  }
}
const index = process.argv.indexOf('--axioms');
if (index >= 0) {
  const log = readFileSync(process.argv[index + 1], 'utf8');
  assert(!/:\d+:\d+: error/.test(log), 'Lean reported errors');
  const report = log.match(/'OMA.solution' depends on axioms: \[(.*?)\]/s);
  assert(report, 'missing exact theorem axiom report');
  const axioms = report[1].split(',').map(s => s.trim()).filter(Boolean);
  assert(axioms.every(a => m.allowed_axioms.includes(a)), 'forbidden axiom');
  writeFileSync('verification/ci-verdict.json', JSON.stringify({problem_id:m.problem_id, verdict:'accepted', proof_sha256:m.proof_sha256, axioms, checked_at:new Date().toISOString()}, null, 2) + '\n');
}
console.log('Source, exact-root audit and requested checks are consistent.');
