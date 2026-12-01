import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';

const json = p => JSON.parse(readFileSync(p, 'utf8').replace(/^\uFEFF/, ''));
const fail = m => { throw new Error(m); };
const digest = p => createHash('sha256').update(readFileSync(p)).digest('hex');
const local = json('verification/local-exact-verdict.json');
if (local.verdict !== 'accepted') fail('Missing accepted local receipt');
for (const [file, sha] of Object.entries(local.input_sha256)) {
  if (digest(file) !== sha) fail(`Different verified bytes: ${file}`);
}
for (const file of ['Proof.lean', 'ExactAudit.lean']) {
  if (/\b(sorry|sorryAx|axiom|native_decide|admit)\b/.test(readFileSync(file, 'utf8'))) {
    fail(`Forbidden token: ${file}`);
  }
}
const manifest = json('lake-manifest.json');
const mathlib = manifest.packages.find(p => p.name === 'mathlib');
if (mathlib.rev !== local.mathlib_rev || mathlib.inputRev !== local.mathlib_rev) fail('Mathlib pin mismatch');
if (readFileSync('lean-toolchain','utf8').trim() !== local.toolchain) fail('Lean pin mismatch');
if (process.argv.includes('--pins')) {
  for (const p of manifest.packages) {
    const actual = execFileSync('git', ['-C', `.lake/packages/${p.name}`, 'rev-parse', 'HEAD'], {encoding:'utf8'}).trim();
    if (actual !== p.rev) fail(`Dependency revision mismatch: ${p.name}`);
  }
}
const at = process.argv.indexOf('--axioms');
if (at >= 0) {
  const text = readFileSync(process.argv[at+1], 'utf8');
  const allowed = new Set(['propext','Classical.choice','Quot.sound']);
  const axioms = {};
  for (const name of Object.keys(local.axioms)) {
    const escaped = name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const match = text.match(new RegExp(`'${escaped}' depends on axioms: \\[(.*?)\\]`, 's'));
    const none = text.includes(`'${name}' does not depend on any axioms`);
    if (!match && !none) fail(`Missing axiom audit: ${name}`);
    axioms[name] = match ? match[1].split(',').map(x=>x.trim()).filter(Boolean).sort() : [];
    if (axioms[name].some(x=>!allowed.has(x))) fail(`Forbidden dependency: ${name}`);
    if (JSON.stringify(axioms[name]) !== JSON.stringify(local.axioms[name])) fail(`Different axiom output: ${name}`);
  }
  writeFileSync('verification/ci-verdict.json', JSON.stringify({verdict:'accepted',checked_at:new Date().toISOString(),
    proof_sha256:digest('Proof.lean'),input_sha256:local.input_sha256,axioms,original_parent_proved:false},null,2)+'\n');
}
console.log('Verified proof/audit hashes, pinned manifest, and requested axiom evidence.');
