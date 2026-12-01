import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';

const sha = b => crypto.createHash('sha256').update(b).digest('hex');
const expected = JSON.parse(fs.readFileSync('SHA256SUMS.json', 'utf8'));
for (const [name, hash] of Object.entries(expected)) {
  if (sha(fs.readFileSync(name)) !== hash) throw new Error(`Changed input: ${name}`);
}
const manifest = JSON.parse(fs.readFileSync('lake-manifest.json', 'utf8'));
const pins = JSON.parse(fs.readFileSync('source/dependency-pins.json', 'utf8'));
if (manifest.packages.length !== Object.keys(pins).length) throw new Error('Dependency count differs');
for (const p of manifest.packages) {
  if (p.type !== 'git' || p.rev !== pins[p.name]) throw new Error(`Wrong pin: ${p.name}`);
  if (process.argv.includes('--pins')) {
    const actual = execFileSync('git', ['-C', path.join('.lake/packages', p.name), 'rev-parse', 'HEAD'], {encoding:'utf8'}).trim();
    if (actual !== p.rev) throw new Error(`Checkout differs: ${p.name}`);
  }
}
for (const name of ['Proof.lean', 'ExactAudit.lean']) {
  const source = fs.readFileSync(name, 'utf8');
  if (/\b(sorry|sorryAx|axiom|native_decide)\b/.test(source)) throw new Error(`Forbidden proof token in ${name}`);
}
const required = [
  'Erdos242.TypeII.parametrization_iff', 'Erdos242.TypeII.parameter_recovery',
  'Erdos242.TypeII.parameters_unique', 'Erdos242.TypeII.parameter_order',
  'Erdos242.TypeII.ordered_parametrization_iff', 'TypeIIExactAudit.parent_type',
  'TypeIIExactAudit.expanded_target', 'TypeIIExactAudit.expanded_ordered_target',
  'TypeIIExactAudit.example_five',
];
const index = process.argv.indexOf('--axioms');
if (index >= 0) {
  const logName = process.argv[index+1];
  const log = fs.readFileSync(logName, 'utf8');
  if (/(?:\berror:|\bsorryAx\b)/.test(log)) throw new Error('Lean log contains an error or placeholder axiom');
  const axioms = {};
  for (const m of log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/gs)) {
    axioms[m[1]] = m[2].split(',').map(s=>s.trim()).filter(Boolean).sort();
  }
  for (const m of log.matchAll(/'([^']+)' does not depend on any axioms/g)) axioms[m[1]]=[];
  const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
  for (const name of required) {
    if (!axioms[name] || axioms[name].some(a=>!allowed.has(a))) throw new Error(`Missing or invalid audit: ${name}`);
  }
  const verdict = {verdict:'accepted', inputs:expected, axioms, log:logName, log_sha256:sha(fs.readFileSync(logName)),
    checked_at:new Date().toISOString(), scope:'Source hashes, ten dependency pins and nine printed axiom audits'};
  fs.mkdirSync('verification', {recursive:true});
  const outIndex = process.argv.indexOf('--out');
  const output = outIndex < 0 ? 'verification/evidence-verdict.json' : process.argv[outIndex+1];
  fs.writeFileSync(output, JSON.stringify(verdict,null,2)+'\n');
}
console.log(`Verified ${Object.keys(expected).length} source hashes and ${Object.keys(pins).length} dependency pins`);
