import fs from 'node:fs';
import crypto from 'node:crypto';

const proof = fs.readFileSync('Proof.lean');
const log = fs.readFileSync('verification/ci-audit.log', 'utf8');
const target = 'LehmerTotient.ThreePrimeFactors.not_totient_dvd';
const match = log.match(/'LehmerTotient\.ThreePrimeFactors\.not_totient_dvd' depends on axioms: \[([^\]]*)\]/);
const axioms = match?.[1].split(',').map(x => x.trim()).filter(Boolean).sort();
const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const proofSha = crypto.createHash('sha256').update(proof).digest('hex');
const expected = fs.readFileSync('proof.sha256', 'utf8').trim().split(/\s+/)[0];
const manifest = JSON.parse(fs.readFileSync('lake-manifest.json', 'utf8').replace(/^\uFEFF/, ''));
const sourceManifest = JSON.parse(fs.readFileSync('source/fc-lake-manifest.json', 'utf8').replace(/^\uFEFF/, ''));
const dependenciesMatch = sourceManifest.packages.every(p => manifest.packages.some(q =>
  p.name === q.name && p.rev === q.rev && p.url === q.url));
const fc = manifest.packages.find(p => p.name === 'formal_conjectures');
const passed = !!axioms && axioms.every(x => allowed.has(x)) &&
  !/:\d+:\d+: error/.test(log) && !/\b(sorry|sorryAx|axiom|native_decide)\b/.test(proof.toString()) &&
  proofSha === expected && dependenciesMatch && fc?.rev === '9097e2f90e66d2f6244209cb1c07f7120d17ec53';
const result = {verdict: passed ? 'accepted' : 'rejected', target, proof_sha256: proofSha,
  axioms, dependencies_match: dependenciesMatch, dependencies: manifest.packages.map(p => ({name:p.name, rev:p.rev})),
  scope: 'independent subtheorem, original import, expanded root guard', original_conjecture_solved:false,
  checked_at: new Date().toISOString()};
fs.writeFileSync('verification/ci-verdict.json', JSON.stringify(result, null, 2) + '\n');
console.log(JSON.stringify(result, null, 2));
if (!passed) process.exit(1);
