const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const [, , file, expectedName] = process.argv
const rows = fs.readFileSync(file, 'utf8').split(/\r?\n/).filter(Boolean).map(s => JSON.parse(s))
assert.equal(rows.filter(m => m.severity === 'error').length, 0)
const expected = [
  'OMA guard: ok',
  'OMA_AUDIT_c999add7df47282e42b801f3f420797b',
  "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
]
for (const [i, msg] of expected.entries()) {
  const matches = rows.filter(m => m.severity === 'information' && !m.caption &&
    path.basename(m.fileName) === expectedName && m.pos.line === 2015 + i && m.pos.column === 0)
  assert.deepEqual(matches.map(m => m.data), [msg])
}
console.log('Root target and axiom audit passed.')
