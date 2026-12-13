import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const [reduction] = process.argv.slice(2)
function read(p) { return readFileSync(p, 'utf8').trim().split(/\r?\n/).map(x => JSON.parse(x)) }
const spec = JSON.parse(readFileSync(new URL('expected.json', import.meta.url), 'utf8'))
for (const [file, rows] of [[reduction, spec.reduction]]) {
  const messages = read(file)
  for (const m of messages) assert(!['error','warning'].includes(m.severity), m.data)
  const info = messages.filter(m => m.severity === 'information')
  assert.equal(info.length, rows.length)
  for (const {line,data} of rows) {
    const hits = info.filter(m => !m.caption && m.pos.column === 0 && m.pos.line === line)
    assert.equal(hits.length, 1)
    assert.equal(hits[0].data, data)
  }
}
assert.equal(spec.reduction.filter(m => m.data === 'OMA guard: ok').length, 1)
const deps = spec.reduction.filter(m => m.data.includes('depends on axioms:'))
assert.equal(deps.length, 16)
for (const row of deps) assert.match(row.data, /depends on axioms: \[propext, Classical.choice, Quot.sound\]$/)
console.log('Verified the conditional reduction, fixed sieve and 16 axiom reports. H1 and H2 remain open.')
