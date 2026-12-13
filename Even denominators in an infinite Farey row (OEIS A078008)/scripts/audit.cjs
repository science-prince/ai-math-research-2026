const assert = require('node:assert/strict')
const fs = require('node:fs')
const [source, log, nonce] = process.argv.slice(2)
const last = fs.readFileSync(source, 'utf8').trimEnd().split('\n').length
const rows = fs.readFileSync(log, 'utf8').trim().split(/\r?\n/).map(line => JSON.parse(line))
assert(!rows.some(r => r.severity === 'error'))
function message(line) {
  const entries = rows.filter(r => r.fileName === source && r.severity === 'information' &&
    !r.caption && r.pos.line === line && r.pos.column === 0)
  assert.equal(entries.length, 1)
  return entries[0].data.trim()
}
assert.equal(message(last - 2), 'OMA guard: ok')
assert.match(nonce, /^OMA_AUDIT_[a-f0-9]{32}$/)
assert.equal(message(last - 1), nonce)
const report = message(last)
if (report !== "'OMA.solution' does not depend on any axioms") {
  const match = /^'OMA\.solution' depends on axioms: \[([^\]]+)\]$/.exec(report)
  assert(match, report)
  for (const axiom of match[1].split(',')) {
    assert(['propext', 'Classical.choice', 'Quot.sound'].includes(axiom.trim()), axiom)
  }
}
console.log('Catalogue type confirmed by the kernel')
console.log(report)
