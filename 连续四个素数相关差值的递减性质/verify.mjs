import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'

const read = name => readFileSync(name, 'utf8')
const digest = text => createHash('sha256').update(text).digest('hex')
const result = JSON.parse(read('verification/local-verdict.json'))
const info = JSON.parse(read('verification/input.json'))
const ns = 'OMA.R_oeis_a096380_R1.'
const moduleName = 'OMAStatements.S_oeis_a096380'
const src = read('reductions/oeis-a096380.R1.lean')
const names = [...src.matchAll(/^(?:lemma|theorem) (\w+)/gm)].map(m => ns + m[1])
const last = ns + 'main'
const aux = names.filter(n => n !== last)
const guard = '#oma_guard reduction ' + last + ' @OMA.S_oeis_a096380.main ' + ns + 'H1 ' + ns + 'H2'
const line = '\n'
assert.equal(result.root_solved_in_lean, false)
assert.equal(result.exit_code, 0)
assert.equal(result.parser, 'OK')
assert.equal(result.guard, guard)
assert.equal(digest(src), result.source_sha256)
assert.equal(digest(read('OMAStatements/S_oeis_a096380.lean')), result.statement_sha256)
assert.equal(src.split(line)[0], 'import ' + moduleName)
assert.equal(result.lint.type, 'reduction')
assert.equal(result.lint.theorem, last)
assert.deepEqual(names.slice().sort(), Object.keys(result.axioms).sort())
assert.match(info.nonce, /^OMA_AUDIT_[0-9a-f]{32}$/)

function prepare() {
  const prefix = src.indexOf(line) + 1
  const tool = read('.verification/oma_guard.lean').replace(/^import Lean\n/, '')
  const ax = name => '#print axioms _root_.' + name + line
  const audit = src.slice(0, prefix) + tool + line + line + src.slice(prefix) + line +
    aux.map(ax).join('') + guard + line + '#print "' + info.nonce + '"' + line + ax(last)
  assert.equal(audit.split(line).length - 1, info.line)
  assert.equal(digest(audit), info.audit)
  writeFileSync('Audit.lean', audit)
}

function check(replay) {
  const file = replay ? info.file : 'Audit.lean'
  const log = read(replay ? 'verification/messages.jsonl' : '.verification/messages.jsonl')
  const messages = log.trim().split(line).filter(Boolean).map(x => JSON.parse(x))
  assert.equal(digest(read('Audit.lean')), info.audit)
  for (const msg of messages) {
    assert.equal(msg.severity, 'information', msg.data)
    assert.equal(msg.fileName, file)
    assert.equal(msg.pos.column, 0)
  }
  const at = n => {
    const matches = messages.filter(msg => msg.pos.line === n)
    assert.equal(matches.length, 1)
    return matches[0].data.trim()
  }
  assert.equal(at(info.line - 2), 'OMA guard: ok')
  assert.equal(at(info.line - 1), info.nonce)
  function verifyAxioms(name, n) {
    const text = at(n)
    const prefix = "'" + name + "' depends on axioms: ["
    const empty = text === "'" + name + "' does not depend on any axioms"
    assert.ok(empty || (text.startsWith(prefix) && text.endsWith(']')), text)
    const list = empty ? [] : text.slice(prefix.length, -1).split(',').map(s => s.trim()).sort()
    assert.deepEqual(list, result.axioms[name])
    for (const ax of list) assert.ok(['propext','Classical.choice','Quot.sound'].includes(ax))
  }
  aux.forEach((name, i) => verifyAxioms(name, info.line - 2 - aux.length + i))
  verifyAxioms(last, info.line)
  console.log((replay ? 'Saved' : 'Fresh') + ' reduction guard and ' + names.length + ' axiom checks passed. H1 remains open.')
}

switch (process.argv[2]) {
  case 'prepare': prepare(); break
  case 'replay': check(true); break
  case 'check': check(false); break
  default: throw Error('Use prepare, replay, or check')
}
