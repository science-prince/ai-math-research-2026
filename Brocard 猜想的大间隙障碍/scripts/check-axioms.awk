# Usage: awk [-v require_all=0] [-v allow_metadata=1] -f this-file expected.txt log
function fail(message) {
  print "Axiom audit failed: " message > "/dev/stderr"
  failed = 1
  exit 1
}
function trim(value) {
  sub(/^[[:space:]]+/, "", value)
  sub(/[[:space:]]+$/, "", value)
  return value
}
function check_record(record, name, body, parts, count, i, close_at) {
  name = record
  sub(/^'/, "", name)
  sub(/'.*$/, "", name)
  if (!(name in expected)) fail("unexpected declaration " name)
  if (seen[name]++) fail("duplicate declaration " name)
  if (record ~ /' does not depend on any axioms$/) { checked++; return }
  body = record
  sub(/^'[^']+' depends on axioms: \[/, "", body)
  close_at = index(body, "]")
  if (!close_at || trim(substr(body, close_at + 1)) != "")
    fail("malformed axiom list for " name)
  body = trim(substr(body, 1, close_at - 1))
  if (body == "") fail("empty axiom list for " name)
  count = split(body, parts, /,[[:space:]]*/)
  for (i = 1; i <= count; i++) {
    parts[i] = trim(parts[i])
    if (!(parts[i] in allowed)) fail("unapproved axiom " parts[i] " in " name)
  }
  checked++
}
BEGIN {
  if (require_all == "") require_all = 1
  allowed["propext"] = allowed["Classical.choice"] = allowed["Quot.sound"] = 1
}
FILENAME == ARGV[1] {
  sub(/\r$/, "")
  if ($0 !~ /^BrocardStrengthening\.[A-Za-z0-9_]+$/)
    fail("invalid expected declaration")
  if (expected[$0]++) fail("duplicate expected declaration " $0)
  expected_count++
  next
}
{
  sub(/^\357\273\277/, "")
  sub(/\r$/, "")
  line = trim($0)
  if (open_record) {
    record = record " " line
    if (index(line, "]")) { check_record(record); open_record = 0 }
    next
  }
  if (line == "") next
  if (line ~ /^'[^']+' does not depend on any axioms$/) {
    check_record(line)
    next
  }
  if (line ~ /^'[^']+' depends on axioms: \[/) {
    if (index(line, "]")) check_record(line)
    else { record = line; open_record = 1 }
    next
  }
  if (allow_metadata &&
      (line ~ /^Lean 4\.33\.1;/ || line ~ /^(Started|Finished): / ||
       line == "Exit code: 0" || line ~ /^Checking (NthPrimeBridge|IndexedCharging)$/)) next
  fail("unexpected output: " line)
}
END {
  if (failed) exit 1
  if (!expected_count) fail("empty expected-declaration list")
  if (open_record) fail("truncated axiom report")
  if (!checked) fail("no axiom records")
  if (require_all)
    for (name in expected)
      if (!(name in seen)) fail("missing declaration " name)
  print "Allowed-axiom audit passed: " checked " declaration(s)."
}
