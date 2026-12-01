BEGIN {
  expected["Erdos137.NearOrigin.prime_multiplicity_one"] = 1
  expected["Erdos137.NearOrigin.not_powerful"] = 1
  expected["Erdos137.NearOrigin.offset_gt_length"] = 1
  expected["Erdos137.NearOrigin.problem_iff_far_from_origin"] = 1
}
/depends on axioms:/ {
  name = $1
  gsub(/\047/, "", name)
  if (!(name in expected)) { bad = 1; print "Unexpected theorem: " name }
  seen[name]++
  rest = $0
  sub(/^.*\[/, "", rest)
  sub(/\].*$/, "", rest)
  gsub(/ /, "", rest)
  n = split(rest, ax, ",")
  for (i = 1; i <= n; i++) {
    if (ax[i] != "propext" && ax[i] != "Classical.choice" && ax[i] != "Quot.sound") {
      bad = 1
      print "Unexpected axiom: " ax[i]
    }
  }
}
END {
  for (name in expected) {
    if (seen[name] != 1) { bad = 1; print "Missing or duplicate axiom audit: " name }
  }
  if (bad) exit 1
  print "All four declarations use only the three allowed axioms."
}
