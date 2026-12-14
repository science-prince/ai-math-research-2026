#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
L=$(realpath "$(command -v "${LEAN:-lean}")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Base.lean Sieve.lean Prime619.lean Nine.lean Fast.lean Block.lean Part[0-9][0-9].lean Complete.lean Root.lean GapRoot.lean RepRoot.lean Examples.lean "$work/"
cd "$work"
export LEAN_PATH=.
"$L" --version
for f in Base Sieve Prime619 Nine Fast Block Part{00..10} Complete Root GapRoot RepRoot Examples; do
 printf '%s ' "$f"
 "$L" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$f.olean" "$f.lean" >"$f.log" || { cat "$f.log";exit 1; }
 if grep -Ei 'warning:|error:|sorryAx|native_decide|ofReduceBool' "$f.log"; then exit 2; fi
 echo PASS
 cat "$f.log"
done
for result in VerifiedTen.divisors3406 VerifiedTen.exact3406 Project19.fermatCriterion Project19.rootCriterion Demonstration.checked149; do
 grep -Fq "'$result' depends on axioms: [propext, Classical.choice, Quot.sound]" *.log
done
