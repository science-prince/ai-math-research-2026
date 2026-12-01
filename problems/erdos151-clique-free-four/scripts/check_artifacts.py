"""Verify published core hashes, deterministic bundle, and axiom receipts."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    manifest = json.loads((ROOT / "verification/bundle-inputs.json").read_text())
    assert len(manifest["sources"]) == 7
    assert sha(ROOT / manifest["bundle"]) == manifest["bundle_sha256"]
    for entry in manifest["sources"]:
        assert sha(ROOT / entry["source"]) == entry["sha256"], entry["source"]
    chunks = [
        "import FormalConjectures.ErdosProblems.«151»\nimport Mathlib\n",
        "/-! Deterministic verification bundle of the eight local result files.\n"
        "This file contains partial results only; the universal conjecture is not asserted.\n"
        "See verification/bundle-inputs.json for the exact source hashes. -/\n",
    ]
    for entry in manifest["sources"]:
        body = (ROOT / entry["source"]).read_bytes().decode("utf-8")
        chunks.extend([
            f"\n/- Source: {entry['source']} -/\nsection\n",
            re.sub(r"(?m)^import [^\r\n]*\r?\n", "", body),
            "\nend\n",
        ])
    assert "\n".join(chunks).encode("utf-8") == (ROOT / manifest["bundle"]).read_bytes()
    names = json.loads((ROOT / "verification/audited-theorems.json").read_text())
    assert len(names) == len(set(names)) == 23
    receipt = json.loads((ROOT / "verification/local-core-check.json").read_text())
    assert receipt["verified"] is True
    assert receipt["source_sha256"] == manifest["bundle_sha256"]
    assert receipt["audited_theorems"] == names
    assert set(receipt["axioms"]) == set(names)
    for name in names:
        assert set(receipt["axioms"][name]) <= ALLOWED, name
    print("Core source hashes and 23 local axiom receipts verified.")
    finite_path = ROOT / "verification/finite-inputs.json"
    if finite_path.exists():
        finite = json.loads(finite_path.read_text())
        for entry in finite["files"]:
            assert sha(ROOT / entry["source"]) == entry["sha256"], entry["source"]
        print(f"Finite research input hashes verified: {len(finite['files'])} files.")
    additional_path = ROOT / "verification/additional-theorems.json"
    if additional_path.exists():
        additional = json.loads(additional_path.read_text())
        for entry in additional["sources"]:
            assert sha(ROOT / entry["source"]) == entry["sha256"], entry["source"]
            if "local_source" in entry:
                original = (ROOT / entry["local_source"]).read_bytes()
                assert hashlib.sha256(original).hexdigest() == entry["local_sha256"]
                before, after = entry["replace_from"].encode(), entry["replace_to"].encode()
                assert original.startswith(before)
                assert after + original[len(before):] == (ROOT / entry["source"]).read_bytes()
        for path in additional.get("local_receipts", []):
            local = json.loads((ROOT / path).read_text())
            assert local["verified"] and local["axiom_audit_verified"]
            assert sha(ROOT / local["source"]) == local["source_sha256"]
            for name in local["audited_theorems"]:
                assert name in additional["theorems"]
                assert set(local["axioms"][name]) <= ALLOWED
        names = names + additional["theorems"]
        assert len(names) == len(set(names))
        print(f"Additional published sources verified; {len(names)} total audit targets.")
    if args.axioms:
        log = args.axioms.read_text(encoding="utf-8")
        results = {}
        for name in names:
            matches = re.findall(
                rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", log
            )
            if matches:
                assert len(matches) == 1, name
                axioms = [part.strip() for part in matches[0].split(",") if part.strip()]
            else:
                assert f"'{name}' does not depend on any axioms" in log, name
                axioms = []
            assert set(axioms) <= ALLOWED, (name, axioms)
            results[name] = axioms
        output = ROOT / "verification/ci-axioms.json"
        output.write_text(json.dumps({"verified": True, "axioms": results}, indent=2) + "\n")
        print(f"Fresh Lean audit verified: {len(names)} theorems; only the three allowed axioms.")


if __name__ == "__main__":
    main()
