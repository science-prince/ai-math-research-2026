"""Sequential kernel builds, matching the checked local -o-only invocation.

Lake supplies the pinned dependency graph and LEAN_PATH. Proof modules do not
need generated C or editor metadata to check their terms or audit their axioms.
"""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    target = ".lake/packages/formal_conjectures/FormalConjectures/ErdosProblems/151.lean"
    subprocess.run(["lake", "build", target], cwd=ROOT, check=True)
    core = json.loads((ROOT / "verification/bundle-inputs.json").read_text())
    sources = [entry["source"] for entry in core["sources"]] + ["CoreResults.lean"]
    additional_path = ROOT / "verification/additional-theorems.json"
    if additional_path.exists():
        additional = json.loads(additional_path.read_text())
        sources.extend(entry["source"] for entry in additional["sources"]
                       if entry["source"] != "scout-local/CatalogueCertificate.lean")
    catalogue_path = ROOT / "scout-local/lean-certificate-manifest.json"
    if catalogue_path.exists():
        catalogue = json.loads(catalogue_path.read_text())
        sources.extend("scout-local/" + entry["source"]
                       for entry in catalogue["modules_in_dependency_order"])
    output = ROOT / ".lake/build/lib/lean"
    output.mkdir(parents=True, exist_ok=True)
    assert len(sources) == len(set(sources))
    for source in sources:
        path = ROOT / source
        print(f"Kernel checking {source}", flush=True)
        subprocess.run([
            "lake", "env", "lean", "-j", "1", "-M", "7000",
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "--root=" + str(path.parent), "-o", str(output / (path.stem + ".olean")),
            str(path),
        ], cwd=ROOT, check=True)
    print(f"Checked {len(sources)} proof modules sequentially.", flush=True)


if __name__ == "__main__":
    main()
