"""Emit the exact, SHA-checked Lean input, not a stock-ready submission."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

mode = sys.argv[1] if len(sys.argv) == 2 else "instrumented"
expected = {
    "original": (261288, "2b5c448db56ab67d49dfb37d64416f59bcee500b5ba62e4777b8395ba5d0b984"),
    "instrumented": (261966, "21355955cbd73cbf6cdbc8d0468e40cb22efa022e53962f4d58f7e662c51002a"),
}
root = Path(__file__).resolve().parent
d = json.loads(subprocess.check_output(["node", str(root / "generate.js")]))
template = (root / (mode + ".template.lean.txt")).read_text(encoding="utf-8")
b = (template.replace("@@TABLE@@", d["lean"])
             .replace("@@NARROW@@", d["samples"][0][0][2])
             .replace("@@WIDE@@", d["samples"][1][1][2])).encode("utf-8")
assert (len(b), hashlib.sha256(b).hexdigest()) == expected[mode]
sys.stdout.buffer.write(b)
