#!/usr/bin/env python3
"""Check Cover 49 with Lean's kernel in independent bounded-memory shards."""
from pathlib import Path
from subprocess import run, PIPE
import argparse, json, sys

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    p.add_argument("--chunk-group", type=int, default=14)
    p.add_argument("--embedded", action="store_true", help=argparse.SUPPRESS)
    args = p.parse_args()
    assert 1 <= args.chunk_group <= 18
    if args.embedded:
        incoming = json.loads(sys.stdin.read())
        src, table = incoming["Cover49.lean"], json.loads(incoming["Table.json"])
    else:
        here = Path(__file__).resolve().parent
        src = (here/"Cover49.lean").read_text(encoding="utf-8")
        table = json.loads((here/"Table.json").read_text(encoding="utf-8"))
    lean = [args.lean, "--threads=1", "--trust=0", "--stdin"]
    size = 12
    chunks = []
    for t,h,runs in table:
        pos = 0
        for length,b in runs:
            for d in range(0, length, size):
                chunks.append((t,h,pos+d,min(size,length-d),49 if b<0 else b))
            pos += length
    assert len(chunks)==306 and sum(t[3] for t in chunks)==2763

    def check(lean_source):
        r = run(lean, input=lean_source, encoding="utf-8", stdout=PIPE, stderr=PIPE)
        if r.returncode != 0:
            print(r.stdout, end="", flush=True)
            print(r.stderr, file=sys.stderr, end="", flush=True)
            raise SystemExit(r.returncode)
        for line in r.stdout.splitlines():
            if not (line.startswith("'Cover49.") and "axioms" in line):
                raise RuntimeError(line)
            for field in line.partition("[")[2].partition("]")[0].split(","):
                assert field.strip() in {"","propext","Classical.choice","Quot.sound"}, line
        return r.stdout

    concrete = ",\n  ".join(map(str,chunks))
    layout = f"""\nnamespace Cover49
theorem manifest_layout : manifest = [
  {concrete}
] := by decide +kernel
#print axioms manifest_layout
end Cover49\n"""
    print(check(src+layout), end="", flush=True)
    proof_program = src[:src.index("#print axioms")]
    for start in range(0,len(chunks),args.chunk_group):
        group = chunks[start:start+args.chunk_group]
        declarations = "\n".join(
            f"theorem kernel_{start+i} : chunkCheck {item} = true := by decide +kernel\n"
            f"#print axioms kernel_{start+i}"
            for i,item in enumerate(group))
        kernel_log = check(proof_program+declarations+"\nend Cover49\n")
        assert len(kernel_log.splitlines())==len(group)
        print(f"kernel checked chunks {start+1} to {start+len(group)}", flush=True)
    print(f"LEAN KERNEL VERIFIED: {len(chunks)} chunks; 2763 profiles; only allowed axioms.", flush=True)

if __name__ == "__main__":
    main()
