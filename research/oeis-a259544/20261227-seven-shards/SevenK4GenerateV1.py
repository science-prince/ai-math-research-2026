"""Generate Lean 4.33.1 strict A259544 seven-point certificate source.

Use stdout only. A shard with --d N --lo P --hi Q needs SevenCoreV1.olean;
omit --d for one complete standalone source (pass --core FILE) or an import
segment (append to the compiled core). A shard is not the whole cover.
"""
import argparse
from pathlib import Path

def rows(d, lo, hi):
    out=[]
    for b in range(lo, hi+1):
        out.append(f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 35000000 in
theorem row_{d}_{b} : bandGraph {d} {b} = true := by decide +kernel
""")
    return "".join(out)

def batch(d):
    ns=list(range(1,d-1))
    terms=", ".join(f"row_{d}_{b}" for b in ns)
    return f"""
theorem whole_{d} : batch {d} = true := by
  change (List.range' 1 {d-2}).all (bandGraph {d}) = true
  rw [show List.range' 1 {d-2} = {ns} from rfl]
  simp only [List.all_cons, {terms}, Bool.true_and, List.all_nil]
"""

def complete():
    ds=list(range(3,32))
    return f"""
theorem everyBatch : (List.range' 3 29).all batch = true := by
  rw [show List.range' 3 29 = {ds} from rfl]
  simp only [List.all_cons, {", ".join(f"whole_{d}" for d in ds)}, Bool.true_and, List.all_nil]

theorem allRows (d : Nat) (lo : 3 ≤ d) (hi : d ≤ 31) : batch d = true :=
  List.all_eq_true.mp everyBatch d (List.mem_range'.mpr ⟨d-3, by omega, by omega⟩)

theorem noSevenLow {{s : List Nat}} {{m : Nat}}
    (hs : s.length = 7) (hord : s.Pairwise (· < ·)) (good : Good s)
    (bounds : ∀ x ∈ s, 0 < x ∧ x ≤ m) : 64 ≤ m :=
  lower_of_cover allRows hs hord good bounds
"""

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--core", type=Path, help="inline named core instead of importing SevenCoreV1")
    p.add_argument("--d", type=int, choices=range(3,32))
    p.add_argument("--lo", type=int)
    p.add_argument("--hi", type=int)
    q=p.parse_args()
    print(q.core.read_text() if q.core else "import SevenCoreV1")
    print("namespace A259544SevenK4V1")
    if q.d:
        lo=q.lo or 1; hi=q.hi or (q.d-2)
        if not 1<=lo<=hi<=q.d-2:
            p.error("misspecified first-gap range")
        print(rows(q.d,lo,hi))
        if lo==1 and hi==q.d-2:
            print(batch(q.d))
            print(f"#print axioms whole_{q.d}")
        else:
            for b in range(lo,hi+1):
                print(f"#print axioms row_{q.d}_{b}")
    else:
        if q.lo or q.hi: p.error("--lo and --hi require --d")
        for d in range(3,32):
            print(rows(d,1,d-2))
            print(batch(d))
        print(complete())
        print("#print axioms allRows")
        print("#print axioms noSevenLow")
    print("end A259544SevenK4V1")
