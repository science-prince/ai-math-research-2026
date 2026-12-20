#!/usr/bin/env python3
"""Deterministic exact-rational rank-block certificates. Lean checks generated certificates independently."""
from __future__ import annotations
import argparse
import math
from pathlib import Path

BASE = Path(__file__).resolve().parent
FIRST, LAST, CHUNK = 40, 299, 10

def slope(s: int) -> int:
    return 1443 + (1559 + s) // s

def anchors(s: int) -> list[tuple[int,int | None,int]]:
    """Return (first rank, last rank or None, anchor n), excluding arbitrary-rank verification."""
    value, l = slope(s), 2
    ys = []
    for _ in range(100):
        y = value * s * l // 1000 - 1
        assert y >= l + s, (s,l,y)
        A, B = math.comb(y, s), math.comb(y-l, s)
        gap = (s+1)*A-(2*s+1)*B
        if gap <= 0:
            return ys + [(l,None,y)]
        u = s*B//gap
        assert u >= l, (s,l,u,y)
        assert u*(s+1)*A <= ((2*s+1)*u+s)*B
        assert (u+1)*(s+1)*A > ((2*s+1)*(u+1)+s)*B
        ys.append((l,u,y))
        l = u+1
    raise ValueError(f"Certificate chain did not terminate for {s}")

def row(s: int, data: list[tuple[int,int | None,int]]) -> str:
    words = [f"theorem cert{s} : Chain {s} 2 :="]
    for j,(l,u,y) in enumerate(data, start=1):
        if u is None:
            words.append("  "*j + ("(" if j != 1 else "") + f"@Chain.last {s} {l} (by decide) (by unfold infiniteCheck; decide)" + ")"*(j-1))
        else:
            opening = "(" if j!=1 else ""
            words.append("  "*j + f"{opening}@Chain.more {s} {l} {u} (by decide) (by decide) (by unfold finiteCheck; decide)")
    return "\n".join(words)+"\n"

def chunk(first: int, last: int, data: dict[int,list[tuple[int,int | None,int]]]) -> str:
    out = ["import RatioCore", "", "namespace E1020",
           "set_option maxRecDepth 12000", "set_option maxHeartbeats 0",
           ""]
    for s in range(first,last+1):
        out.append(row(s,data[s]))
    out.append(f"theorem chain{first}_{last} (s : Nat) (ha : {first} ≤ s) (hb : s ≤ {last}) : Chain s 2 := by")
    choices = " ∨ ".join(f"s = {s}" for s in range(first,last+1))
    names = " | ".join("h" for s in range(first,last+1))
    out.append(f"  rcases (show {choices} by omega) with {names}")
    for s in range(first,last+1):
        out.append(f"  · exact h.symm ▸ cert{s}")
    out.append("")
    out.append("end E1020")
    return "\n".join(out)+"\n"

def aggregate() -> str:
    starts = range(FIRST,LAST+1,CHUNK)
    out = [f"import Anchors{s}" for s in starts]
    out += ["", "namespace E1020", "", "theorem chainAll (s : Nat) (hs : 40 ≤ s) (hs' : s ≤ 299) : Chain s 2 := by"]
    for s in starts:
        e=min(s+CHUNK-1,LAST)
        if e<LAST:
            out += [f"  by_cases h{s} : s ≤ {e}",
                    f"  · exact chain{s}_{e} s (by omega) h{s}"]
        else:
            out += [f"  exact chain{s}_{e} s (by omega) hs'"]
    out += ["",
           "theorem ratio_all {s p y : Nat} (hs : 40 ≤ s) (hs' : s ≤ 299) (hp : 2 ≤ p)",
           "    (hy : p+s ≤ y) (hscale : slope s * s * p ≤ 1000 * (y+1)) :",
           "    p*(s+1)*falling y s ≤ cap p s * falling (y-p) s :=",
           "  (chainAll s hs hs').ratio hp hp hy hscale", "",
           "#print axioms ratio_all", "",
           "end E1020"]
    return "\n".join(out)+"\n"

def main() -> None:
    p=argparse.ArgumentParser()
    p.add_argument("--verify",action="store_true",help="compare generated files with saved versions")
    args=p.parse_args()
    dat = {s:anchors(s) for s in range(FIRST,LAST+1)}
    files = {f"Anchors{s}.lean":chunk(s,min(s+CHUNK-1,LAST),dat) for s in range(FIRST,LAST+1,CHUNK)}
    files["RatioAll.lean"]=aggregate()
    for name, content in files.items():
        out=BASE/"certificate"/name
        if args.verify:
            assert out.read_text()==content, name
        else:
            out.parent.mkdir(parents=True,exist_ok=True)
            out.write_text(content)
    print(f"{len(dat)} s values; {sum(map(len,dat.values()))} exact blocks, including {len(dat)} infinite tails")
    print("tail starts min, max:",min(row[-1][0] for row in dat.values()),max(row[-1][0] for row in dat.values()))
    print("slope min, max:",min(map(slope,dat)),max(map(slope,dat)))
    for s in (40,60,99,199,299):
        print(s,slope(s), [(l,u) for l,u,_ in dat[s]])

if __name__ == "__main__":
    main()
