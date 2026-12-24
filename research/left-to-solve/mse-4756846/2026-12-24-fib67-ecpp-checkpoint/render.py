#!/usr/bin/env python3
"""Render a single-file Lean checker for a supplied exact CM certificate."""
from pathlib import Path
import argparse
import json
from verify import load_rows, next_prime,point_mul

def render(core,path,term,exact):
    rows=load_rows(path)
    body=core.read_text().replace("\nend Fib67Check\n","\n")
    out=[body,"\nset_option maxRecDepth 300000\nset_option maxHeartbeats 4000000\n"]
    terminal=json.loads(term.read_text())
    names={2:"Nat.prime_two"}
    for _,key in sorted((int(s),s) for s in terminal):
        n=int(key)
        a,f=terminal[key]
        L=sorted((int(p),e) for p,e in f.items())
        Ls='['+', '.join(f"({p}, {e})" for p,e in L)+']'
        out.append(f"\nprivate theorem small_{n} : Nat.Prime {n} := by")
        out.append(f"  apply checkedLucas {n} {a} {Ls}")
        out.append("  · decide +kernel")
        out.append("  · intro x hx")
        out.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx")
        if len(L)>1:
            out.append("    rcases hx with " + " | ".join("h" for _ in L))
            for p,_ in L:
                out.append(f"    · rw [h]; exact {names[p]}")
        else:
            out.append(f"    rw [hx]; exact {names[L[0][0]]}")
        out.append("  · decide +kernel")
        out.append("  · intro x hx")
        out.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx")
        if len(L)>1:
            out.append("    rcases hx with " + " | ".join("h" for _ in L))
            for _ in L:
                out.append("    · rw [h]; decide +kernel")
        else:
            out.append("    rw [hx]; decide +kernel")
        names[n]=f"small_{n}"
    for i,spec in reversed(list(enumerate(rows))):
        n,t,s,a,P=spec
        q=next_prime(spec)
        a %= n
        P=tuple(v%n for v in P)
        x,y=P
        u,v=point_mul(s,P,a,n)
        out.append(f"\nprivate theorem row_{i} : Nat.Prime {n} := by")
        out.append(f"  refine checkPrime (N := {n}) (q := {q}) (s := {s})")
        out.append(f"    (a := {a}) (x := {x}) (y := {y}) (Q := ({u}, {v}))")
        out.append(f"    (by decide) {names[q]} (by decide +kernel) ?_ ?_ ?_")
        out.append("  · decide +kernel")
        out.append("  · decide +kernel")
        out.append("  · decide +kernel")
        names[n]=f"row_{i}"
    if exact:
        out.append("\ntheorem exactQuotient : Nat.Prime "
                   "((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) := by")
        out.append(f"  suffices ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) = {rows[0][0]} by rw [this]; exact row_0")
        out.append("  rw [← Nat.fastFib_eq, ← Nat.fastFib_eq]")
        out.append("  decide +kernel")
        out.append("#print axioms exactQuotient")
    else:
        out.append("#print axioms row_0")
    out.append("\nend Fib67Check\n")
    return "\n".join(out)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument("core",type=Path)
    a.add_argument("path",type=Path)
    a.add_argument("terminal",type=Path)
    a.add_argument("--exact",action="store_true")
    args=a.parse_args()
    print(render(args.core,args.path,args.terminal,args.exact),end="")
