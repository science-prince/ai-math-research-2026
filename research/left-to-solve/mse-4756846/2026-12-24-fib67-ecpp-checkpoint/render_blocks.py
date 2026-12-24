#!/usr/bin/env python3
"""Render independently generated ECPP checkpoints as individually checked Lean arithmetic blocks."""
from __future__ import annotations
from pathlib import Path
from argparse import ArgumentParser
import json
from verify import load_rows,next_prime,check_terminal,target

def load_trace(path,rows):
    lines=iter(path.read_text().splitlines())
    data=[]
    for row in rows:
        n,t,s,a,_=row
        q=next_prime(row)
        assert next(lines).split()==["ROW",str(n),str(q)]
        pair=[]
        for k in s,q:
            blocks=[]
            for _ in range(int(next(lines))):
                tok=next(lines).split()
                assert len(tok)==2 or len(tok)==4
                bits=tok[0]
                assert bits and set(bits)<=set("01")
                value=None if tok[1:] == ["none"] else tuple(map(int,tok[1:]))
                if value is not None:
                    assert len(value)==3 and all(0<=v<n for v in value)
                blocks.append((bits,value))
            assert "".join(b for b,_ in blocks)==bin(k)[2:]
            pair.append(blocks)
        assert next(lines)=="ENDROW"
        assert pair[0][-1][1] is not None and pair[1][-1][1] is None
        data.append(pair)
    assert next(lines,None) is None
    return data

def render(core,tmpl,rows,data,terminal,exact):
    tail=next_prime(rows[-1])
    assert tail.bit_length()<=64
    check_terminal(tail,terminal)
    names={2:"Nat.prime_two"}
    print("import Mathlib.Data.Nat.Fib.Basic")
    base=core.read_text().removesuffix("end Fib67Check\n")
    block=tmpl.read_text().split("private def bitSuffix",1)[1].split("private theorem testSC0",1)[0]
    print(base + "private def bitSuffix" + block)
    print("set_option maxRecDepth 60000\nset_option maxHeartbeats 2500000")
    for _,key in sorted((int(s),s) for s in terminal):
        n=int(key)
        a,F=terminal[key]
        fs=sorted((int(p),e) for p,e in F.items())
        fsText='['+', '.join(f"({p}, {e})" for p,e in fs)+']'
        print(f"\nprivate theorem small_{n} : Nat.Prime {n} := by")
        print(f"  apply checkedLucas {n} {a} {fsText}")
        print("  · decide +kernel")
        for thm in ("prime","power"):
            print("  · intro x hx")
            print("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx")
            if len(fs)>1:
                print("    rcases hx with "+" | ".join("h" for _ in fs))
            for p,_ in fs:
                action = "exact "+names[p] if thm=="prime" else "decide +kernel"
                print("    "+("· rw [h]; " if len(fs)>1 else "rw [hx]; ")+action)
            if thm=="prime":
                print("  · decide +kernel")
        names[n]=f"small_{n}"
    for i,row in reversed(list(enumerate(rows))):
        n,t,s,a,(x,y)=row
        q=next_prime(row)
        assert q==(rows[i+1][0] if i+1<len(rows) else tail)
        a,x,y=a%n,x%n,y%n
        print(f"""
private abbrev n{i} : Nat := {n}
private abbrev a{i} : ZMod n{i} := {a}
private abbrev x{i} : ZMod n{i} := {x}
private abbrev y{i} : ZMod n{i} := {y}
private abbrev start{i} : JF (ZMod n{i}) := some ⟨x{i},y{i},1⟩""")
        parent=f"start{i}"
        predecessorNames=[]
        for part,blocks in enumerate(data[i]):
            prefix=0
            prev="(by rfl)"
            prevP="none"
            for j,(bits,p) in enumerate(blocks):
                T=f"state_{i}_{part}_{j}"
                if p is None:
                    ps="none"
                else:
                    ps="some ⟨"+", ".join(map(str,p))+"⟩"
                print(f"\nprivate abbrev {T} : JF (ZMod n{i}) := {ps}")
                nxt=(prefix<<len(bits))+int(bits,2)
                bs="["+", ".join("true" if k=="1" else "false" for k in bits)+"]"
                H=f"calc_{i}_{part}_{j}"
                S=f"prefix_{i}_{part}_{j}"
                print(f"""
private theorem {H} :
    jBlock a{i} {parent} {prevP} {bs} = some {T} := by
  decide +kernel
private theorem {S} :
    jMul a{i} {parent} {nxt} = some {T} := by
  exact jMul_of_block a{i} {parent} {bs} {prefix} {prev} {H}""")
                prev,prevP,prefix=S,T,nxt
            assert prefix==(q if part else s)
            if not part:
                # A finite value is required; exhibit its raw triple as a named definition.
                assert blocks[-1][1] is not None
                print(f"private abbrev rawQ{i} : JT (ZMod n{i}) := ⟨"+
                      ", ".join(map(str,blocks[-1][1]))+"⟩")
                parent=prevP
            predecessorNames.append(prev)
        print(f"""
private theorem row_{i} : (n{i}).Prime := by
  exact checkPrimeJ (s := {s}) (a := a{i}) (x := x{i}) (y := y{i}) (Q := rawQ{i})
    (by decide) {names[q]} (by decide +kernel) (by decide +kernel) {predecessorNames[0]} {predecessorNames[1]}""")
        names[n]=f"row_{i}"
    if exact:
        assert rows[0][0]==target()
        print("""
theorem targetPrime :
    ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)).Prime := by
  suffices ((Nat.fib 219 ^ 67 + Nat.fib 220 ^ 67) / (Nat.fib 219 + Nat.fib 220)) = n0 by
    rw [this]
    exact row_0
  rw [Nat.fib_eq_fastFib]
  decide +kernel
#print axioms targetPrime""")
    else:
        print("#print axioms row_0")
    print("end Fib67Check")

if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("cert",type=Path)
    a.add_argument("trace",type=Path)
    a.add_argument("terminal",type=Path)
    a.add_argument("--core",default=Path("ProjectiveCore.lean"),type=Path)
    a.add_argument("--template",default=Path("BlockSmoke.lean"),type=Path)
    a.add_argument("--exact",action="store_true")
    x=a.parse_args()
    rows=load_rows(x.cert)
    data=load_trace(x.trace,rows)
    term=json.loads(x.terminal.read_text())
    render(x.core,x.template,rows,data,term,x.exact)
