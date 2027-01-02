# Same 42-slot block: lightweight import and kernel timing

No extra base slot was run. The original exact source and original actual 89.769 s log remain in this folder. A supplementary standard Lean 4.33.1 replay replaced the initial heavy import with `import Init` and enabled profiling on `firstBlock` only. It gave EXIT0 in 13.530 s and 2.33 s kernel type checking for that declaration. The full run still does not scale directly to the complete billion (roughly 26 single-core days by a naive slot projection, not a full-box run).

Generate the exact profiled source and replay:

    python - <<'PY' | lean --stdin
    from pathlib import Path
    s = Path("CubicKernelBlockPrototype.lean").read_text(encoding="utf-8")
    s = s.replace("import Lean.Elab.Tactic.Grind", "import Init")
    s = s.replace("set_option maxHeartbeats 7500000 in\ntheorem firstBlock",
      "set_option profiler true in\nset_option profiler.threshold 30 in\nset_option maxHeartbeats 7500000 in\ntheorem firstBlock")
    print(s, end="")
    PY

The profiler's stderr was captured in the same stream as stdout; some lines interleave. Exact SHA-256: transformed source first and this actual profile log second.

```
fed0fb08099f94dbf13148f2594d5e975ab24a7c8ff42cd7f8852d710cd682de
1f8d95e292304a21f360a659bae9c07a0cd08bb7da0cd46a3eb87f69773c121b
```
