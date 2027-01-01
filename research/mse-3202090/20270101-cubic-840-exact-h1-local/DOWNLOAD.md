# Exact H1 local proof evidence

This is the complete local pinned Lean proof of the exact leaf, not official stock acceptance. The 16 ordered binary fragments carry 981 source, log, data and replay files. In this directory:

```sh
cat evidence-840.tar.gz.part-* > evidence-840.tar.gz
printf '%s  %s\n' d1cfde22aee9a2c07fdc206d0641f0ea1b7e5cbadcae68552b7fdf305501a584 evidence-840.tar.gz | sha256sum -c -
tar -xzf evidence-840.tar.gz
```

The human-readable type and its independently checked receipt are also available directly here, alongside the full source-digest manifest. See the earlier immutable prerequisites and the replay guide before recompiling.
