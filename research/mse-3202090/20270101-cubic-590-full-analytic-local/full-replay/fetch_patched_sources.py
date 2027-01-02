#!/usr/bin/env python3
"""Fetch fixed public sources and install the two exact accepted local variants."""
import runpy
from pathlib import Path

d=Path(__file__).resolve().parent
ns=runpy.run_path(str(d/"continue.py"))
p,after=ns["load"]()
v=ns["v"]
for m in after["modules"]:
    if m.get("local_override"):
        data=(d.parent/"accepted"/m["local_override"]).read_bytes()
        v.exact_source(m,data)
        (d/"work"/"src"/(m["module"]+".lean")).write_bytes(data)
        print(f"OVERRIDE {m['module']} {m['sha256']}")
    else:
        v.get_source(m,d/"work"/"src")
