#!/usr/bin/env python3
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
seen=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",s)
none=s.count("does not depend on any axioms")
allowed={"propext","Classical.choice","Quot.sound"}
extra={a.strip() for hit in seen for a in hit.split(",") if a.strip()}-allowed
print(f"AXIOM_AUDITS={len(seen)+none} EXTRA_AXIOMS={sorted(extra)}")
if not (seen or none) or extra or "sorryAx" in s or re.search(r"\berror(\(|:)",s):
    sys.exit(2)
