#!/usr/bin/env python3
"""Read-only independent audit for the accepted modular Lean replay."""
import argparse,hashlib,json,re
from pathlib import Path

def digest(b): return hashlib.sha256(b).hexdigest()
def load(p): return json.loads(p.read_text(encoding="utf-8"))
def verify(prefix,continuation,status,work,logs):
    modules=load(prefix)["modules"]+load(continuation)["modules"]
    rows=load(status)
    assert len(modules)==len(rows)==49
    assert [x["module"] for x in modules]==[x["module"] for x in rows]
    assert len(set(x["module"] for x in modules))==49
    ax=set(); verified=[]
    for m,r in zip(modules,rows,strict=True):
        n=m["module"]
        lean=(work/"src"/(n+".lean")).read_bytes()
        obj=(work/"compiled"/(n+".olean")).read_bytes()
        log=(logs/(n+".actual.log")).read_bytes()
        named=re.findall(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+([^\s]+)[ \t]*$",lean.decode())
        audits=re.findall(r"(?m)^'([^\r\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms[.]?)[ \t]*$",log.decode())
        names=[n for n,l in audits]
        assert r["exit"]==0 and r["accepted"] and not r["timed_out"]
        assert digest(lean)==m["sha256"] and digest(log)==r["raw_sha256"]
        assert len(log)==r["raw_bytes"] and len(obj)==r["olean_bytes"]>0
        assert named and len(named)==len(audits)==m["count"]==r["audit_lines"]
        assert r["audit_names"]==names and len(set(names))==len(names) and set(m["expected_names"])<=set(names)
        assert all(u==v or v.endswith("."+u) for u,v in zip(named,names,strict=True))
        assert "sorryAx" not in log.decode() and not re.search(r"\berror:",log.decode())
        for _,a in audits: ax.update(x.strip() for x in a.split(",") if x.strip())
        verified.append(dict(module=n,source_sha256=digest(lean),log_sha256=digest(log),olean_sha256=digest(obj),
                       olean_bytes=len(obj),audits=len(audits),exit=r["exit"],nanoseconds=r["nanoseconds"],
                       local_override=m.get("local_override")))
    assert sum(x["audits"] for x in verified)==768
    assert [x["audit_lines"] for x in rows[:22]] and sum(x["audit_lines"] for x in rows[:22])==634
    assert ax<=set(["propext","Classical.choice","Quot.sound"])
    target="Cubic590FullAnalytic.q_upper_even_590"
    assert rows[-1]["audit_names"]==[target]
    assert [r["module"] for r in verified if r["local_override"]]==["Cubic590Growth","Cubic590GeometryBudget"]
    return dict(status="ACCEPTED",lean_version="4.33.1",lean_commit="819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
                fc_commit="9097e2f90e66d2f6244209cb1c07f7120d17ec53",mathlib_commit="0df444a360eaa60ab8c11dca51a86af692955474",
                modules=49,standard_audits=768,axioms=sorted(ax),target=target,strict_q_upper=205379000,
                old_strict_q_upper=268336125,grid_lanes=8557458,old_grid_lanes=11180671,finite_coverage_changed_by_this_replay=False,
                ci_triggered=False,colab_used=False,official_submitted=False,records=verified)
def main():
    a=argparse.ArgumentParser()
    for name in ("prefix","continuation","status","work","logs"): a.add_argument("--"+name,type=Path,required=True)
    args=a.parse_args()
    print(json.dumps(verify(args.prefix,args.continuation,args.status,args.work,args.logs),indent=2))
if __name__=="__main__": main()
