"""Verify the unchanged original import and exact root under the shared mutex."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
from datetime import datetime, timezone

assert Path(sys.executable).resolve() == Path("D:/Anaconda3/envs/selfcontrol/python.exe").resolve()
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
CASE = Path(__file__).resolve().parent
BATCH = CASE.parent.parent
FC = BATCH / "_manager/fc"
RUNNER = BATCH / "_manager/lean_runner.py"
BUILD = CASE / ".build"
OUT = CASE / "verification"
parser = argparse.ArgumentParser()
parser.add_argument("--prototype", action="store_true")
args = parser.parse_args()
payload = (CASE / "Proof.lean").read_bytes()
sha = hashlib.sha256(payload).hexdigest()
paths = [BUILD, BATCH / "_manager2/util-overlay", FC / ".lake/build/lib/lean"]
paths += [p / ".lake/build/lib/lean" for p in Path("D:/LeanShared/lefttosolve-v4.33.1/packages").iterdir() if p.is_dir()]
env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, paths)), "PYTHONUTF8": "1"}
pins = json.loads((CASE / "snapshot/pins.json").read_text())
assert subprocess.check_output(["git", "-C", str(FC), "rev-parse", "HEAD"]).decode().strip() == pins["fc_commit"]

def run(label, leanargs, root=CASE):
    cmd = [sys.executable,"-B",str(RUNNER),"--lean","--cwd",str(root),"--log",str(OUT / (label+".log")),"--timeout","500","--wait-timeout","5400","--dedupe-key","admin5-0014:"+label+":"+sha,"--","-j","1","-M","12000",*leanargs]
    cp = subprocess.run(cmd, env=env)
    if cp.returncode:
        log = OUT / (label+".log")
        if log.exists(): print(log.read_text(encoding="utf-8",errors="replace")[-14000:])
        sys.exit(cp.returncode)

deps = [("FormalConjectures.ErdosProblems.23",FC / "FormalConjectures/ErdosProblems/23.lean",FC),
        ("OMAReductions.R_Erdos23_erdos_23_variants_n5_R3",CASE / "OMAReductions/R_Erdos23_erdos_23_variants_n5_R3.lean",CASE)]
if args.prototype:
    proto = payload.decode().replace("import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3","import Mathlib")
    proto = proto[:proto.index("theorem OMA.solution")]
    (CASE / "Prototype.lean").write_text(proto, encoding="utf-8")
    run("prototype-"+sha[:10],["Prototype.lean"])
    print("Prototype passed "+sha)
    sys.exit(0)
assert not re.search(r"\b(sorry|sorryAx|axiom|native_decide)\b",payload.decode())
assert payload.decode().splitlines()[0] == "import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3"
for mod, source, root in deps:
    obj = BUILD / (mod.replace(".","/")+".olean")
    stamp = obj.with_suffix(".sha256")
    source_sha = hashlib.sha256(source.read_bytes()).hexdigest()
    obj.parent.mkdir(parents=True,exist_ok=True)
    if not obj.exists() or not stamp.exists() or stamp.read_text().strip() != source_sha:
        run("import-"+mod.split(".")[-1],["--root="+str(root),"-o",str(obj),str(source)],root)
        stamp.write_text(source_sha)
guard = "\nexample : _root_.OMA.R_Erdos23_erdos_23_variants_n5_R3.H1 := _root_.OMA.solution\n#print axioms OMA.solution\n#print axioms Pentagonal.sound\n#print axioms Pentagonal.cert\n"
(CASE / "ExactAudit.lean").write_bytes(payload + guard.encode())
run("exact-"+sha[:10],["ExactAudit.lean"])
assert (CASE / "Proof.lean").read_bytes() == payload
log = (OUT / ("exact-"+sha[:10]+".log")).read_text(encoding="utf-8")
audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
assert len(audits) == 3, log
axioms = {n: sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in audits}
assert all(set(v) <= {"propext","Classical.choice","Quot.sound"} for v in axioms.values())
record = {"verdict":"accepted","scope":"local exact original import and root guard, not official acceptance","problem_id":"Erdos23.erdos_23.variants.n5.R3.H1","proof_sha256":sha,"lean":"4.33.1","exit_code":0,"axioms":axioms,"original_import":payload.decode().splitlines()[0],"root_guard":"example : _root_.OMA.R_Erdos23_erdos_23_variants_n5_R3.H1 := _root_.OMA.solution","checked_at":datetime.now(timezone.utc).isoformat(),"pins":pins}
(OUT / "local-exact-verdict.json").write_text(json.dumps(record,ensure_ascii=False,indent=2),encoding="utf-8")
for p in [CASE / "progress.json",CASE.parent / "progress.json"]:
    q=json.loads(p.read_text(encoding="utf-8-sig"));q.update(phase="verified",lean_verified=True,proof_sha256=sha,axioms=axioms,verification=record);p.write_text(json.dumps(q,ensure_ascii=False,indent=2),encoding="utf-8")
print(json.dumps(record,ensure_ascii=False,indent=2))
