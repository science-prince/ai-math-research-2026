#!/usr/bin/env python3
"""Strict single V717R1 smoke; direct pinned Lean with no build, export, or network."""
from hashlib import sha256
from pathlib import Path
import json,os,re,signal,subprocess,sys,time

ROOT_FC="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ROOT_M="0df444a360eaa60ab8c11dca51a86af692955474"
SRC="739f213ee3ecda8ed3e5f66af37033ce782729b219f5f73cd283e3e6ef4f6b27"
LEAN="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
IMPS={"Mathlib/Data/Real/Basic.olean":"559efb0e853f55be8ae0de97c10d22f58e7ed4b71a5e2e4c92bdfe764636b724",
      "Mathlib/Algebra/Order/CauSeq/Completion.olean":"79988928b5ac4ce4e091e556cf84260d70774e930c4f4158c8cddf88318873f6",
      "Mathlib/Tactic/Linarith.olean":"f87d414cd6ee07958edb9eb1ccb405173ee00e2df9dbbbffdb526a485c92d322",
      "Mathlib/Tactic/NormNum.olean":"f6be00ff19229f44a6a58dff006a3896f6da3dee197d730fb566889c0c532843"}
NAMES=("trace_bound","closed_nonpos","positive_mix_impossible","wrap_edge","terminal_bound","terminal_address_audit")
ALLOWED={"propext","Classical.choice","Quot.sound"}
GiB=1024**3

def sha(f):
    return sha256(f.read_bytes()).hexdigest()

def head(d):
    return subprocess.check_output(["git","--no-optional-locks","-C",str(d),"rev-parse","--verify","HEAD"],text=True).strip()

def free():
    return next(int(x.split()[1]) for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable:"))

def observed(pid):
    P=subprocess.check_output(["/bin/ps","-eo","pgid=,rss=,comm="],text=True)
    rows=[(int(s),n) for g,s,n in (x.split() for x in P.splitlines() if x.strip()) if int(g)==pid]
    return sum(s for s,_ in rows),any(n=="lean" for _,n in rows)

def killgroup(p,s):
    try:os.killpg(p.pid,s)
    except ProcessLookupError:pass

def main():
    root=Path(sys.argv[1]).resolve();src=Path(sys.argv[2]).resolve();out=Path(sys.argv[3]).resolve()
    assert src.is_relative_to(root) and out.is_relative_to(root) and not out.exists()
    assert src.stat().st_size==6085 and sha(src)==SRC
    D=root/"lts-research-recovery/toolchain";F=D/"formal-conjectures";P=F/".lake/packages";M=P/"mathlib"
    L=D/"lean-4.33.1-linux/bin/lean"
    assert sha(L)==LEAN and head(F)==ROOT_FC and head(M)==ROOT_M
    assert {k:sha(M/".lake/build/lib/lean"/k) for k in IMPS}==IMPS
    packages=[F]
    for p in json.loads((F/"lake-manifest.json").read_text())["packages"]:
        if p["type"]=="git":
            directory=P/p["name"]
            assert head(directory)==p["rev"]
            packages.append(directory)
    env={"PATH":str(L.parent)+":/usr/bin:/bin","LEAN_PATH":":".join(str(x/".lake/build/lib/lean") for x in packages),
         "LANG":"C.UTF-8","GIT_CONFIG_NOSYSTEM":"1","GIT_TERMINAL_PROMPT":"0"}
    assert ":" not in str(root)
    available=free()
    assert available>=6081638
    cpu=min(os.sched_getaffinity(0))
    def configure():
        os.nice(19)
        os.sched_setaffinity(0,{cpu})
    wstart=time.monotonic()
    out.mkdir()
    raw=out/"V717R1-strict.log"
    with raw.open("xb") as f:
        p=subprocess.Popen([str(L),"-j","1","--trust=0","-DwarningAsError=true",str(src)],
             env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=configure)
        guard=None;peak=0;samples=0
        try:
            while p.poll() is None:
                rss,live=observed(p.pid);peak=max(peak,rss);samples+=live
                guard=("timeout" if time.monotonic()-wstart>=90 else "rss" if peak>1677721 else
                       "headroom" if free()<1572864 else None)
                if guard:
                    killgroup(p,signal.SIGTERM)
                    try:p.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        killgroup(p,signal.SIGKILL);p.wait(timeout=2)
                    break
                time.sleep(.12)
        finally:
            if p.poll() is None:
                killgroup(p,signal.SIGKILL);p.wait(timeout=2)
    log=raw.read_text(errors="replace")
    audit={name:None for name in NAMES}
    for n in audit:
        full="A023393SignedClosureFixture."+n
        a=re.search(r"^'"+re.escape(full)+r"' depends on axioms: \[([^\]]*)\]",log,re.M)
        if a:audit[n]=[z.strip() for z in a.group(1).split(",") if z.strip()]
        elif "'"+full+"' does not depend on any axioms" in log:audit[n]=[]
    accepted=(p.returncode==0 and guard is None and samples>0 and not re.search(r"(^|[ :])(warning|error):",log)
       and all(x is not None and set(x)<=ALLOWED for x in audit.values()))
    Q={"scope":"V717R1 local strict signed-cycle fixture only; no physical premise or official proof.",
       "inputSha256":SRC,"leanSha256":LEAN,"fc":ROOT_FC,"mathlib":ROOT_M,"imports":IMPS,"preflightKiB":available,
       "trust":0,"warningsAsError":True,"guard":guard,"exitCode":p.returncode,"actualStrictAccepted":accepted,
       "seconds":round(time.monotonic()-wstart,6),"peakObservedGroupKiB":peak,"observedLeanSamples":samples,
       "rawSha256":sha(raw),"audits":audit}
    (out/"V717R1-actual.json").write_text(json.dumps(Q,indent=2,sort_keys=True)+"\n")
    print(json.dumps(Q,sort_keys=True))
    raise SystemExit(0 if accepted else 1)
if __name__=="__main__":
    main()
