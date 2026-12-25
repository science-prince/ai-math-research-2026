#!/usr/bin/env python3
"""Strict single V748 smoke; direct pinned Lean with no build, export, or network."""
from hashlib import sha256
from pathlib import Path
import json,os,re,signal,subprocess,sys,time

ROOT_FC="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ROOT_M="0df444a360eaa60ab8c11dca51a86af692955474"
SRC="b306e570cae7fb4a52646d4cd7fd4ad4cb0002a3584c4f6e8018261c33930b7e"
LEAN="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
IMPS={"Mathlib/Data/Real/Basic.olean":"559efb0e853f55be8ae0de97c10d22f58e7ed4b71a5e2e4c92bdfe764636b724",
      "Mathlib/Algebra/Order/CauSeq/Completion.olean":"79988928b5ac4ce4e091e556cf84260d70774e930c4f4158c8cddf88318873f6",
      "Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.olean":"8c2312807e275c4e12ed04799a2a2312f6bc539005554c34f055ef927e5741d1",
      "Mathlib/Analysis/SpecialFunctions/Exp.olean":"1a7b6980ff4f2eb0a965af8d9ce4f257e38e7ece149ae9db21651fb01db0be67",
      "Mathlib/Algebra/Field/NegOnePow.olean":"e39b546a6e69f0c8bae808d11d4679ce7fe4921edbd5918611e30633f9fbb26a",
      "Mathlib/Algebra/Field/Periodic.olean":"ecea6c30673a4b140fdd17724541bce250428f68710210abf4b0ac247b80309e",
      "Mathlib/Algebra/QuadraticDiscriminant.olean":"3bd9c251d1afa9052ea1a11793e08f51e30e1fe1839a203d81418be9108f050e",
      "Mathlib/Analysis/Real/Pi/Bounds.olean":"eaefd2b03defeb8442cebb36461664e932a2726c13c6025edc36d7c95858cc70",
      "Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.olean":"db312b8cac9b48885647c21b94e69583768e64f92a43a0532758c23ffa1e010d",
      "Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.olean":"f873c4d301d0e7d160de9405b772d468093b94d31db0e8e300bce62b7e9a57a5",
      "Mathlib/Analysis/Convex/Deriv.olean":"751993761f0c9b4969f51e83fb08d78d854d9eddd4181dff2355827dbab15927",
      "Mathlib/Tactic/Linarith.olean":"f87d414cd6ee07958edb9eb1ccb405173ee00e2df9dbbbffdb526a485c92d322",
      "Mathlib/Tactic/NormNum.olean":"f6be00ff19229f44a6a58dff006a3896f6da3dee197d730fb566889c0c532843",
      "Mathlib/Tactic/Ring.olean":"0d6d9cfc5fb5f47b125e7a85bb0126257337c279edd7a735f4c5aaf810e38061"}
CORE=("trace_bound","closed_nonpos","positive_mix_impossible","wrap_edge","terminal_bound","terminal_address_audit")
PHYSICAL=("separation_caps_cosine","two_directed_bounds","actual_phase_edge","closed_physical_cycle")
NUMERICAL=("gate_reflects_exact","exact_vertex_indexing","all_twenty_exact_integer_gates","every_displayed_vertex","exact_minimum_sum")
LITERAL=("rational_polynomial_identity","exact_integer_gate_cosine","gate_scaled_cosine","literal_real_cycle_excluded")
EXTRA={"cos_sextic_lower":"A023393Cos6.","tick_cosine":"A023393AngleTick6."}
NAMES=CORE+PHYSICAL+NUMERICAL+LITERAL+tuple(EXTRA)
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
    assert src.stat().st_size==26708 and sha(src)==SRC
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
    assert available>=7340032
    cpu=min(os.sched_getaffinity(0))
    def configure():
        os.nice(19)
        os.sched_setaffinity(0,{cpu})
    wstart=time.monotonic()
    out.mkdir()
    raw=out/"V748-strict.log"
    with raw.open("xb") as f:
        p=subprocess.Popen([str(L),"-j","1","--trust=0","-DwarningAsError=true",str(src)],
             env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=configure)
        guard=None;peak=0;samples=0
        try:
            while p.poll() is None:
                rss,live=observed(p.pid);peak=max(peak,rss);samples+=live
                guard=("timeout" if time.monotonic()-wstart>=90 else "rss" if peak>3145728 else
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
        ns=("A023393SignedClosureFixture." if n in CORE else
            "A023393SignedPhaseGeometry." if n in PHYSICAL else
            "A023393FourRaySexticFixture." if n in NUMERICAL else
            "A023393LiteralRealGateBridge." if n in LITERAL else EXTRA[n])
        full=ns+n
        prefix=r"^'(?:_private\.[^'\n]+\.)?"+re.escape(full)+r"' "
        a=re.search(prefix+r"depends on axioms: \[([^\]]*)\]",log,re.M)
        if a:audit[n]=[z.strip() for z in a.group(1).split(",") if z.strip()]
        elif re.search(prefix+r"does not depend on any axioms",log,re.M):audit[n]=[]
    accepted=(p.returncode==0 and guard is None and samples>0 and not re.search(r"(^|[ :])(warning|error):",log)
       and all(x is not None and set(x)<=ALLOWED for x in audit.values()))
    Q={"scope":"V748 local exact real four-ray tuple only, certified cosine gates and actual-phase order. No continuous leaf or official proof.",
       "inputSha256":SRC,"leanSha256":LEAN,"fc":ROOT_FC,"mathlib":ROOT_M,"imports":IMPS,"preflightKiB":available,
       "trust":0,"warningsAsError":True,"guard":guard,"exitCode":p.returncode,"actualStrictAccepted":accepted,
       "seconds":round(time.monotonic()-wstart,6),"peakObservedGroupKiB":peak,"observedLeanSamples":samples,
       "rawSha256":sha(raw),"audits":audit}
    (out/"V748-actual.json").write_text(json.dumps(Q,indent=2,sort_keys=True)+"\n")
    print(json.dumps(Q,sort_keys=True))
    raise SystemExit(0 if accepted else 1)
if __name__=="__main__":
    main()
