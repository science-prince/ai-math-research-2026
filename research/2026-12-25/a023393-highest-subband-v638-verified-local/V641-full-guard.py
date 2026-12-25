"""Exact local V602 sanity/materialization via the pinned Lean binary, never Lake."""
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import threading
import time

NAME = "A023393HighestSupportV602"
PREFIX_SHA = "4cad7ce20ba6e7d8b5b611109209f2eb78926110bcd18b0fedbeb0c103ad7d52"
SUFFIX_SHA = "34bdd0f94e756e84ef65978682a7dea78f627d50aad71c0d0ebcae64987b3cca"
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_REV = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
REVS = {
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
}
PREFIX_AUDITS = (
    "A023393UnifiedHighestAngular.all_leaf_angular_obstruction",
    "A023393HighestBoxTree.highest_box_cover",
    "A023393ActualHighestRadial.cover_log_leaves",
    "A023393ActualUnifiedChart.physical_low_placement",
)
SANITY_NS = "A023393DirectEnvironmentV617"
SANITY_AUDITS = (SANITY_NS + ".real_sum", SANITY_NS + ".small_decision")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
PRE_KIB, FLOOR_KIB = 6081638, 1572864

def sha(b):
    return hashlib.sha256(b).hexdigest()

def free_kib():
    with open("/proc/meminfo", encoding="ascii") as f:
        return int(next(x.split()[1] for x in f if x.startswith("MemAvailable:")))

def git_head(path, env):
    args = ["/usr/bin/git", "-C", str(path), "rev-parse", "HEAD"]
    return subprocess.check_output(args, text=True, env=env, timeout=5).strip()

def pinned(tools, imports):
    fc = tools / "formal-conjectures"
    lean = tools / "lean-4.33.1-linux" / "bin" / "lean"
    env = {"PATH":"/usr/bin:/bin", "HOME":os.environ.get("HOME","/nonexistent"),
           "LC_ALL":"C.UTF-8","GIT_ALLOW_PROTOCOL":"","GIT_TERMINAL_PROMPT":"0","GIT_OPTIONAL_LOCKS":"0"}
    if git_head(fc, env) != FC_REV:
        raise SystemExit("Untrusted FC revision.")
    packages = fc / ".lake" / "packages"
    libs = []
    for name, revision in REVS.items():
        entry = packages / name
        lib = entry / ".lake" / "build" / "lib" / "lean"
        if not lib.is_dir() or git_head(entry, env) != revision:
            raise SystemExit("Untrusted or missing cached package: " + name)
        libs.append(lib)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in libs)
    version = subprocess.check_output([str(lean),"--version"],cwd=fc,env=env,text=True,timeout=8).strip()
    if f"version 4.33.1," not in version or LEAN_REV not in version:
        raise SystemExit("Unexpected exact Lean revision.")
    for module in imports:
        target = libs[0].joinpath(*module.split(".")).with_suffix(".olean")
        if not target.is_file() or target.stat().st_size <= 0:
            raise SystemExit("Cached import not present: " + module)
    return lean, env, version

def ps_group(pid):
    out = subprocess.check_output(["/usr/bin/ps","-eo","pid=,pgid=,rss=,comm="],
                                  text=True, timeout=4)
    total, direct = 0, False
    for line in out.splitlines():
        z = line.split(None,3)
        if len(z) != 4:
            continue
        n, group, rss = (int(v) for v in z[:3])
        if group == pid or n == pid:
            total += rss
            if n == pid and rss > 0 and z[3].strip() == "lean":
                direct = True
    return total, direct

def audit_output(names, raw):
    axioms = {}
    for name in names:
        m = re.search(r"'"+re.escape(name)+r"'\s+depends on axioms:\s*\[([^\]]*)\]",raw)
        no = f"'{name}' does not depend on any axioms" in raw
        axioms[name] = ([q.strip() for q in m.group(1).split(",") if q.strip()] if m else ([] if no else None))
    return axioms

def run(cmd, cwd, env, input_bytes, log, limit_s, limit_kib):
    t = time.monotonic()
    p = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.PIPE if input_bytes is not None else subprocess.DEVNULL,
                         stdout=subprocess.PIPE if log is None else log, stderr=subprocess.STDOUT,
                         start_new_session=True)
    print("DIRECT_LEAN_LAUNCHED", p.pid, flush=True)
    captured, problems = [], []
    def collect():
        try:
            captured.append(p.communicate(input=input_bytes)[0])
        except BaseException as e:
            problems.append(type(e).__name__)
    worker = threading.Thread(target=collect)
    worker.start()
    peak, samples, visible, why = 0, 0, False, None
    while worker.is_alive():
        try:
            rss, matched = ps_group(p.pid)
        except (subprocess.SubprocessError, ValueError, OSError):
            why = "ps_sampler_failed"
            break
        if rss > 0:
            samples += 1
        if matched and not visible:
            print("DIRECT_LEAN_OBSERVED", rss, flush=True)
        visible = visible or matched
        peak = max(peak, rss)
        elapsed = time.monotonic()-t
        if peak >= limit_kib:
            why = "rss"
        elif elapsed >= limit_s:
            why = "timeout"
        elif free_kib() < FLOOR_KIB:
            why = "system_headroom"
        elif elapsed > 5 and not visible:
            why = "no_observable_direct_process"
        if why:
            break
        worker.join(.18 if elapsed < 4 else .35)
    if why:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    worker.join()
    if p.poll() is None:
        raise SystemExit("Guard lost compiler process.")
    if problems:
        why = why or "communication_error"
    if not visible or peak == 0 or samples == 0:
        why = why or "no_observable_direct_process"
    return {"strictExit":p.returncode,"guard":why,"elapsedSeconds":round(time.monotonic()-t,4),
            "peakKiB":peak,"psNonzeroSamples":samples,"directProcessObserved":visible}, (captured[0] if captured else None)

def main(mode, source_dir, tools_dir, dest=None):
    if mode not in {"sanity","prefix"} or ((mode == "prefix") != (dest is not None)):
        raise SystemExit("Use sanity SOURCE_DIR TOOLCHAIN or prefix SOURCE_DIR TOOLCHAIN FRESH_DEST_DIR.")
    src = Path(source_dir).resolve()
    tools = Path(tools_dir).resolve()
    prefix, suffix = src/(NAME+".lean"), src/"V602Suffix.lean"
    p, s = prefix.read_bytes(), suffix.read_bytes()
    if len(p)!=515332 or len(s)!=4811 or sha(p)!=PREFIX_SHA or sha(s)!=SUFFIX_SHA:
        raise SystemExit("Exact V602 source mismatch.")
    imps = re.findall(r"(?m)^import\s+(\S+)\s*$",p.decode("utf8"))
    imps_s = re.findall(r"(?m)^import\s+(\S+)\s*$",s.decode("utf8"))
    if len(imps)!=36 or not all(re.fullmatch(r"Mathlib(?:\.[A-Za-z_0-9]+)+",n) for n in imps) or imps_s != [NAME]:
        raise SystemExit("Changed exact import inventory.")
    lean, env, version = pinned(tools,imps)
    free=free_kib()
    print("PREFLIGHT",free,mode,PREFIX_SHA,SUFFIX_SHA,version,flush=True)
    if free < PRE_KIB:
        return 125
    cpu=min(os.sched_getaffinity(0))
    bin_cmd=["/usr/bin/taskset","-c",str(cpu),"/usr/bin/nice","-n","19",str(lean)]
    flags=["--threads=1","--memory=3900","-DElab.async=false","--trust=0","-DautoImplicit=false",
           "-DrelaxedAutoImplicit=false","-DwarningAsError=true"]
    extra={"preflightKiB":free,"prefixSHA256":PREFIX_SHA,"suffixSHA256":SUFFIX_SHA,
           "mode":mode,"leanVersion":version,"fcRevision":FC_REV,"packageRevisions":REVS,"imports":len(imps)}
    if mode == "sanity":
        probe=("module\n\n"+"\n".join("public import "+n for n in imps) + "\n\npublic section\n\nnamespace "+SANITY_NS+"""
theorem real_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  linarith only [hx, hy]
theorem small_decision : (List.range 36).length = 36 := by decide +kernel
end """ + SANITY_NS + "\n" + "\n".join("#print axioms "+n for n in SANITY_AUDITS) + "\n").encode()
        detail,captured=run(bin_cmd+["--stdin",*flags],src,env,probe,None,29.8,2097152)
        raw=(captured or b"").decode("utf8",errors="replace")
        audits=audit_output(SANITY_AUDITS,raw)
        extra["sanitySourceSHA256"]=sha(probe)
        extra["sanityHeader"]="module; public imports; public section"
        olean=logpath=result=None
    else:
        out = Path(dest).resolve()
        if out == src or not out.is_dir() or any(out.iterdir()):
            raise SystemExit("A new isolated empty destination directory is required.")
        olean=out/(NAME+".olean")
        logpath=out/"V602-prefix-direct-strict.log"
        result=out/"V602-prefix-actual.json"
        with logpath.open("xb") as stream:
            detail,_=run(bin_cmd+[f"--root={src}",*flags,"-o",str(olean),str(prefix)],
                         out,env,None,stream,899.5,2097152)
        raw=logpath.read_text(encoding="utf8",errors="replace")
        audits=audit_output(PREFIX_AUDITS,raw)
    clean=not re.search(r"\bsorryAx\b|\bwarning:|\berror(?:\([^)]*\))?:",raw)
    ok=detail["strictExit"]==0 and detail["guard"] is None and clean and all(v is not None and set(v)<=ALLOW for v in audits.values())
    if mode=="prefix":
        ok=ok and olean.is_file() and olean.stat().st_size>0
        extra.update({"acceptedLocalPrefix":ok,"oleanBytes":olean.stat().st_size if ok else None,
                      "oleanSHA256":sha(olean.read_bytes()) if ok else None,"log":logpath.name})
    else:
        extra["sanityAccepted"]=ok
    detail={**detail,**extra,"audits":audits,"noDiagnostics":clean,
            "scope":"Pinned direct local Lean only. Not official stock or full original."}
    if result:
        with result.open("x",encoding="utf8") as stream:
            json.dump(detail,stream,ensure_ascii=False,indent=2)
            stream.write("\n")
    print(json.dumps(detail,ensure_ascii=False),flush=True)
    print(raw,end="",flush=True)
    return 0 if ok else (124 if detail["guard"] else 1)


LOCAL_V622_SHA = "66034106d7da79ca587aaa7749f5eb9bd4ab82007b29afbf7fa80877faa3e3e4"
V622_AUDITS = ("A023393CompleteHighestSlice.physical_highest_slice","OMA.solution",
              "A023393V559IndependentTypeAudit.identical_to_v559",
              "A023393V559IndependentTypeAudit.independently_typed_solution")

def load_sanity(record):
    text=Path(record).read_text(encoding="utf8")
    try:
        one=json.loads(text)
    except json.JSONDecodeError:
        values=[]
        for line in text.splitlines():
            if line.startswith("{"):
                try:
                    values.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
        values=[d for d in values if isinstance(d,dict) and d.get("mode")=="sanity"]
        if len(values)!=1:
            raise SystemExit("Need one exact V621 strict sanity record.")
        one=values[0]
    if not isinstance(one,dict) or not (
        one.get("mode")=="sanity" and one.get("sanityAccepted") is True
        and one.get("strictExit")==0 and one.get("guard") is None and one.get("noDiagnostics") is True
        and one.get("sanityHeader")=="module; public imports; public section"
        and one.get("directProcessObserved") is True and one.get("psNonzeroSamples",0)>0
        and 0<one.get("peakKiB",0)<2097152 and one.get("prefixSHA256")==PREFIX_SHA
        and one.get("suffixSHA256")==SUFFIX_SHA and one.get("packageRevisions")==REVS
        and len(one.get("sanitySourceSHA256",""))==64
    ):
        raise SystemExit("Prior direct module sanity did not meet guard contract.")
    names=one.get("audits",{})
    if not all(type(names.get(n)) is list and set(names[n])<=ALLOW for n in SANITY_AUDITS):
        raise SystemExit("Unexpected prior sanity axiom evidence.")
    return one

V627_SHA="d5b78e016d1aacaa95555c15c91dab756062ae06a32a98de52905198208478e3"
V628_SHA="d809f94f85bf88b4251e7c9ca149a4076a250d33f6b08b204291339c36ed591f"
F_MODULE="A023393LocalVisibilityV627"
C_MODULE="A023393HighestBandV628"
F_AUDITS=("A023393LocalPrivateProbe.snd_value","A023393LocalPrivateProbe.validRowsProof",
          "A023393LocalPrivateProbe.exactIndex")

def exact_names(module,names):
    return tuple("_private."+module+".0."+name for name in names)

def validate_fixture(record):
    f=json.loads(Path(record).read_text(encoding="utf8"))
    checks=(f.get("mode")=="fixture",f.get("scopeAccepted") is True,
            f.get("strictExit")==0,f.get("guard") is None,f.get("noDiagnostics") is True,
            f.get("sourceSHA256")==V627_SHA,f.get("fcRevision")==FC_REV,
            f.get("packageRevisions")==REVS,f.get("directProcessObserved") is True,
            f.get("psNonzeroSamples",0)>0,0<f.get("peakKiB",0)<2097152)
    if not all(checks):
        raise SystemExit("Require exact strict successful V627 private declaration fixture.")
    av=f.get("audits",{})
    if not all(type(av.get(n)) is list and set(av[n])<=ALLOW for n in exact_names(F_MODULE,F_AUDITS)):
        raise SystemExit("Require exact raw V627 private declaration names and standard axioms.")
    return f

ROW_SHA="71ec937a9e19c887f5ffc79a26f7b8aa1d864082b579d91fcbce3bfe4965b782"
ROW_MODULE="A023393ExactRowV637"
ROW_AUDITS=tuple("A023393RowVisibility."+n for n in
                 ("exposed_small_ops","addressed_cases","packed_low_zero","flat_six","corner_from_five_one"))
ROW_ALL=("Mathlib.Data.List.Sort","Mathlib.Logic.Function.Basic")

V638_SHA="698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45"
V638_BODY_SHA="1794c3088232c43d4104bf7e32b436f7d1ae8542dea9d4c6b3b1498b74c69781"
V638_MODULE="A023393HighestBandV638"

def validate_row_fixture(record):
    f=json.loads(Path(record).read_text(encoding="utf8"))
    info=(f.get("mode")=="row-fixture",f.get("scopeAccepted") is True,f.get("strictExit")==0,
          f.get("guard") is None,f.get("noDiagnostics") is True,f.get("sourceSHA256")==ROW_SHA,
          f.get("fcRevision")==FC_REV,f.get("packageRevisions")==REVS,
          f.get("directProcessObserved") is True,f.get("psNonzeroSamples",0)>0,
          0<f.get("peakKiB",0)<2097152,f.get("priorFixtureSha256")==V627_SHA)
    if not all(info):
        raise SystemExit("Require exact strict V637 row fixture evidence.")
    names=exact_names(ROW_MODULE,ROW_AUDITS)
    audits=f.get("audits",{})
    if not all(type(audits.get(n)) is list and set(audits[n])<=ALLOW for n in names):
        raise SystemExit("Require five exact V637 private audit names and standard axioms.")
    if set(f.get("selectivePrivateOLeanBytes",{}))!=set(ROW_ALL):
        raise SystemExit("V637 selective import evidence incomplete.")
    return f

def full_private(source_path,tools_dir,prior_path,dest_dir):
    source=Path(source_path).resolve(); tools=Path(tools_dir).resolve(); dest=Path(dest_dir).resolve()
    prior=validate_row_fixture(prior_path)
    data=source.read_bytes()
    if source.name!=V638_MODULE+".lean" or len(data)!=521116 or sha(data)!=V638_SHA:
        raise SystemExit("Exact V638 local proof file mismatch.")
    if sha(data.split(b"\n\n/-!",1)[1])!=V638_BODY_SHA:
        raise SystemExit("Unauthorised proof body change.")
    if dest==source.parent or not dest.is_dir() or any(dest.iterdir()):
        raise SystemExit("Require fresh empty isolated results directory.")
    code=data.decode("utf8")
    mods=re.findall(r"(?m)^public import (Mathlib(?:\.[A-Za-z_0-9]+)+)\s*$",code)
    selected=tuple(re.findall(r"(?m)^import all (Mathlib(?:\.[A-Za-z_0-9]+)+)\s*$",code))
    if (not code.startswith("module\n\npublic import Mathlib.") or len(mods)!=37
        or len(set(mods))!=37 or selected!=ROW_ALL or re.search(r"(?m)^(public import all |public section\s*$)",code)):
        raise SystemExit("Exact V638 private proof/header visibility not preserved.")
    lean,env,version=pinned(tools,mods)
    ml=tools/"formal-conjectures"/".lake"/"packages"/"mathlib"/".lake"/"build"/"lib"/"lean"
    sizes={n:ml.joinpath(*n.split(".")).with_suffix(".olean.private").stat().st_size for n in selected}
    if sizes!=prior.get("selectivePrivateOLeanBytes"):
        raise SystemExit("Selected private OLean inventory changed after V637.")
    free=free_kib()
    print("PREFLIGHT",free,"full-private-v638",V638_SHA,version,flush=True)
    if free<PRE_KIB:return 125
    cpu=min(os.sched_getaffinity(0))
    args=["/usr/bin/taskset","-c",str(cpu),"/usr/bin/nice","-n","19",str(lean),f"--root={source.parent}",
          "--threads=1","--memory=3900","-DElab.async=false","--trust=0","-DautoImplicit=false",
          "-DrelaxedAutoImplicit=false","-DwarningAsError=true",str(source)]
    log=dest/(V638_MODULE+"-strict.log")
    with log.open("xb") as stream:
        result,_=run(args,dest,env,None,stream,899.5,2097152)
    text=log.read_text(encoding="utf8",errors="replace")
    names=exact_names(V638_MODULE,V622_AUDITS)
    audits=audit_output(names,text)
    clean=not re.search(r"\bsorryAx\b|\bwarning:|\berror(?:\([^)]*\))?:",text)
    accepted=result["strictExit"]==0 and result["guard"] is None and clean and all(
        a is not None and set(a)<=ALLOW for a in audits.values())
    entry={**result,"mode":"full-private-v638","scopeAccepted":accepted,"acceptedLocalLiteral":accepted,
           "sourceSHA256":V638_SHA,"unchangedProofBodySHA256":V638_BODY_SHA,
           "rowFixtureSHA256":ROW_SHA,"preflightKiB":free,"noDiagnostics":clean,
           "audits":audits,"exactPrivateNames":names,"selectivePrivateOLeanBytes":sizes,
           "fcRevision":FC_REV,"packageRevisions":REVS,"leanVersion":version,"log":log.name,
           "scope":"Exact local mathematical highest H3 and extracted pending V559 literal identity only. Not V601 unmodified official checker or original problem."}
    with (dest/(V638_MODULE+"-actual.json")).open("x",encoding="utf8") as f:
        json.dump(entry,f,ensure_ascii=False,indent=2)
        f.write("\n")
    print(json.dumps(entry,ensure_ascii=False),flush=True)
    print(text,end="",flush=True)
    return 0 if accepted else (124 if result["guard"] else 1)

if __name__=="__main__":
    if len(sys.argv)!=5:
        raise SystemExit("V638_SOURCE TOOLCHAIN V637_SUCCESS_RECORD FRESH_RESULT_DIR")
    raise SystemExit(full_private(*sys.argv[1:]))
