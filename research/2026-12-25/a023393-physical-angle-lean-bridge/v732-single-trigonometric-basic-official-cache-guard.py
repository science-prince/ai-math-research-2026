#!/usr/bin/env python3
"""One approved official Mathlib cache fill for the pinned Trigonometric.Basic import.
This does NOT run Lean on source, rebuild a cache executable or make a Git write."""
from hashlib import sha256
from pathlib import Path
import json,os,shutil,signal,subprocess,sys,time

GiB=1024**3
FC="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB="0df444a360eaa60ab8c11dca51a86af692955474"
CACHE_SHA="1fd0dcbd73b22e806b49502de3a23d0b2d3e0549174aeb94884deffb2dc2fa05"
LEAN_SHA="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
TAR_SHA="06d613dffd2a6fd996b095bfd835c2bb720886f9eb7e13ed2adddd7df4507bf3"
TARGET="Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"
DIRECT=("Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic",
        "Mathlib.Algebra.Field.NegOnePow","Mathlib.Algebra.Field.Periodic",
        "Mathlib.Algebra.QuadraticDiscriminant","Mathlib.Analysis.SpecialFunctions.Exp",
        "Mathlib.Data.Real.Basic")

def digest(path):
    h=sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()

def mem():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):return int(line.split()[1])
    raise RuntimeError("MemAvailable unavailable")

def ps_group(group):
    s=subprocess.check_output(["/bin/ps","-eo","pgid=,rss="],text=True)
    return sum(int(b) for a,b in (line.split() for line in s.splitlines() if line.strip()) if int(a)==group)

def ls_imports(M):
    out={}
    cache=M/".lake/build/lib/lean"
    for name in DIRECT:
        file=cache/("/".join(name.split("."))+".olean")
        out[name]=[file.stat().st_size,digest(file)] if file.is_file() else None
    return out

def head(p):
    return subprocess.check_output(["git","--no-optional-locks","-C",str(p),"rev-parse","--verify","HEAD"],text=True).strip()

def infodir(p):
    total=0
    for x in p.glob("**/*"):
        try:
            if x.is_file():total+=x.stat().st_size
        except FileNotFoundError:
            pass  # an official cache temporary may have just been renamed
    return total

def main():
    root=Path(sys.argv[1]).resolve()
    base=root/"lts-research-recovery/toolchain"
    P=base/"formal-conjectures"
    pkg=P/".lake/packages"
    M=pkg/"mathlib"
    T=base/"lean-4.33.1-linux/bin"
    x=M/".lake/build/bin/cache"
    out=Path(sys.argv[2]).resolve()
    assert out.is_relative_to(root) and not out.exists()
    assert x.stat().st_size==121745072 and digest(x)==CACHE_SHA
    assert digest(T/"lean")==LEAN_SHA and digest(T/"leantar")==TAR_SHA
    assert head(P)==FC and head(M)==MATHLIB and (P/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.1"
    assert out.parent.is_dir() and P.stat().st_dev==out.parent.stat().st_dev
    for project in (P,M):
        dirty=subprocess.check_output(["git","--no-optional-locks","-C",str(project),"status",
              "--porcelain=v1","--untracked-files=no"],text=True)
        assert not dirty.strip(),"Tracked checkout differs from trusted pin"
    man=json.loads((P/"lake-manifest.json").read_text())
    paths=[P]
    for p in man["packages"]:
        if p["type"]=="git":
            d=pkg/p["name"]
            assert head(d)==p["rev"]
            paths.append(d)
    assert M in paths
    before=ls_imports(M);assert before[TARGET] is None
    disk_start=shutil.disk_usage(P).free
    avail_start=mem();assert disk_start>=5*GiB and avail_start>=6081638
    out.mkdir()
    dl=out/"downloads";dl.mkdir()
    env=dict(os.environ)
    for key in ("MATHLIB_CACHE_GET_URL","MATHLIB_CACHE_FROM","MATHLIB_CACHE_SCOPE",
                "LEAN_SYSROOT","LEAN_PATH","LEAN_SRC_PATH","ELAN_TOOLCHAIN"):
        env.pop(key,None)
    env["PATH"]=str(T)+":/usr/bin:/bin"
    env["LEAN_SRC_PATH"]=":".join(str(a) for a in paths)
    env["MATHLIB_CACHE_DIR"]=str(dl)
    env["GIT_OPTIONAL_LOCKS"]="0"
    argv=[str(x),"get",TARGET,"--repo=leanprover-community/mathlib4","--cache-from=master"]
    cpu=min(os.sched_getaffinity(0))
    def low():
        os.nice(19)
        os.sched_setaffinity(0,{cpu})
    R={"preflight":{"fc":FC,"mathlib":MATHLIB,"lean":"4.33.1","cacheSha256":CACHE_SHA,
      "leanExecutableSha256":LEAN_SHA,"leantarSha256":TAR_SHA,"startFreeBytes":disk_start,
      "availableKiB":avail_start,"before":before},"target":TARGET,"sourcePackages":[p.name for p in paths],
      "externalScope":"official master only","caps":{"wallSeconds":120,"growthBytes":2*GiB,
        "floorFreeBytes":5*GiB,"rssKiB":2*GiB//1024,"floorAvailableKiB":3*GiB//2048}}
    log=out/"cache.raw.log";started=time.monotonic()
    p=None;guard=None;rp=dp=cp=0;samples=0
    try:
        with log.open("xb") as f:
            p=subprocess.Popen(argv,env=env,cwd=P,stdout=f,stderr=subprocess.STDOUT,
                     start_new_session=True,preexec_fn=low)
            while p.poll() is None:
                now=time.monotonic();free=shutil.disk_usage(P).free;A=mem()
                pRSS=ps_group(p.pid)
                rp=max(rp,pRSS);dp=max(dp,disk_start-free);cp=max(cp,infodir(dl));samples+=bool(pRSS)
                guard=("timeout" if now-started>=120 else
                       "disk_guard" if free<5*GiB or max(dp,cp)>2*GiB else
                       "memory_guard" if A<3*GiB//2048 or rp>2*GiB//1024 else None)
                if guard:
                    try:os.killpg(p.pid,signal.SIGTERM)
                    except ProcessLookupError:pass
                    try:p.wait(timeout=3)
                    except subprocess.TimeoutExpired:
                        try:os.killpg(p.pid,signal.SIGKILL)
                        except ProcessLookupError:pass
                        p.wait(timeout=3)
                    break
                time.sleep(.20)
    finally:
        if p is not None and p.poll() is None:
            try:os.killpg(p.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            p.wait(timeout=3)
    after=ls_imports(M)
    dp=max(dp,disk_start-shutil.disk_usage(P).free);cp=max(cp,infodir(dl))
    status=p.returncode if p is not None else -1
    if max(dp,cp)>2*GiB or shutil.disk_usage(P).free<5*GiB:guard=guard or "disk_guard"
    clean=guard is None and status==0 and samples>0 and all(after.values())
    R.update({"actualExit":status,"guard":guard,"durationSeconds":round(time.monotonic()-started,6),
              "peakObservedGroupKiB":rp,"observedSamples":samples,"maxDiskGrowthBytes":dp,"cacheBytes":cp,
              "after":after,"cacheLogSha256":digest(log),"acceptedNamedImport":clean})
    (out/"cache.actual.json").write_text(json.dumps(R,indent=2,sort_keys=True)+"\n")
    print(json.dumps(R,sort_keys=True))
    raise SystemExit(0 if clean else 1)
if __name__=="__main__":
    main()
