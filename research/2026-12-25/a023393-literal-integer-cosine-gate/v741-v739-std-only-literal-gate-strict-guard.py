#!/usr/bin/env python3
"""One strict V739 Std-only integer cosine fixture; no build, cache, or network."""
from hashlib import sha256
from pathlib import Path
import json,os,re,signal,subprocess,sys,time
SOURCE="d9406274d630f1981b73c463d7b356a9574830de61650ba6866af07e86f30efe"
LEAN="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
STD="588b5b6ddf35e57a5d542cfb86c8752ddfa5c100eb559e569e90e06a54184f67"
NAMES=("gate_reflects_exact","exact_vertex_indexing","all_twenty_exact_integer_gates",
       "every_displayed_vertex","exact_minimum_sum")
ALLOWED={"propext","Classical.choice","Quot.sound"}

def sha(p):return sha256(p.read_bytes()).hexdigest()
def mem():
    return next(int(x.split()[1]) for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable:"))
def observed(pid):
    P=subprocess.check_output(["/bin/ps","-eo","pgid=,rss=,comm="],text=True)
    rows=[(int(s),n) for g,s,n in (x.split() for x in P.splitlines() if x.strip()) if int(g)==pid]
    return sum(x[0] for x in rows),any(x[1]=="lean" for x in rows)
def kill(p,s):
    try:os.killpg(p.pid,s)
    except ProcessLookupError:pass
def main():
    root=Path(sys.argv[1]).resolve();src=Path(sys.argv[2]).resolve();out=Path(sys.argv[3]).resolve()
    D=root/"lts-research-recovery/toolchain/lean-4.33.1-linux"
    lean=D/"bin/lean"
    assert sha(lean)==LEAN and sha(D/"lib/lean/Std.olean")==STD
    assert src.is_relative_to(root) and out.is_relative_to(root) and not out.exists()
    assert src.stat().st_size==5200 and sha(src)==SOURCE
    available=mem()
    assert available>=6081638
    out.mkdir();log=out/"V739-strict.log"
    cpu=min(os.sched_getaffinity(0))
    def tune():
        os.nice(19)
        os.sched_setaffinity(0,{cpu})
    env={"PATH":str(lean.parent)+":/usr/bin:/bin","LANG":"C.UTF-8"}
    start=time.monotonic()
    with log.open("xb") as f:
        p=subprocess.Popen([str(lean),"-j","1","--trust=0","-DwarningAsError=true",str(src)],
              cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=tune)
        guard=None;peak=0;observations=0
        try:
            while p.poll() is None:
                rss,live=observed(p.pid);peak=max(peak,rss);observations+=live
                guard=("timeout" if time.monotonic()-start>=60 else
                       "rss" if peak>1572864 else "headroom" if mem()<1572864 else None)
                if guard:
                    kill(p,signal.SIGTERM)
                    try:p.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        kill(p,signal.SIGKILL);p.wait(timeout=2)
                    break
                time.sleep(.06)
        finally:
            if p.poll() is None:
                kill(p,signal.SIGKILL);p.wait(timeout=2)
    raw=log.read_text(errors="replace")
    A={}
    for k in NAMES:
        mark=r"^'(?:_private\.[^'\n]+\.)?"+re.escape("A023393FourRaySexticFixture."+k)+r"' "
        a=re.search(mark+r"depends on axioms: \[([^\]]*)\]",raw,re.M)
        if a:A[k]=[e.strip() for e in a.group(1).split(",") if e.strip()]
        elif re.search(mark+r"does not depend on any axioms",raw,re.M):A[k]=[]
        else:A[k]=None
    ok=p.returncode==0 and guard is None and observations>0 and all(v is not None and set(v)<=ALLOWED for v in A.values()) and not re.search(r"(^|[ :])(warning|error):",raw,re.M)
    record={"scope":"V739 Std-only kernel integer comparison and exact literal vertex addresses. No real cosine/phase or official proof.",
            "sourceSha256":SOURCE,"leanSha256":LEAN,"stdOleanSha256":STD,"exitCode":p.returncode,
            "accepted":ok,"guard":guard,"audits":A,"peakGroupKiB":peak,"observations":observations,
            "availableAtStartKiB":available,"wallSeconds":round(time.monotonic()-start,6),"rawSha256":sha(log)}
    (out/"V739-actual.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
    print(json.dumps(record,sort_keys=True))
    raise SystemExit(0 if ok else 1)
if __name__=="__main__":
    main()
