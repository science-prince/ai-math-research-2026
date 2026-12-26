#!/usr/bin/env python3
"""V756: prepare exact A023393 H3 sources, lint, or run the original stock check under explicit guards.
The three modes do not contact GitHub or start Lean without their opt-in flags.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib

REF="720f85a51c5ae498c0e3f6acd9c2b195faaee545"
FC="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ML="0df444a360eaa60ab8c11dca51a86af692955474"
ID="oeis-a023393.R1.H2.R2.H1.R1.H4.R1.H4.R1.H3"
SUB="proofs/"+ID+".lean"
CANDIDATE=(519299,"4ae3583ed59496848edf33a47f7b7a05b6952e7c",
           "c9509d60cc6d7c91af0eab4b4de0accde0fd6d5aace18c7dcc9b88445c7c2870")
EXTRA2=(12262637,"2230fadbf960812123b1380c1cf5fe00245440d1")
CAT=(3586572,"3b8f9b4560e215eb921d473e77cf610a4ae9f459")
ANCHOR="https://raw.githubusercontent.com/lefttosolve2/open-math-agents/"+REF+"/"
PACKED=("sources0.zlib.json","sources1a.zlib.json","sources2b.zlib.json")
FLOOR=1572864
DISK_FLOOR=5*1024**3

def git_blob(x):
 return hashlib.sha1(f"blob {len(x)}".encode()+b"\0"+x).hexdigest()

def check_bytes(x,ft,expected):
 sz,sha=expected[:2]
 if len(x)!=sz or git_blob(x)!=sha:raise RuntimeError(f"incorrect exact bytes for {ft}")
 if len(expected)==3 and hashlib.sha256(x).hexdigest()!=expected[2]:
  raise RuntimeError(f"candidate SHA-256 mismatch: {ft}")
 return x

def mfread(p):
 m=json.loads(p.read_text(encoding="utf-8"))
 assert m["upstreamMain"]==REF and m["fcPin"]==FC and m["mathlibPin"]==ML
 assert m["candidatePath"]==SUB and m["candidateBytes"]==CANDIDATE[0]
 assert m["candidateGit"]==CANDIDATE[1] and m["candidateSHA256"]==CANDIDATE[2]
 assert (m["catalog"]["bytes"],m["catalog"]["sha"])==CAT
 q=m["officialAdditionalPrerequisite"]
 assert (q["path"],q["bytes"],q["sha"],q["url"])==("data/extra2.json",*EXTRA2,ANCHOR+"data/extra2.json")
 paths=[f["path"] for f in m["files"]]
 assert len(paths)==len(set(paths))==17
 for v in paths:
  assert re.fullmatch(r"(tools|statements|data|reductions|\.github/workflows)/[A-Za-z0-9_.-]+",v)
 return m

class NoRedirect(urllib.request.HTTPRedirectHandler):
 def redirect_request(self,*_args,**_kwargs):
  raise RuntimeError("unexpected redirect while fetching pinned public bytes")

def exact_input(path,pin,args,packed):
 if path in packed:
  return check_bytes(b"".join(zlib.decompress(base64.b64decode(v,validate=True)) for v in packed[path]),path,pin)
 if args.verified_public_tree is not None:
  local=args.verified_public_tree/path
  if local.is_file():return check_bytes(local.read_bytes(),path,pin)
 if not args.fetch_public_once:
  raise RuntimeError(f"missing verified public blob {path}; preparation did not make a network request")
 url=ANCHOR+urllib.parse.quote(path,safe="/")
 opener=urllib.request.build_opener(NoRedirect)
 req=urllib.request.Request(url,headers={"Accept":"application/octet-stream","Accept-Encoding":"identity"})
 with opener.open(req,timeout=35) as r:
  if r.geturl()!=url or r.status!=200:raise RuntimeError("unexpected public response")
  x=r.read(pin[0]+1)
 return check_bytes(x,path,pin)

def prepare(args):
 root=args.dest
 if root.exists():raise RuntimeError("new isolated source directory required")
 if shutil.disk_usage(root.parent).free < DISK_FLOOR+64*1024**2:raise RuntimeError("insufficient disk headroom")
 m=mfread(args.packet/"manifest.json")
 candidate=check_bytes(args.candidate.read_bytes(),SUB,CANDIDATE)
 packed={}
 for q in PACKED:
  p=args.packet/q
  if p.exists():
   d=json.loads(p.read_text(encoding="utf-8"));assert not (packed.keys()&d.keys())
   packed.update(d)
 targets={r["path"]:(r["bytes"],r["sha"]) for r in m["files"]}
 targets.update({"data/catalog.json":CAT,"data/extra2.json":EXTRA2})
 assert set(packed)<=set(targets)
 exact={name:exact_input(name,identity,args,packed) for name,identity in targets.items()}
 assert json.loads(exact["data/catalog.json"])["meta"]["upstreamCommit"]==FC
 assert b'"oeis-a023393"' in exact["data/extra2.json"]
 exact[SUB]=candidate
 root.mkdir()
 for name,v in exact.items():
  p=root/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(v)
 (root/"packet-manifest.json").write_bytes((args.packet/"manifest.json").read_bytes())
 if args.archive:
  if args.archive.exists():raise RuntimeError("new archive path required")
  with tarfile.open(args.archive,"x:gz") as t:
   for p in sorted([*exact,"packet-manifest.json"]):t.add(root/p,arcname=p,recursive=False)
 print(json.dumps({"phase":"source-staged","files":len(exact),"candidate":CANDIDATE[2],"wroteArchive":bool(args.archive)},sort_keys=True))

def read_headroom():
 d={}
 for x in Path("/proc/meminfo").read_text().splitlines():
  if x.startswith("MemAvailable:"): d["system"]=int(x.split()[1])
 # A smaller cgroup limit may be decisive on remote shared machines.
 g2=Path("/sys/fs/cgroup")
 for ln in Path("/proc/self/cgroup").read_text().splitlines():
  if ln.startswith("0::"):g2=g2/ln[3:].lstrip("/")
 q,q2=g2/"memory.max",g2/"memory.current"
 if q.exists() and q2.exists():
  lim=q.read_text().strip()
  if lim.isdigit():d["cgroup"]=max(0,(int(lim)-int(q2.read_text().strip()))//1024)
 return min(d.values())

def guarded(cmd,cwd,env,out,seconds,cap,start_min):
 if read_headroom()<start_min or shutil.disk_usage(out.parent).free<DISK_FLOOR:
  raise RuntimeError("insufficient measured start memory or disk")
 out.mkdir()
 verified_base=out/"base-paths-confirmed-present.txt"
 verified_base.write_bytes(b"")
 env["OMA_LINT_BASE_FILES"]=str(verified_base)
 pre=read_headroom()
 if pre<start_min:raise RuntimeError("headroom changed before launch")
 cpu=min(os.sched_getaffinity(0))
 cmd=["nice","-n","19","taskset","-c",str(cpu),*cmd]
 started=time.perf_counter();peak=0;reason=None;samples=0;minav=pre
 with open(out/"stdout.log","wb") as fo,open(out/"stderr.log","wb") as fe:
  p=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=fo,stderr=fe,stdin=subprocess.DEVNULL,start_new_session=True)
  try:
   while p.poll() is None:
    if time.perf_counter()-started>seconds:reason="wallTime";break
    av=read_headroom();minav=min(minav,av)
    if av<FLOOR:reason="memoryFloor";break
    if shutil.disk_usage(out).free<DISK_FLOOR:reason="diskFloor";break
    a=subprocess.check_output(["ps","-e","-o","pgid=,rss="],text=True)
    rss=sum(int(r) for g,r in (line.split() for line in a.splitlines()) if int(g)==p.pid)
    if rss>0:samples+=1;peak=max(peak,rss)
    if rss>cap:reason="aggregateRSS";break
    time.sleep(.2)
  except BaseException:
   if p.poll() is None:os.killpg(p.pid,signal.SIGKILL)
   p.wait();raise
  if reason and p.poll() is None:
   os.killpg(p.pid,signal.SIGTERM)
   try:p.wait(timeout=3)
   except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL)
  rc=p.wait()
 if not samples and seconds>120:reason=reason or "unobservedProcess"
 return {"exitCode":rc,"guard":reason,"seconds":round(time.perf_counter()-started,6),
         "peakAggregateKiB":peak,"preflightKiB":pre,"minimumHeadroomKiB":minav,"observedSamples":samples,
         "stdoutSHA256":hashlib.sha256((out/"stdout.log").read_bytes()).hexdigest(),
         "stderrSHA256":hashlib.sha256((out/"stderr.log").read_bytes()).hexdigest()}

def verify_tree(root):
 m=mfread(root/"packet-manifest.json")
 for r in m["files"]:
  p=r["path"];check_bytes((root/p).read_bytes(),p,(r["bytes"],r["sha"]))
 for p,v in ((SUB,CANDIDATE),("data/catalog.json",CAT),("data/extra2.json",EXTRA2)):
  check_bytes((root/p).read_bytes(),p,v)

def git_run(path,*cmd):
 return subprocess.check_output(["git","-C",str(path),*cmd],text=True,timeout=20).strip()

def use(args):
 root=args.dest.resolve();out=args.result.resolve()
 verify_tree(root)
 repos=args.pinned_base_repo.resolve()
 assert git_run(repos,"rev-parse",REF)==REF
 base=subprocess.check_output([sys.executable,"-I","tools/lint.py","--base-paths",SUB],cwd=root,text=True,timeout=30)
 wanted=base.splitlines()
 # Lint prints the exact allowed check-path list; reject any unexpected shape, then read the real pinned base tree.
 assert wanted and wanted[0]==SUB and all(re.fullmatch(r"proofs/[A-Za-z0-9_.-]+\.lean",p) for p in wanted)
 hit=git_run(repos,"--literal-pathspecs","ls-tree","--name-only",REF,"--",*wanted)
 assert not hit,"base already provides target or relevant ancestor proof"
 # The pinned base has been queried for every relevant path; empty file means verified absent, not unknown.
 env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","ELAN_HOME","LANG","LC_ALL","TERM")}
 env.update({"GIT_ALLOW_PROTOCOL":"","GIT_TERMINAL_PROMPT":"0","GIT_NO_LAZY_FETCH":"1","PYTHONUNBUFFERED":"1"})
 if args.mode=="lint":
  assert args.max_seconds<=120 and args.cap_mib<=1536
  argv=[sys.executable,"-I","tools/lint.py",SUB,"data/catalog.json"]
 elif args.mode=="stock":
  if not args.confirm_standalone_warm_stock:raise RuntimeError("stock requires explicit coordination")
  fc=args.warm_fc.resolve(); ml=fc/".lake/packages/mathlib"
  assert git_run(fc,"rev-parse","HEAD")==FC and git_run(ml,"rev-parse","HEAD")==ML
  assert (ml/".lake/build/lib/lean/Mathlib.olean").is_file()
  assert "4.33.1" in subprocess.check_output(["lean","--version"],cwd=fc,timeout=20,text=True)
  assert args.max_seconds<=3250 and args.cap_mib<=8192 and args.start_mib>=args.cap_mib+2048
  env.update({"OMA_FC":str(fc),"OMA_LINT_MERGED":"1"})
  argv=["bash","tools/check.sh",SUB,str(out/"verdict.json")]
 else:raise RuntimeError("invalid mode")
 # guarded persists the independently verified empty presence set for the unmodified lint base gate.
 r=guarded(argv,root,env,out,args.max_seconds,args.cap_mib*1024,args.start_mib*1024)
 accept=False
 if r["exitCode"]==0 and r["guard"] is None:
  if args.mode=="lint":
   q=json.loads((out/"stdout.log").read_text())
   accept=q.get("ok") is True and q.get("problem")==ID
  else:
   q=json.loads((out/"verdict.json").read_text())
   accept=(q.get("verdict")=="accepted" and q.get("problem")==ID and
           q.get("reason")=="kernel accepted; axioms within propext, Classical.choice, Quot.sound" and
           "OMA guard: ok" in q.get("log","") and "OMA.solution" in q.get("log",""))
 r.update({"mode":args.mode,"base":REF,"basePathsVerifiedAbsent":wanted,"candidate":CANDIDATE[2],"acceptedExact":accept})
 (out/"actual.json").write_text(json.dumps(r,sort_keys=True)+"\n")
 print(json.dumps(r,sort_keys=True))
 sys.exit(0 if accept else 1)

def parser():
 p=argparse.ArgumentParser()
 sub=p.add_subparsers(dest="mode",required=True)
 a=sub.add_parser("prepare")
 a.add_argument("--packet",type=Path,required=True);a.add_argument("--dest",type=Path,required=True)
 a.add_argument("--candidate",type=Path,required=True);a.add_argument("--verified-public-tree",type=Path)
 a.add_argument("--fetch-public-once",action="store_true");a.add_argument("--archive",type=Path)
 for m in ("lint","stock"):
  a=sub.add_parser(m)
  for k in ("dest","result","pinned-base-repo"):a.add_argument("--"+k,type=Path,required=True)
  for k in ("max-seconds","cap-mib","start-mib"):a.add_argument("--"+k,type=int,required=True)
  if m=="stock":
   a.add_argument("--warm-fc",type=Path,required=True)
   a.add_argument("--confirm-standalone-warm-stock",action="store_true")
 return p.parse_args()

if __name__=="__main__":
 a=parser()
 if a.mode=="prepare":prepare(a)
 else:use(a)
