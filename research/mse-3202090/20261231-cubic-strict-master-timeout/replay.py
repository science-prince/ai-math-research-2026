import hashlib,resource,subprocess,sys,time
from pathlib import Path
import os
lean=os.environ.get("LEAN","lean")
here=Path(__file__).resolve().parent
common=(here/"common.lean.txt").read_text(encoding="utf-8")
direct=(here/"direct.suffix.lean.txt").read_text(encoding="utf-8")
reuse=(here/"reuse.suffix.lean.txt").read_text(encoding="utf-8")
ending=(here/"ending.lean.txt").read_text(encoding="utf-8")
checks={
 "setup":(47669,"265ae333c88d9258bbb0665f300661f3f0cb8abe1c70980ff757b44e696c1bcc"),
 "direct":(49750,"14138588e52ae2c03e7ecce9d88cefd14289083e564804619e20b75512f8c2eb"),
 "reuse":(49902,"b98fdff451b4e4919132bb9c2316f9c3d5674159305653035b4a0f082287072f")
}
overall=0
for tag,suffix in [("setup",""),("direct",direct),("reuse",reuse)]:
  b=(common+suffix+ending).encode("utf-8")
  bh=hashlib.sha256(b).hexdigest()
  assert (len(b),bh)==checks[tag]
  print("INPUT %s SHA256=%s BYTES=%d"%(tag,bh,len(b)),flush=True)
  t0=time.monotonic()
  start=resource.getrusage(resource.RUSAGE_CHILDREN)
  p=subprocess.run(["timeout","--signal=TERM","--kill-after=1s","16s",lean,"--threads=1","--stdin"],input=b,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=False)
  stop=resource.getrusage(resource.RUSAGE_CHILDREN)
  print("STATUS %s WALL=%.9f USER=%.6f SYSTEM=%.6f EXIT=%d RAW_SHA256=%s RAW_BYTES=%d CHILD_MAXRSS_SO_FAR_KB=%d"%(tag,time.monotonic()-t0,stop.ru_utime-start.ru_utime,stop.ru_stime-start.ru_stime,p.returncode,hashlib.sha256(p.stdout).hexdigest(),len(p.stdout),stop.ru_maxrss),flush=True)
  sys.stdout.buffer.write(p.stdout);sys.stdout.flush()
  overall=overall or p.returncode
  if tag=="setup" and p.returncode: break
sys.exit(overall)
