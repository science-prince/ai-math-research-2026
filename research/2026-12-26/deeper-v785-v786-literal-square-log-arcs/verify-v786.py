from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time
R=Path("lts-research-recovery"); T=R/"toolchain"; F=T/"formal-conjectures"; M=F/".lake/packages/mathlib"
B=T/"lean-4.33.1-linux/bin/lean"
base=R/"20261225-deeper-v748-strict/v748-one-literal-real-four-ray-explicit-cast-fixture.lean"
here=Path(__file__).resolve().parent
arg726=Path("lts-research-recovery/20261226-deeper-v762-sextic-gate-corpus/V762SexticGateCorpus.lean").read_bytes()
assert hashlib.sha256(arg726).hexdigest()=="c536c57518249708eb699e71345d2bbd48ddf3cde066f69571b2145a153731ab"
geometrical=(here/'V785SquareLogGeometry.lean').read_bytes()
assert hashlib.sha256(geometrical).hexdigest()=="debb4eb31bc7e58a61e187fca3860ebb632b987c76a1c1e7a8dbcd0c787572a0"
ss=[z.decode().splitlines() for z in (arg726,geometrical)]
imps=sorted({l for s in ss for l in s if l.startswith("import ")})
E=subprocess.run(["python3",str(here/'generate-literal-square-log.py'),"--lean"],capture_output=True,timeout=15,check=True).stdout
q=("\n".join(imps)+"\n\n"+"\n".join(l for s in ss for l in s if not(l.startswith("import ") or l=="module"))+"\n").encode()+(here/'V786SquareLogLiteralTail.lean.txt').read_bytes()+E
if '--emit' in sys.argv:
 sys.stdout.buffer.write(q);sys.exit(0)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(base)=="b306e570cae7fb4a52646d4cd7fd4ad4cb0002a3584c4f6e8018261c33930b7e"
assert sha(B)=="e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
def head(x):return subprocess.check_output(["git","--no-optional-locks","-C",str(x),"rev-parse","HEAD"],text=True).strip()
assert head(F)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and head(M)=="0df444a360eaa60ab8c11dca51a86af692955474"
P=[F]
for r in json.loads((F/"lake-manifest.json").read_text())["packages"]:
 if r["type"]=="git":
  k=F/".lake/packages"/r["name"]; assert head(k)==r["rev"];P.append(k)
available=next(int(x.split()[1]) for x in Path("/proc/meminfo").read_text().splitlines() if x.startswith("MemAvailable:"))
assert available>=6400000
active=subprocess.check_output(["ps","-eo","comm="],text=True).splitlines()
assert not any(x.strip() in {"lean","lake"} for x in active),"other local Lean active"
overlay=(R/"20261226-deeper-v785-exact-piecewise-overlay").resolve()
assert sha(overlay/"Mathlib/Analysis/Convex/Piecewise.olean")=="502ea2c5f241f4f8697545b1331f37d2b6c4ef5f5490341311409afbe41f4d6f"
e={"PATH":str(B.resolve().parent)+":/usr/bin:/bin","LEAN_PATH":str(overlay)+":"+":".join(str((x/".lake/build/lib/lean").resolve()) for x in P),"LANG":"C.UTF-8","GIT_CONFIG_NOSYSTEM":"1","GIT_TERMINAL_PROMPT":"0"}
t=time.perf_counter()
c=subprocess.run(["nice","-n","19","taskset","-c",str(min(os.sched_getaffinity(0))),"timeout","60s",str(B),"-j","1","--trust=0","-M","3850","-DwarningAsError=true","--stdin"],input=q,env=e,capture_output=True,timeout=65)
o=c.stdout.decode();err=c.stderr.decode()
print(json.dumps(dict(sha=hashlib.sha256(q).hexdigest(),bytes=len(q),preflightKiB=available,exit=c.returncode,elapsed=round(time.perf_counter()-t,6),stdout=o,stderr=err,peakKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),sort_keys=True))
sys.exit(c.returncode)
