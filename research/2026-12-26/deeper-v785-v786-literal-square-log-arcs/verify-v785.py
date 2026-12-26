from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time
R=Path("lts-research-recovery"); T=R/"toolchain"; F=T/"formal-conjectures"; M=F/".lake/packages/mathlib"
B=T/"lean-4.33.1-linux/bin/lean"
base=R/"20261225-deeper-v748-strict/v748-one-literal-real-four-ray-explicit-cast-fixture.lean"
P0,P1,P2=map(Path,["lts-research-recovery/20261225-deeper-v602-split/A023393HighestBandV638.lean","lts-research-recovery/20261226-deeper-v772-log-tangent-lean/LogTangent.lean","lts-research-recovery/20261226-deeper-v782-v783-real-arc-lifts/V782RealArcLifts.lean"])
r0,r1,r2=(p.read_bytes() for p in (P0,P1,P2))
for data,sha0 in zip((r0,r1,r2),("698e5f14059f2372e68562a406e1917b6f9e8da0e31e7b8e1ae475d5f2791f45","d944e6d130e3eff7c6b5989d1a6fdb1b72cae9c30c7b39b22c6f26def7827051","f83b6121f3edebd21fc5176921c147c4c67a86807abd52d35954c641564c7695")):
 assert hashlib.sha256(data).hexdigest()==sha0
s0=r0.decode().split("namespace A023393ClippedCorner",1)[1].split("/-- Coordinate-wise concavity",1)[0]
s0="namespace A023393ClippedCorner"+s0+"\nend\nend A023393ClippedCorner\n"
ss=[z.decode().splitlines() for z in (r1,r2)]
imports=sorted({s for z in ss for s in z if s.startswith("import ")}|{"import Mathlib.Analysis.Convex.SpecificFunctions.Deriv","import Mathlib.Analysis.Convex.Piecewise","import Mathlib.Analysis.Convex.Jensen","import Mathlib.Analysis.SpecialFunctions.ExpDeriv","import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"})
q=("\n".join(imports)+"\n\n"+s0+"\n"+"\n".join(s for z in ss for s in z if not s.startswith("import "))+"\n").encode()+(Path(__file__).resolve().parent/'V785SquareLogRealTail.lean.txt').read_bytes()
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
c=subprocess.run(["nice","-n","19","taskset","-c",str(min(os.sched_getaffinity(0))),"timeout","51s",str(B),"-j","1","--trust=0","-M","3600","-DwarningAsError=true","--stdin"],input=q,env=e,capture_output=True,timeout=55)
o=c.stdout.decode();err=c.stderr.decode()
print(json.dumps(dict(sha=hashlib.sha256(q).hexdigest(),bytes=len(q),preflightKiB=available,exit=c.returncode,elapsed=round(time.perf_counter()-t,6),stdout=o,stderr=err,peakKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),sort_keys=True))
sys.exit(c.returncode)
