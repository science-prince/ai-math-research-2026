from pathlib import Path
import time,resource,subprocess,os
os.chdir(Path(__file__).resolve().parent)
os.environ["LEAN_PATH"]="."
t=time.time()
with open("Verify.log","w") as out:
 r=subprocess.run(['bash','verify.sh'],stdout=out,stderr=subprocess.STDOUT)
 print(f'exit={r.returncode} elapsed={time.time()-t:.3f} s maxrss={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB',file=out)
if r.returncode:exit(1)
t=time.time()
with open("Replay.log","w") as out:
 r=subprocess.run(['leanchecker','-v','PerfectCuboidBound'],stdout=out,stderr=subprocess.STDOUT)
 print(f'exit={r.returncode} elapsed={time.time()-t:.3f} s',file=out)
if r.returncode:exit(1)
