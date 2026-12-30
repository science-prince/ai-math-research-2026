import resource,subprocess,sys,time
cmd=["./lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean","--threads=1","--profile","--stdin"]
t=time.monotonic()
try:
 p=subprocess.run(cmd,input=sys.argv[1].encode(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=26)
 sys.stdout.buffer.write(p.stdout); sys.stdout.flush()
 rc=p.returncode
except subprocess.TimeoutExpired as e:
 sys.stdout.buffer.write(e.stdout or b""); sys.stdout.flush()
 rc=124
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print("ACTUAL_EXIT=%d WALL=%.6f USER=%.6f SYSTEM=%.6f MAXRSS_KB=%d"%(rc,time.monotonic()-t,u.ru_utime,u.ru_stime,u.ru_maxrss))
sys.exit(rc if rc>=0 else 128-rc)