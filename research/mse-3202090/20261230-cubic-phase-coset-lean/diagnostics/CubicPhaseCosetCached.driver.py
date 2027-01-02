import subprocess, sys, time, resource
t=time.monotonic()
try:
    p=subprocess.run(["./lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean","--stdin"], input=sys.argv[1].encode(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=18)
    rc=p.returncode
    out=p.stdout
except subprocess.TimeoutExpired as e:
    rc=124
    out=e.stdout or b""
sys.stdout.buffer.write(out);sys.stdout.flush()
u=resource.getrusage(resource.RUSAGE_CHILDREN)
print("ACTUAL_EXIT=%d WALL=%.6f USER=%.6f SYSTEM=%.6f MAXRSS_KB=%d"%(rc,time.monotonic()-t,u.ru_utime,u.ru_stime,u.ru_maxrss))
sys.exit(rc if rc>=0 else 128-rc)