import subprocess,sys,time,resource
t=time.monotonic()
r=subprocess.run(["./lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean","--stdin"],input=sys.argv[1].encode(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=20)
sys.stdout.buffer.write(r.stdout);sys.stdout.flush()
print("ACTUAL_EXIT=%d WALL=%.6f MAXRSS_KB=%d"%(r.returncode,time.monotonic()-t,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
sys.exit(r.returncode)