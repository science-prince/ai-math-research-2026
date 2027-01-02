import sys,json,hashlib,subprocess,time,termios
T=termios.tcgetattr(0); T[3]&=~(termios.ICANON|termios.ECHO); termios.tcsetattr(0,termios.TCSANOW,T)
print("READY.json-lines",flush=True)
parts=[]
for ln in sys.stdin:
 j=json.loads(ln)
 if "s" in j: parts.append(j["s"])
 else: break
b="".join(parts).encode()
print("BYTES=",len(b)," SHA256=",hashlib.sha256(b).hexdigest(),sep="",flush=True)
subprocess.run([sys.argv[1],"--version"],check=True)
stamp=time.monotonic_ns()
p=subprocess.run(["timeout","--kill-after=1s","59s",sys.argv[1],"--threads=2","--stdin"],input=b,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print("ELAPSED_NANOSEC="+str(time.monotonic_ns()-stamp),flush=True)
sys.stdout.buffer.write(p.stdout);sys.stdout.flush()
print("LEAN_RAW_BYTES="+str(len(p.stdout))+" LEAN_RAW_SHA256="+hashlib.sha256(p.stdout).hexdigest(),flush=True)
print("ACTUAL_EXIT="+str(p.returncode),flush=True)
sys.exit(p.returncode)
