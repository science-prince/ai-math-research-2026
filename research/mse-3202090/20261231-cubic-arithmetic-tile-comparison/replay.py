import hashlib,json,subprocess,time,sys
lean="./lts-research-recovery/toolchain/lean-4.33.1-linux/bin/lean"
for name,src in zip(["arith","original"],sys.argv[1:]):
 d=src.encode(); st=time.monotonic()
 print("CASE",name,"SHA256",hashlib.sha256(d).hexdigest(),len(d),flush=True)
 p=subprocess.run(["timeout","--kill-after=1s","10s",lean,"--threads=1","--stdin"],input=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 print(p.stdout.decode(errors="replace"),end="",flush=True)
 print("ELAPSED",f"{time.monotonic()-st:.6f}","EXIT",p.returncode,flush=True)
