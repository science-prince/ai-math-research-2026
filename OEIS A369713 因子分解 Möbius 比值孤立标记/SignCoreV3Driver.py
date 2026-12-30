import os,subprocess,time,sys
base=open(sys.argv[1], encoding='utf-8').read()
exe=os.environ.get('LEAN','lean')
start=time.time()
for i in range(0,643,16):
    count=min(16,643-i)
    code=(base+f'\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem chunk{i} : (List.range\' {i} {count}).all verifyRow = true := by decide +kernel\n#print axioms chunk{i}\n').encode()
    fd=os.memfd_create('leanverify');os.write(fd,code);os.lseek(fd,0,0)
    t=time.time()
    try:
      r=subprocess.run([exe,f'/proc/self/fd/{fd}'],pass_fds=[fd],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired:
      print('RANGE',i,i+count-1,'TIMEOUT',flush=True);sys.exit(124)
    finally:os.close(fd)
    ax=[s for s in r.stdout.splitlines() if 'axiom' in s]
    print('RANGE',i,i+count-1,'EXIT',r.returncode,'seconds',round(time.time()-t,3),'AUDIT',ax,flush=True)
    if r.returncode or len(ax)!=1 or 'sorryAx' in ax[0]:
      print(r.stdout,r.stderr,flush=True);sys.exit(1)
print('ALL643 EXIT0 elapsed',time.time()-start,flush=True)
