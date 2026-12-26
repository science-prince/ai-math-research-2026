import hashlib, json, os, shutil, subprocess, sys, time
from pathlib import Path
import psutil
sys.path.insert(0, str(Path(__file__).parent/'packet'))
import stage
assert hashlib.sha256(Path(stage.__file__).read_bytes()).hexdigest()=='b496baf3657787a0e7702701534ff839662cc3e50021da2dec63e5184db12a02'
def read_p_tree_guard(cmd,cwd,env,out,seconds,cap,start_min):
 pre=stage.read_headroom()
 if pre<start_min or shutil.disk_usage(out.parent).free<stage.DISK_FLOOR: raise RuntimeError('preflight resource floor')
 out.mkdir()
 verified=out/'base-paths-confirmed-present.txt'
 verified.write_bytes(b'')
 env['OMA_LINT_BASE_FILES']=str(verified)
 cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),*cmd]
 started=time.monotonic(); minav=pre; reason=None; peak=leanpeak=samples=0
 progress=out.parent/'latest-telemetry.json'
 def shape(p):
  root=psutil.Process(p.pid)
  pp=[root,*root.children(recursive=True)]
  rows=[]
  for z in pp:
   try:
    with z.oneshot():
     rows.append((z.pid,z.name(),z.memory_info().rss//1024))
   except (psutil.NoSuchProcess,psutil.ZombieProcess): pass
  return rows
 def persist(state,rows):
  data=dict(state=state,elapsed=round(time.monotonic()-started,6),aggregatePeakKiB=peak,leanPeakKiB=leanpeak,minAvailableKiB=minav,samples=samples,processes=rows,guard=reason)
  temporary=progress.with_suffix('.tmp')
  temporary.write_text(json.dumps(data,sort_keys=True)+chr(10))
  temporary.replace(progress)
 def stop(p):
  if p.poll() is not None:return
  try:
   rp=psutil.Process(p.pid); children=rp.children(recursive=True)
  except psutil.NoSuchProcess:return
  for z in [rp,*reversed(children)]:
   try:z.terminate()
   except psutil.NoSuchProcess:pass
  _,alive=psutil.wait_procs(children,timeout=4)
  for z in alive:
   try:z.kill()
   except psutil.NoSuchProcess:pass
  if p.poll() is None:
   try:p.kill()
   except ProcessLookupError:pass
 with open(out/'stdout.log','wb') as fo,open(out/'stderr.log','wb') as fe:
  p=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=fo,stderr=fe,stdin=subprocess.DEVNULL,start_new_session=True)
  rows=[]
  try:
   while p.poll() is None:
    try:rows=shape(p)
    except psutil.NoSuchProcess:break
    av=stage.read_headroom(); minav=min(minav,av)
    rss=sum(a[2] for a in rows)
    if rows:samples+=1; peak=max(peak,rss)
    leanpeak=max([leanpeak,*[a[2] for a in rows if a[1]=='lean']])
    if time.monotonic()-started>seconds: reason='wallTime'
    elif av<stage.FLOOR: reason='memoryFloor'
    elif shutil.disk_usage(out).free<stage.DISK_FLOOR: reason='diskFloor'
    elif rss>cap: reason='aggregateRSS'
    if reason or samples%10==1: persist('running',rows)
    if reason: stop(p); break
    time.sleep(.5)
  except BaseException:
   stop(p); p.wait(); raise
  rc=p.wait()
 if not samples:reason=reason or 'unobservedProcess'
 persist('exited',[])
 return dict(exitCode=rc,guard=reason,seconds=round(time.monotonic()-started,6),peakAggregateKiB=peak,peakSingleLeanKiB=leanpeak,preflightKiB=pre,minimumHeadroomKiB=minav,observedSamples=samples,monitor='psutil recursive descendants including native timeout groups',stdoutSHA256=hashlib.sha256((out/'stdout.log').read_bytes()).hexdigest(),stderrSHA256=hashlib.sha256((out/'stderr.log').read_bytes()).hexdigest())
stage.guarded=read_p_tree_guard
stage.use(stage.parser())
