
import hashlib,json,subprocess,sys,time
exe,W,LOW=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);s=time.monotonic()
offs=(-13,-12,-2,0,36);
req=[]
for k in range(LOW,W):
 r=min(W-k,6)
 for u in range(1,1<<r,2):
  b=(3*u)<<k
  req.append((k,u,r,b))
idx={b+j for k,u,r,b in req for j in (*offs,1)}
arg='\n'.join(map(str,sorted(idx)))+'\n'
out=subprocess.run([exe],input=arg,text=True,capture_output=True,check=True)
values=dict(tuple(map(int,line.split())) for line in out.stdout.splitlines())
assert values.keys()==idx
records=[]
for k,u,r,b in req:
 mask=(1<<r)-1; M=1<<k
 X,Y=values[b]>>k&mask,values[b+1]>>k&mask
 assert values[b]%M==0 and values[b+1]%M==1
 assert all(values[b+j]%M==0 for j in offs)
 records.append([k,u,r,X,Y,[values[b+j]>>k&mask for j in offs]])
print('DIRECT_RECORDS',json.dumps(records,separators=(',',':')))
print('DIRECT_SUMMARY samples',len(req),'probes',len(idx),'last_time',max(idx),'seconds',time.monotonic()-s,'sha',hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),flush=True)
