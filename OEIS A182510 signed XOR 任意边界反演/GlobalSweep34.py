
import sys,subprocess,hashlib,json,time
exe,W,old=sys.argv[1],int(sys.argv[2]),sys.argv[3]
t=time.monotonic()
run=subprocess.Popen([exe,'26',str(W)],stdout=subprocess.PIPE,text=True)
R={}; Z=[]; last=None
for line in run.stdout:
 fields=line.split()
 if fields[0]=='Z': Z.append(int(fields[1]))
 if fields[0]=='LIMIT':last=int(fields[1])
 if fields[0]=='M':
  w,j,b=map(int,fields[1:])
  p=j%3;s=int(old[w-1])>>p&1
  L=R.setdefault(w,[])
  if b==0:L.append(j)
  if (b^s)==0:L.append(j+(3<<(w-1)))
assert run.wait()==0 and last==(3<<(W-1))-1
sheets=[{0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444},{983038,1572862,2555902,3145726},{49139,380915,933875,1413107,1622003,3145715}]
mods=[6291456,3145728,3145728]
for w in sorted(R):
 R[w].sort()
 count=[sum(n%3==p for n in R[w]) for p in range(3)]
 real=[[n for n in R[w] if n%mods[p] in sheets[p]] for p in range(3)]
 print('W',w,'global',count,'leaf',[len(x) for x in real],'sha',hashlib.sha256(json.dumps(R[w],separators=(',',':')).encode()).hexdigest())
 if w>=W-1:print('PHASE_ONE',w,real[1])
 if w>=W:print('FULL',w,json.dumps(R[w],separators=(',',':')))
print('EXACT_PREFIX',last,Z,'seconds',time.monotonic()-t)
