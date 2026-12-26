"""Combine contiguous exact 256-bit checkpoint segments; last coordinate is used.
The Lean proof checks every new combined block; this renderer is untrusted.
"""
import sys
f=open(sys.argv[1]); group=int(sys.argv[2]); limit=int(sys.argv[3]) if len(sys.argv)>3 else None
n=0
while limit is None or n<limit:
 h=f.readline()
 if not h:break
 assert h.startswith('ROW ')
 parts=[]
 for _ in range(2):
  c=int(f.readline()); rr=[f.readline().split() for i in range(c)]
  assert all(len(x)>=2 for x in rr)
  cc=[]
  for i in range(0,len(rr),group):
   ss=rr[i:i+group]
   cc.append([''.join(t[0] for t in ss)]+ss[-1][1:])
  parts.append(cc)
 assert f.readline().strip()=='ENDROW'
 print(h.rstrip())
 for rr in parts:
  print(len(rr))
  for j in rr: print(' '.join(j))
 print('ENDROW')
 n+=1
