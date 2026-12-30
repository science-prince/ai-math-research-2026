# First-quadrant packed row recurrence with exact axis reflection.
import sys,time
N=int(sys.argv[1]);a=[0]*(N+3);a[0]=1;guards={};switches={};bad=[];clk=[];s=time.monotonic()
for t in range(N+1):
 if t>=27:
  x,y=(a[3]>>4)&1,(a[2]>>5)&1;c=(a[0]>>1)&1
  if t&1:switches[(x,y)]=switches.get((x,y),0)+1
  else:
   u,v,w,l=(a[4]>>4)&1,(a[3]>>5)&1,(a[2]>>6)&1,(a[1]>>5)&1
   k=(u,v,w,l);guards[k]=guards.get(k,0)+1
   if u==v and u+w+l>1:bad.append((t,k))
  if c!=(t%4 in (1,2)):clk.append((t,c))
 if t%1000==0 or t==N:print(t,'guard',guards,'switch',switches,'bad',bad[:5],'clock',clk[:5],'elapsed',round(time.monotonic()-s,2),flush=True)
 if t==N:break
 z=[0]*(t+3);a.append(0)
 for j in range(t+2):
  C=a[j];E=C>>1;W=(C<<1)|(E&1);U=a[j+1] if j+1<len(a) else 0;D=a[j-1] if j else U
  z[j]=((E^W)&~(U|D))|((U^D)&~(E|W))|(E&W&U&D)|(C&~(E|W|U|D))
 a=z
