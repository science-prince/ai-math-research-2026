"""Independent arithmetic test, no use as a Lean proof. Run with selfcontrol."""
from pathlib import Path
from fractions import Fraction
import json
from collections import Counter
from time import monotonic

def g(a):return (4*a+2)//3
def first(c):
 for j in range(1,401):
  if c%3==0:return j
  c=g(c)
 raise ValueError('No hit before cutoff')
def check(c):
 x=Fraction(c);v=Fraction(4,3);a=c;left=Fraction(c+1);right=Fraction(c+2);scale=Fraction(1)
 for j in range(400):
  x=v*(-(-x//1));lo=left*scale/3;hi=right*scale/3
  mins=-(-(lo-Fraction(1,4))//1);maxs=(hi+Fraction(1,4))//1
  if x.denominator==1:
   assert mins>maxs and x>c and j+1==first(c) and a%3==0
   return
  assert mins==maxs and a%3!=0
  left=max(left,(3*mins-Fraction(3,4))/scale);right=min(right,(3*mins+Fraction(3,4))/scale)
  a=g(a);scale*=v
  assert left*scale==a+1 and right*scale==a+2
 raise AssertionError(c)

def run():
 start=monotonic();out={'rational_window_count':0,'cohorts':[], 'depth_counts':[]};total=3**13
 for c in range(1,4097):check(c);out['rational_window_count']+=1
 for r in (2,3):
  counts=Counter();mx=0;record=None
  for i in range(total):
   n=27*i+r;c=3*n+1;k=first(c);counts[k]+=1
   if k>mx:mx=k;record=n
   if i<500:check(c);out['rational_window_count']+=1
   if i%3==1:assert k==5
   elif r==2 and i%3==0:assert k==1+first(81*(4*(i//3))+10)
   else:
    s={(2,2):718,(3,2):730,(3,0):47}[r,i%3]
    assert k==5+first(1024*(i//3)+s)
   if i+1 in {3**t for t in range(14)}:
    t=next(t for t in range(14) if 3**t==i+1)
    surv=sum(ct for v,ct in counts.items() if v>4+t)
    assert surv==2**t
    out['depth_counts'].append([r,t,i+1,surv])
  out['cohorts'].append(dict(r=r,count=total,max_n=27*(total-1)+r,max_steps=mx,first_record_n=record,histogram=dict(sorted(counts.items()))))
 print([(c['count'],c['max_n'],c['max_steps'],c['first_record_n']) for c in out['cohorts']],out['rational_window_count'],monotonic()-start)
 Path('experiments.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':run()
