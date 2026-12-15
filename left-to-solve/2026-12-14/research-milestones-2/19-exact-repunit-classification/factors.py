from math import gcd,prod
from itertools import combinations
N=(5**929-1)//4
ps=sorted([313,17,11489,59,35671,22125996444329,2593,29423041,5096867,6090817323763,1334402673828313149547634216455312875601,233,33409,974401,7099201,397823386118610689,1547355341777494553,431947226814793053965448991778881,33632031931522326531782695489,4177156944967188156130003670858609781761])
def best(p):
 for k in range(4,len(p)+1):
  if (2*929*prod(p[-k:]))**3<=N:continue
  for qs in combinations(reversed(p),k):
   L=2*929*prod(qs)
   t=(N-1)//L-1;s=t%L+1;v=t//L
   if (s*s-4*v)%5==3 and L**3>N:return qs
if __name__=='__main__':
 print('selected',best(ps))
