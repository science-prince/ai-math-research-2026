"""Integer-only check over all residues. No induction or statistical extrapolation."""
for L in range(17):
 Q=2**(L+1)
 sumsq=0
 for r in range(Q):
  y=r
  c=0
  for _ in range(L):
   c+=y%2
   y=6*(y//4)+(1,2,3,5)[y%4]
  sumsq+=(3*c-2*L)**2
 assert 3*sumsq==(2*L+3)*(Q-2*(-1)**L)
 if L>0:assert 2*sumsq<=5*L*Q
 print(L,Q,sumsq,'ok')
