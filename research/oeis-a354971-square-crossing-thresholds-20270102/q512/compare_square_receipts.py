"""Compare independent exact-replay outputs and derive sharp scalar summaries."""
import re, sys
from fractions import Fraction
from pathlib import Path
PAT=r'q (\d+) last_first (\d+) witness (\d+) max_prior (\d+) unobserved (\d+)'
def load(name):
    t=Path(name).read_text()
    final=next(s for s in t.splitlines() if s.startswith('final '))
    digest=next(s for s in t.splitlines() if s.startswith('first_witness_digest '))
    tab=[tuple(map(int,m.groups())) for m in re.finditer(PAT,t)]
    assert [a[0] for a in tab]==list(range(1,len(tab)+1))
    assert all(r==0 and (q-1)**2<m<=q*q and s>0 for q,s,m,_,r in tab)
    assert 'missing 0 violations 0' in final
    return final,digest,tab
f,h,tab=load(sys.argv[1]); assert (f,h,tab)==load(sys.argv[2])
a=[(q,t,m,p+1) for q,t,m,p,r in tab if q>=4]
rat=max(a,key=lambda x: Fraction(x[3],x[0]**2))
lin=max(a,key=lambda x: Fraction(x[3]-x[0]**2,x[0]))
absmax=max(a,key=lambda x:x[3]-x[0]**2)
assert all(H<=4*q*q and H<=q*q+4*q for q,_,_,H in a)
print('two exact replay receipts match')
print(f);print(h);print('rows=',len(a),'covered_values=',len(tab)**2-9)
for label, z in [('largest threshold ratio',rat),('largest linear coefficient',lin),('largest absolute delay',absmax)]:
    q,t,m,H=z
    print(label, f'q={q} index={t} witness={m} threshold={H} H/q^2={Fraction(H,q*q)} delta/q={Fraction(H-q*q,q)}')
print('endpoint',a[-1])
