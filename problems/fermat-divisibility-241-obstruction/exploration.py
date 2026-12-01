import json, math
from pathlib import Path
from datetime import datetime, timezone, timedelta
import sympy as s
ROOT = Path(__file__).resolve().parent
CASE = ROOT
rows=[]
for q in s.primerange(3,10000):
    q=int(q)
    if q==241 or math.gcd(241,q-1)!=1:
        continue
    period=math.lcm(int(s.n_order(241,q)),int(s.n_order(241,q-1)),4)
    if period>20000:
        continue
    bad=[]
    for r in range(1,period,4):
        if pow(16*pow(241,r,q),4,q)==1 and pow(2,16*pow(241,r,q-1),q)!=1:
            bad.append(r)
    if bad:
        rows.append({'q':q,'period':period,'bad':bad,'density_within_1_mod_4':len(bad)/(period//4)})
rows.sort(key=lambda x:(x['period'],x['q']))
(CASE/'numeric-exploration.json').write_text(json.dumps(rows,indent=2),encoding='utf-8')
print(json.dumps(rows[:30],indent=2))
