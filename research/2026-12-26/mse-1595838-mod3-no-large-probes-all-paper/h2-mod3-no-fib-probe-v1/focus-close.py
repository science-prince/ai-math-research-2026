"""Close every conservative gap in the hash-pinned rank-only baseline; no Lean."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from math import isqrt,lcm,gcd,prod
from functools import lru_cache
from argparse import ArgumentParser
import json,heapq,sys
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(10000)
D=Path(__file__).resolve().parent
H=lambda b:sha256(b).hexdigest()
script=(D/'rational-replay.py').read_bytes(); assert H(script)=='fd2e11737636fc5325a56e065e0cfbdddb1477e7110d8a313d1abf2263fe56bc'
raw=(D/'ALL.actual.json').read_bytes();assert H(raw)=='b87b1382f6b82f5277ad3c94736045f0e5118617d3f75ccd109c50c88d37222b'
base=json.loads(raw);G=base['grid']; exact_base=Fraction(*base['ratioLower'])
assert [base[k] for k in ('sampleCount','positiveCount','nStep')]==[9001,8983,3] and len(base['insufficient'])==18
source=script.decode().split("ap=ArgumentParser();ap.add_argument('mode'",1)[0]
env={'__file__':str(D/'rational-replay.py')};exec(compile(source,'rational-replay-preamble','exec'),env)
assert env['GRID']==G and env['RLOW']==exact_base
small0=env['small_ranks'];divs=env['divisors'];rps=env['index_factors']
assert small0=={int(k):v for k,v in base['smallRanks'].items()}
points=sorted(n for n,w,e in base['insufficient']);assert all(n%3==0 and (n+1)%40==0 for n in points)
need=set(r for n in points for r in divs(n+1))
need.update(t//q for t in tuple(need) if t>32 for q in rps(t))
# Independent reconstruction of all large Fibonacci inputs required by this audit:
# use the simple iterative sequence, not the baseline fast-doubling routine.
a,b=0,1; F={}
for i in range(max(need)+1):
    if i in need:F[i]=a
    a,b=b,a+b
assert set(F)==need and all(F[d]==env['fib'](d)[0] for d in F)

def prime_catalog(C,increase):
    primes={p for p in range(2,C+1) if all(p%t for t in range(2,isqrt(p)+1))};cat=dict(small0)
    if increase:
        for p in sorted(primes):
            a,b=0,1
            for i in range(1,p+2):
                a,b=b,(a+b)%p
                if a==0:
                    if p in cat:assert cat[p]==i
                    cat[p]=i;break
            else:raise AssertionError(p)
    return primes,cat

def ratios(C,learnRanks):
    primes,cat=prime_catalog(C,learnRanks); wheel=prod(primes);wr={}
    for p,r in cat.items():wr.setdefault(r,[]).append(p)
    def K(m):
        selected=sorted(p for p,r in cat.items() if m%r==0); w=Fraction(1)
        for p in selected:w*=Fraction(p-1,p)
        return w,selected
    @lru_cache(None)
    def factor(r):
        b,d=divmod(F[r],lcm(*(F[r//p] for p in rps(r))));assert d==0
        stripped=[]
        for p in sorted(wr.get(r,[])):
            e=0
            while b%p==0:b//=p;e+=1
            assert e>=1;stripped.append([p,e])
        if r%2:step,classes=4*r,((1,1),(2*r-1,-1))
        elif r%4==2:step,classes=r,((1,1),)
        else:step,classes=2*r,((1,1),(r-1,-1))
        options=[]
        for c,sg in classes:heapq.heappush(options,(c,c,sg))
        w=G;prefix=1;k=0
        while options:
            p,c,sg=heapq.heappop(options);heapq.heappush(options,(p+step,c,sg))
            if p<2:continue
            if p>b:break
            if p in cat or (p not in primes and gcd(p,wheel)>1) or (1 if p%5 in (1,4) else -1)!=sg:continue
            if prefix*p>b:break
            prefix*=p;w=w*(p-1)//p;k+=1
        return w,dict(rank=r,modulus=step,residueSignedClasses=classes,probableCandidatesNotAssumedPrime=True,
          budgetSHA256=H(str(b).encode()),strippedKnown=stripped,numberAdmitted=k,
          prefixProductSHA256=H(str(prefix).encode()),gridLower=w)
    def cover(n):
        low,wL=K(n+1);up,wU=K(n);a=G*low.numerator//low.denominator;rows=[]
        for r in divs(n+1):
            if r>32:
                f,data=factor(r);a=a*f//G
                data=dict(data);data['strippedKnown']=list(data['strippedKnown']);rows.append(data)
        lower=Fraction(a,G);gap=exact_base*lower-up
        return dict(n=n,lowerGridWeight=a,upperWeight=[up.numerator,up.denominator],gap=[gap.numerator,gap.denominator],
          establishedForward=gap>0,refinedRankRestrictions=True,knownLowerPrimeRanks=[[p,cat[p]] for p in wL],knownUpperPrimeRanks=[[p,cat[p]] for p in wU],
          refinedSievePrimeCutoff=C,learnRanksThrough=(C if learnRanks else 0),hardRowRankDataSHA256=H((json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n').encode()),
          newRankCatalogueEntries=[[p,r] for p,r in sorted(cat.items()) if p not in small0 and ((n+1)%r==0 or n%r==0)])
    return cover
plain=ratios(13,False); out=[plain(n) for n in points]; remain=[z['n'] for z in out if not z['establishedForward']]
assert remain==[21279,24639]
last=[ratios(97,False)(21279),ratios(251,True)(24639)];assert all(x['establishedForward'] for x in last)
assert set(points)=={z['n'] for z in out if z['establishedForward']}|{z['n'] for z in last}
result=dict(scope='Exact finite arithmetic and paper rank-bound derivation; not additional strict Lean.',initialReceiptSHA=H(raw),
    originalN=9001,initiallyPositive=8983,initialGaps=points,allInitialGapsHaveNPlus1Multiple40=True,
    refinements=out,strongerClosingCertificates=last,finalPositive=8983+sum(z['establishedForward'] for z in out)+len(last),
    directLargeFibonacciModularProbeCount=0,positiveDirection='totient(F(n+1)) > totient(F(n))')
assert result['finalPositive']==9001
parser=ArgumentParser();parser.add_argument('--compare',action='store_true'); opt=parser.parse_args()
js=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();p=D/'FOCUS.actual.json'
if opt.compare:assert p.read_bytes()==js
else:p.open('xb').write(js)
print('Exact entire residue class arithmetic positive',result['finalPositive'],'/',result['originalN'], 'original gaps all n+1 multiple of 40;',
      'final margins',[(z['n'],z['gap'],z['newRankCatalogueEntries']) for z in last],H(js))
