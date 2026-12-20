"""Independently replay the 737-block compatible extensions of verify.py.
All witnesses are literals; no optimizer or random input is used.
"""
from verify import F,e,D,IDs,V,perms,rows,pool,allS,skeleton,orb,pts,mask
from itertools import combinations
from collections import Counter
from math import comb
add=[[7918979075,4054457516067,4054451242496,4059147272192,4160750105,2130370888257,4228005892,76640452616,2130849042436,17737543844128,2168992039936,7150986330368],[4054450176035,4054449669632,4059147010048,2130370895881,2130840716290,2168960057344,7918848011,7918878832,4164944449,553916567684,2478061912352,17806263320832],[4054449389603,4054449669632,2130312168513,2132451336196,4057268748288,2139968765952,7918848011,4232053249,557674790960,1382308446336,4160754052,22063112781856],[7918848067,4160750105,4160897092,557674676360,7150986330368,1382308446240,4054449127971,4054466432000,2130304172041,4059147796480,2130841714690,2139036321792],[7918848011,4164944641,4054449389603,7985954928,72880226380,4054449669632,4059147796480,1241111461920,2130312168001,11552790937856,2164663780356,2147754182656],[7918848011,7918878832,4164960769,17806263320832,72880230468,4951963074944,4054449127971,4054466432000,2130370904129,2130438131716,4059147796480,2139969028096],[4054449651747,7918848011,4164944641,7985954928,72880226380,4054457533952,4059147010048,1241111461920,2130308104257,11552790937856,2130438522884,2139968504832]]
P=[tuple(i for i,p in enumerate(V) if p[0]==k) for k in range(3)]
def counts(B):
 return tuple((B&mask(p)).bit_count() for p in P)
stars={}
for small in [1,2]:
 A=[mask(T) for T in combinations(P[small],5)]
 st=[a for a in A if len(orb(a))==9]
 fr=[a for a in A if len(orb(a))==27]
 assert len(st)==18 and len(fr)==108
 assert len({orb(a)[0] for a in st})==2
 assert len({orb(a)[0] for a in fr})==4
 for a in st:
  stars[a]={a|(1<<v) for v in range(45) if v not in P[small]}
targets=set().union(*stars.values())
assert len(stars)==36 and len(targets)==1296 and not(targets&allS)
for (i,j),prior,extras in zip(IDs,rows,add):
 S=skeleton(D[i],D[j])
 B=set().union(S,*(set(orb(pool[k])) for k in prior))
 assert len(B)==413 and len(S)==35
 assert len(extras)==12
 new={q for b in extras for q in orb(b)}
 assert len(new)==324 and not (new&B)
 assert all(b.bit_count()==9 and len(orb(b))==27 for b in extras)
 for b in new:
  assert len([a for a in stars if a&b==a])==1
 B|=new
 assert len(B)==737 and max((a&b).bit_count() for a,b in combinations(B,2))==5
 sixes=Counter(mask(T) for b in B for T in combinations(tuple(pts(b)),6))
 assert len(sixes)==61908 and set(sixes.values())=={1}
 assert (allS|targets)<=set(sixes)
 for a,targets_a in stars.items():
  assert len([b for b in B if b&a==a])==10
  assert all(sixes[c]==1 for c in targets_a)
 for b in B:
  assert all(q in B for q in orb(b))
 print(f'{i},{j}: blocks={len(B)} pairs={comb(len(B),2)} max_intersection=5 sixes={len(sixes)} invariant_sixes={len(allS)} small_star_sixes={len(targets)} profile={dict(sorted(Counter(counts(b) for b in B).items()))}')
