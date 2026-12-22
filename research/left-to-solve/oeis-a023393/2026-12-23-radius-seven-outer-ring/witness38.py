#!/usr/bin/env python3
"""Independent exact 38-disk witness from rounded Specht coordinates.
Source: https://www.packomania.com/cci/txt/cci38.txt (round x,y to 1e-4).
Multiply each integer coordinate by 7/10000 for a unit-disk center in R=7.
"""
from itertools import combinations
P = [(-7917, 3264),
     (-6392, 5699),
     (-8551, 463),
     (-4148, 7492),
     (-8223, -2391),
     (-5313, 2050),
     (-3788, 4485),
     (-1436, 8442),
     (-5850, -772),
     (-6969, -4976),
     (-1135, 5585),
     (-2448, 1843),
     (1436, 8442),
     (-4597, -3357),
     (-2985, -979),
     (170, 3026),
     (1738, 5585),
     (-4931, -7001),
     (0, 0),
     (4148, 7492),
     (-2550, -5373),
     (-939, -2995),
     (3043, 3026),
     (-2339, -8238),
     (3061, 153),
     (1885, -2468),
     (6392, 5699),
     (344, -5656),
     (5911, 2867),
     (517, -8548),
     (3193, -5026),
     (5930, -6),
     (4967, -2748),
     (3315, -7896),
     (8433, 1491),
     (5740, -6355),
     (8451, -1382),
     (7519, -4099)]
assert len(P) == len(set(P)) == 38
ns = max(49*(x*x+y*y) for x,y in P)
ds = min(49*((x-u)**2+(y-v)**2) for (x,y),(u,v) in combinations(P,2))
assert ns <= 36*10**8 and ds >= 4*10**8
print('centres',len(P),'unordered pairs',len(list(combinations(P,2))))
print('max squared scaled norm numerator',ns,'/ 100000000')
print('min squared scaled distance numerator',ds,'/ 100000000')
