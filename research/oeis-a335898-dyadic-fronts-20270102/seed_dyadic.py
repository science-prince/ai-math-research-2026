#!/usr/bin/env python3
"""Self-contained small receipt for the finite seeds, using exact integers."""
a=[0,1,1]
for n in range(3,129):
    a.append(a[(n-1)//a[n-1]]+a[(n-2)//a[n-2]])
assert a[13:15]==[3,4] and all(x>=4 for x in a[14:])
assert a[28:32]==[4,5,5,4]
assert a[109:112]==[8,7,7] and a[112:128]==[8]*16
for n in (13,14,28,29,30,31,109,110,111,112,127,128):
    print(n,a[n])
print('DYADIC_SEED_EXIT0')
