import hashlib
import time
bound=1 << 20
start=1 << 19
t0=time.monotonic()
power = 7 ** (start-1)
mask = (1 << (2*(start-1))) - 1
stamp=hashlib.sha256()
min_over=None
argmins=[]
for n in range(start,bound+1):
    power *= 7
    mask = (mask << 2) | 3
    low = power & mask
    length=low.bit_length()
    assert length > n, (n, length)
    over=length-n
    if min_over is None or over<min_over:
        min_over=over
        argmins=[n]
    elif over==min_over:
        argmins.append(n)
    stamp.update(length.to_bytes(4,'big'))
    if n in (start,(3 << 18),bound):
        print(f'{n} verified={n-start+1} min_margin_bits={min_over} inputs_at_min={argmins[:10]} lowest_count={len(argmins)} hash={stamp.hexdigest()} elapsed={time.monotonic()-t0:.3f}s',flush=True)
