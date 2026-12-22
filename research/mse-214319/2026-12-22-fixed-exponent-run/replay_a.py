import hashlib
import time
bound = 1 << 19
start=time.monotonic()
p = 1
check=hashlib.sha256()
num=0
for n in range(1, bound+1):
    p *= 7
    middle = (p >> n) & ((1 << n) - 1)
    if middle == 0 and n >= 3:
        raise AssertionError(f"bad n {n}")
    if n >= 3:
        num += 1
        check.update(middle.bit_length().to_bytes(4, "big"))
    if n & (n - 1) == 0 and n >= 1 << 15:
        print(f"n={n} verified={num} hash={check.hexdigest()} elapsed={time.monotonic()-start:.3f}s", flush=True)
