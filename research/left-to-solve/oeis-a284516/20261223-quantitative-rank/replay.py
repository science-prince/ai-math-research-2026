"""Independent window-based checks, including exact return-word count.

The complete graph is rebuilt by graph.cpp. These tests do not read its
states, edges, path certificates, power vectors, or transition functions.
"""
from decimal import Decimal, localcontext
from random import Random


def lawful_next(past, c):
    d = int(c)
    # All previously placed occurrences closer than the required gap.
    if c in past[max(0, len(past)-d):]:
        return False
    # Each occurrence whose right partner is due now must instead have
    # its matching left partner unless the new digit is the same.
    for i in range(max(0, len(past)-10), len(past)):
        p = int(past[i])
        if i+p+1 == len(past) and past[i] != c:
            j = i-p-1
            if j < 0 or past[j] != past[i]:
                return False
    return True


def counter_state(past):
    """Derived from a literal suffix without the C++ bit representation."""
    out = []
    for d in range(10):
        c = str(d)
        i = past.rfind(c)
        a = len(past)-i
        r = d+1
        if i < 0 or r < a:
            out.append(None)
        else:
            j = i-r
            out.append((a, j < 0 or past[j] != c))
    return tuple(out)


def step(state, c):
    d = int(c)
    for e, s in enumerate(state):
        if s and s[1] and s[0] == e+1 and d != e:
            return None
    s = state[d]
    if s and s[0] < d+1:
        return None
    ans = [(t[0]+1, t[1]) if t and t[0]<e+1 else None
           for e, t in enumerate(state)]
    ans[d] = (1, s is None)
    return tuple(ans)


def read(past, labels):
    for c in labels:
        assert lawful_next(past,c), (past,c)
        past = (past+c)[-20:]
    return past


zero = '0'*20
Z = counter_state(zero)
assert counter_state('1') == counter_state(read(zero,'1'))
coreChecks = 0
seen = set()
rng = Random(0x284516)
for initial in ('', '1', zero):
    for _ in range(350):
        past = initial
        for i in range(100):
            prior = counter_state(past)
            good = []
            for c in '0123456789':
                got = step(prior,c)
                assert (got is not None) == lawful_next(past,c)
                if got is not None:
                    assert got == counter_state((past+c)[-20:])
                    good.append(c)
                coreChecks += 1
            seen.add(past)
            if not good:
                break
            past = (past+rng.choice(good))[-20:]
print('independent suffix-vs-countdown checks',coreChecks,'distinct literal histories',len(seen))


def return_words(n):
    # If a nonzero d is written at j, age at the endpoint is n-j;
    # ages <=d+1 prevent the zero state. The last two must be zeros.
    acc = []
    checked = 0

    def dfs(past, word):
        nonlocal checked
        j = len(word)
        if j == n:
            assert counter_state(past) == Z
            acc.append(word)
            return
        for d in range(10 if j < n-2 else 1):
            if d and n-j <= d+1:
                break
            c = str(d)
            checked += 1
            if lawful_next(past,c):
                dfs((past+c)[-20:], word+c)
    dfs(zero,'')
    assert len(set(acc)) == len(acc)
    return acc,checked


w15,p15 = return_words(15)
w16,p16 = return_words(16)
assert len(w15) == 620 and len(w16) >= 624
print('literal return words: 15',len(w15),'16',len(w16),'checked edges',p15+p16)

# Direct construction/extraction tests with actual allowed zero cycles.
# The C++ radii permit pairs of lengths 0..23 and 0..25. Assign distinct
# loop tags to ALL pairs, and test the inverse even when a payload ends
# in zeros (an ambiguity if the two lengths aren't recorded).
lookup = {w16[la*26+lb]:(la,lb) for la in range(24) for lb in range(26)}
assert len(lookup) == 624
choices = [w for w in w16 if w.startswith('1')]
assert choices, 'a tag loop also serves as a nonzero route'
nonzero = choices[0]
liveTests, parser = 0, 0
for i, (tag, (la,lb)) in enumerate(lookup.items()):
    assert counter_state(read(zero,tag)) == Z
    for _ in range(16):
        l = '' if la==0 else str(rng.randrange(1,10))+''.join(str(rng.randrange(10)) for _ in range(la-1))
        w = str(rng.randrange(1,10))+''.join(str(rng.randrange(10)) for _ in range(rng.randrange(25)))
        r = ''.join(str(rng.randrange(10)) for _ in range(lb))
        raw = tag + '0'*rng.randrange(30) + l+w+r
        start, stop = lookup[raw[:16]]
        cut = raw[16:].lstrip('0')
        assert cut[start:len(cut)-stop] == w
        parser += 1
    # Full permitted bridge (representative viable contexts). Here choose
    # a=b=Z and w one or more nonzero return words, and u=after 1.
    cycles = nonzero * (1+i%6)
    padding = 113 - len(nonzero) - 16 -20
    bridge = nonzero+tag+'0'*padding+cycles+'0'*19+'1'
    assert len(bridge) == len(cycles)+113
    assert counter_state(read(zero,bridge)) == counter_state('1')
    liveTests += 1
print('all length tags',len(lookup),'parser fixtures',parser,'full valid bridges',liveTests)

with localcontext() as c:
    c.prec=50
    slo=Decimal(1594684810511)/663861357540
    shi=Decimal(2693769444592)/1121406173017
    assert Decimal('2.4021352') < slo < shi < Decimal('2.4021355')
    g1=Decimal(10).ln()/shi.ln()
    g2=Decimal(10).ln()/slo.ln()
    assert Decimal('2.62744') < g1 < g2 < Decimal('2.62745')
    print('explanatory growth exponent',f'{g1:.10f}','..',f'{g2:.10f}')
