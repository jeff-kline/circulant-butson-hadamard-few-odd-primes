# Census: which lengths n = 2^a m <= LIMIT (a>=3, m powerful, >=2 distinct odd primes,
# two-squares gate) does the coset-count criterion (Proposition 6.1) exclude?
import math, sys
from sympy import factorint, n_order, totient
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7

def bad(l, n, p):
    nl = n
    while nl % l == 0: nl //= l
    return n_order(l, nl) == n_order(l, nl // p)

def excluded_by(n, fac):
    a = fac.get(2, 0)
    for p, e in fac.items():
        if p == 2 or e < 2: continue
        N = n // p
        B, D = 1, 1
        for l, c in fac.items():
            if l == p: continue
            if bad(l, n, p):
                B *= l**c
                if l == 2: D = 2
        E = totient(p**(e-1))
        logup = math.log(B / D) + math.log(p) / E
        smax = math.floor(math.exp(logup) * (1 + 1e-12))
        lower = p * int(totient(N)) / (2 * N * (1 - 1 / p**2))
        smin = math.ceil(lower - 1e-12)
        if smax < smin:
            return p
    return None

cands = []
for a in range(3, 24):
    d = 2**a
    if 9 * 25 * d > LIMIT: break
    for m in range(9 * 25, LIMIT // d + 1, 2):
        fac = factorint(m)
        if len(fac) < 2 or min(fac.values()) < 2: continue
        if any(q % 4 == 3 and c % 2 for q, c in fac.items()): continue
        n = d * m
        f = dict(fac); f[2] = a
        cands.append((n, a, fac, excluded_by(n, f)))
surv = [c for c in cands if c[3] is None]
print(f"candidates (a>=3, m powerful, >=2 odd primes, two-squares gate, n<={LIMIT}): {len(cands)}")
print(f"excluded by coset-count criterion: {len(cands) - len(surv)}")
print(f"survivors: {len(surv)}")
for n, a, fac, _ in surv[:60]:
    print(n, a, dict(fac))
