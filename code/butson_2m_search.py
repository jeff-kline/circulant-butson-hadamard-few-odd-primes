"""Exhaustive search for circulant BH(n, h), h = 2^b, small n (first entry normalised to 1).
Controls: n = 2, 4, 8 must be found.  Targets (Theorem B1): n = 6, 10 must be empty.
Exact arithmetic: exponents mod h; a sum of h-th roots (h = 2^b) vanishes iff the exponent
histogram is invariant under +h/2 (antipodal pairing), which is tested exactly.
Replay: python -I butson_2m_search.py > butson_2m_search.log
"""
import numpy as np, itertools, sys

def search(n, h, chunk=1 << 20):
    total = h ** (n - 1)
    found = 0; first = None
    half = h // 2
    for start in range(0, total, chunk):
        idx = np.arange(start, min(start + chunk, total), dtype=np.int64)
        seq = np.zeros((len(idx), n), dtype=np.int8)
        x = idx.copy()
        for j in range(1, n):
            seq[:, j] = x % h; x //= h
        alive = np.ones(len(idx), dtype=bool)
        for s in range(1, n // 2 + 1):
            sub = seq[alive]
            if len(sub) == 0: break
            d = (sub - np.roll(sub, -s, axis=1)) % h          # exponents of a_k * conj(a_{k+s})
            ok = np.ones(len(sub), dtype=bool)
            for r in range(half):
                ok &= (d == r).sum(axis=1) == (d == r + half).sum(axis=1)
            ids = np.flatnonzero(alive); alive[ids[~ok]] = False
        k = int(alive.sum())
        if k and first is None: first = seq[alive][0].tolist()
        found += k
    return found, first

jobs = [(2, 4), (2, 8), (4, 8), (8, 4), (6, 4), (6, 8), (6, 16), (8, 8), (10, 4), (10, 8)]
for n, h in jobs:
    f, ex = search(n, h)
    print(f"n={n} h={h}: {f} circulant BH rows with a_0=1; example exponents {ex}", flush=True)
