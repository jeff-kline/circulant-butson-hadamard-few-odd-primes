"""Exhaustive search for perfect quaternary arrays (group-invariant BH(G,4)) on groups of order 12 and 8.
G = C_a x C_b given by shape; entry at identity normalised to 1.  Exact integer arithmetic on exponents mod 4.
Replay: python -I array12_search.py > array12_search.log
"""
import numpy as np, itertools

def search(shape, chunk=1 << 20):
    n = int(np.prod(shape)); total = 4 ** (n - 1)
    elems = list(itertools.product(*[range(s) for s in shape]))
    pos = {e: i for i, e in enumerate(elems)}
    shifts = []
    for g in elems[1:]:
        perm = [pos[tuple((e[i] + g[i]) % shape[i] for i in range(len(shape)))] for e in elems]
        shifts.append(np.array(perm))
    found = 0; first = None
    for start in range(0, total, chunk):
        idx = np.arange(start, min(start + chunk, total), dtype=np.int64)
        seq = np.zeros((len(idx), n), dtype=np.int8); x = idx.copy()
        for j in range(1, n):
            seq[:, j] = x % 4; x //= 4
        alive = np.ones(len(idx), dtype=bool)
        for perm in shifts:
            sub = seq[alive]
            if len(sub) == 0: break
            d = (sub - sub[:, perm]) % 4
            ok = ((d == 0).sum(1) == (d == 2).sum(1)) & ((d == 1).sum(1) == (d == 3).sum(1))
            ids = np.flatnonzero(alive); alive[ids[~ok]] = False
        k = int(alive.sum())
        if k and first is None: first = seq[alive][0].tolist()
        found += k
    return found, first

for shape in [(2, 2), (2, 4), (2, 2, 2), (8,), (12,), (2, 6), (2, 2, 3)]:
    f, ex = search(shape)
    print(f"G = C_{' x C_'.join(map(str, shape))}: {f} perfect quaternary arrays with identity entry 1; example {ex}", flush=True)
