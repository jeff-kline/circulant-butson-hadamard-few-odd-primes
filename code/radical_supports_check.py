"""Corollary 8.8: lengths 2^a m, a >= 4, with at least three odd primes, all squared,
whose odd radical R satisfies 16 R^2 <= 10^7 (equivalently R <= 790).

For each of the 31 supports, records the certificate used at the base length 16 R^2
(or 32 R^2), which Lemma 8.7 carries to every larger exponent vector.
Then enumerates every such length n <= 10^7 and counts them by dyadic exponent.
"""
from fractions import Fraction as F
from math import isqrt, prod
from sympy import primerange, factorint
from sympy.ntheory import n_order

LIMIT = 10**7
RMAX = isqrt(LIMIT // 16)


def part(n, r):
    while n % r == 0:
        n //= r
    return n


def descends(n, p, primes):
    if n % (p * p) or (p == 2 and n % 8):
        return False
    return all(n_order(r, part(n, r)) != n_order(r, part(n, r) // p)
               for r in primes if r != p)


def ratio(M, primes):
    return F(M, 2) * prod(F(s - 1, s) for s in primes)


odd = list(primerange(3, RMAX + 1))
supports = []


def grow(i, cur, R):
    if len(cur) >= 3:
        supports.append(tuple(cur))
    for j in range(i, len(odd)):
        if R * odd[j] > RMAX:
            break
        grow(j + 1, cur + [odd[j]], R * odd[j])


grow(0, [], 1)
supports.sort(key=prod)
print("R_max =", RMAX, "; supports:", len(supports))
assert len(supports) == 31 and all(len(s) == 3 for s in supports)
kinds = {"family": 0, "joint": 0, "split": 0}
joint_ratios = []
for s in supports:
    R = prod(s)
    primes = (2,) + s
    if s in ((3, 5, 7), (3, 5, 11)):
        print(R, s, "Proposition", "8.2" if s == (3, 5, 7) else "8.6")
        kinds["family"] += 1
        continue
    if s == (3, 7, 11):
        n4, n5 = 16 * R * R, 32 * R * R
        assert descends(n4, 7, primes)
        u = F(2, 3) * F(10, 11)
        Smax = F(48, 49) / (6 * u / 16)
        assert 4 <= Smax < 5
        assert descends(n5, 2, primes) and descends(n5, 7, primes)
        r5 = ratio(14, primes)
        print(R, s, "a=4: 7 descends, |S| <=", float(Smax), "; a>=5: M=14, ratio", r5)
        assert r5 == F(20, 11)
        kinds["split"] += 1
        continue
    n0 = 16 * R * R
    D = [p for p in primes if descends(n0, p, primes)]
    M = prod(D)
    r = ratio(M, primes)
    print(R, s, "descending", D, "M =", M, "ratio", r)
    assert r > 1
    joint_ratios.append(r)
    kinds["joint"] += 1
print(kinds)
print("smallest joint-descent ratio:", min(joint_ratios))
assert min(joint_ratios) == F(20, 11)
assert kinds == {"family": 2, "joint": 28, "split": 1}

count = {}
for m in range(3, LIMIT // 16 + 1, 2):
    f = factorint(m)
    if len(f) < 3 or min(f.values()) < 2:
        continue
    R = prod(f)
    assert tuple(sorted(f)) in supports
    a = 4
    while (2 ** a) * m <= LIMIT:
        key = a if a < 7 else ">=7"
        count[key] = count.get(key, 0) + 1
        a += 1
print("lengths n <= 10^7 by a:", count, "total", sum(count.values()))
assert count == {4: 69, 5: 35, 6: 17, ">=7": 14}
print("ALL CHECKS PASS")
