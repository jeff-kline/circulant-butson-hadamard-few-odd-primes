"""Counts behind Table 1: lengths n <= 10^7 by odd-part shape and 2-adic exponent.

Also checks that every n <= 10^7 with exactly two odd primes, both to exponent >= 2,
and 2-part at least 16 satisfies one of the conditions of Theorem 3.
Uses numpy (sieve) and sympy (multiplicative orders).
"""
import json
from fractions import Fraction as F
import numpy as np
from sympy.ntheory import n_order

N = 10**7
spf = np.zeros(N + 1, dtype=np.int32)
for p in range(2, int(N**0.5) + 1):
    if spf[p] == 0:
        block = spf[p*p::p]
        block[block == 0] = p
zero = np.where(spf == 0)[0]
spf[zero] = zero


def factor(n):
    f = {}
    while n > 1:
        p = int(spf[n])
        f[p] = f.get(p, 0) + 1
        n //= p
    return f


def part(n, r):
    while n % r == 0:
        n //= r
    return n


def descends(n, p, primes):
    """p descends in n (p^2 | n, and 8 | n if p = 2): every other prime r dividing n
    has a different order modulo n_r than modulo n_r / p."""
    if n % (p * p) or (p == 2 and n % 8):
        return False
    return all(n_order(r, part(n, r)) != n_order(r, part(n, r) // p)
               for r in primes if r != p)


def theorem3(n, a, p, q, e, f):
    primes = [2, p, q]
    dp, dq = descends(n, p, primes), descends(n, q, primes)
    if a <= 2:
        return 'i'
    if (p >= 5 and dp) or (q >= 5 and dq):
        return 'ii'
    if a <= 6 and (dp or dq):
        return 'iii'
    if a == 3 and p % 4 == 3 and q % 4 == 3:
        return 'iv'
    for s, t, ds in ((p, q, dp), (q, p, dq)):
        if s == 3 and ds and ((pow(2, t-1, t*t) != 1 and pow(3, t-1, t*t) != 1)
                              or descends(n, 2, primes)):
            return 'v'
    if a == 3:
        for s, es, t in ((p, e, q), (q, f, p)):
            if s >= 11 and n_order(t, s**es) > n_order(t, s**(es-1)):
                return 'vi'
    return None


shapes = ['m=1', 'once', 'pe', 'two', 'three']
grid = {s: [0] * 8 for s in shapes}
cases = {}
uncovered = []
three_big = {'le1e6': [], 'gt1e6': 0}
family = {}


def written_family(n, a, primes):
    """Three-prime lengths at 2-part >= 16 with a written proof in Section 8."""
    if primes == (3, 5, 11):
        return 'Prop 8.6: 2^a*3^b*5^c*11^e'
    if primes == (3, 5, 7) and a == 4:
        return 'Prop 8.2 (a=4): 16*3^b*5^c*7^e'
    if primes == (3, 5, 7) and a == 5:
        return 'Prop 8.2 (a=5): 32*3^b*5^c*7^e'
    if primes == (3, 5, 7) and a >= 6:
        return 'Prop 8.2 (a>=6): 2^a*3^b*5^c*7^e'
    if n in (608400, 853776):
        return 'single descent (608400, 853776)'
    return None
for n in range(1, N + 1):
    a = (n & -n).bit_length() - 1
    m = n >> a
    if m == 1:
        s = 'm=1'
    else:
        f = factor(m)
        if min(f.values()) == 1:
            s = 'once'
        elif len(f) == 1:
            s = 'pe'
        elif len(f) == 2:
            s = 'two'
            if a >= 4:
                (p, e), (q, ff) = sorted(f.items())
                c = theorem3(n, a, p, q, e, ff)
                cases[c] = cases.get(c, 0) + 1
                if c is None:
                    uncovered.append(n)
        else:
            s = 'three'
            if a >= 4:
                fam = written_family(n, a, tuple(sorted(f)))
                key = (fam or 'no written proof', 'n <= 10^6' if n <= 10**6 else 'n > 10^6')
                family[key] = family.get(key, 0) + 1
                if n <= 10**6:
                    three_big['le1e6'].append(n)
                else:
                    three_big['gt1e6'] += 1
    grid[s][min(a, 7)] += 1

print('lengths n <= 10^7 by shape, columns a = 0..6, >=7')
for s in shapes:
    print(f'{s:6s}', ' '.join(str(x) for x in grid[s]), 'total', sum(grid[s]))
open_region = sum(grid['two'][3:]) + sum(grid['three'][3:])
print('region a >= 3, two or more odd primes all squared:', open_region)
print('two primes, a >= 4: first Theorem 3 case met:', json.dumps(cases, sort_keys=True))
print('two primes, a >= 4, no case met:', len(uncovered))
assert not uncovered
print('three or more primes, a >= 4, n <= 10^6:', three_big['le1e6'])
print('three or more primes, a >= 4, 10^6 < n <= 10^7:', three_big['gt1e6'])
for key in sorted(family, key=str):
    print('three or more primes, a >= 4:', key[0], '|', key[1], '|', family[key])

# The two lengths below 10^6 handled before Corollary 8.9.
n = 608400
assert n == 2**4 * 3**2 * 5**2 * 13**2 and descends(n, 13, [2, 3, 5, 13])
assert 12 * F(8, 15) * F(4, 16) == F(8, 5) > F(168, 169)
n = 853776
assert n == 2**4 * 3**2 * 7**2 * 11**2 and descends(n, 7, [2, 3, 7, 11])
assert F(48, 49) * 16 / (6 * F(20, 33)) < 5
print('608400: 13 descends, capacity 8/5 > 168/169; 853776: 7 descends, |S| <= 4')
