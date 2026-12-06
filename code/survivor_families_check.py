"""Descent and energy checks for the families 2^a 3^b 5^c 7^e (a>=6) and 16*3^b 5^c 11^e (Propositions 8.2 and 8.6).

Family A: n = 2^a 3^b 5^c 7^e, a >= 6, b, c, e >= 2: 2 and 7 descend; joint index 14.
Family B: n = 16 3^b 5^c 11^e, (b, c, e) != (2, 2, 2): a descent of index 9, 15 or 33.
Checked over a finite range of exponents; the paper proves all exponents by hand.
"""
from fractions import Fraction as F
from itertools import product
from sympy.ntheory import n_order


def part(n, r):
    while n % r == 0:
        n //= r
    return n


def descends(n, p, primes):
    """p descends in n: every other prime r has a larger order mod n_r than mod n_r/p."""
    if n % (p * p):
        return False
    return all(n_order(r, part(n, r)) != n_order(r, part(n, r) // p)
               for r in primes if r != p)


def ratio(n, M, primes):
    H = n // M
    phi = F(H)
    for r in primes:
        if H % r == 0:
            phi *= F(r - 1, r)
    return F(n) * phi / 2 / F(H) ** 2


count = 0
P = (2, 3, 5, 7)
for a, b, c, e in product(range(6, 10), range(2, 5), range(2, 5), range(2, 5)):
    n = 2**a * 3**b * 5**c * 7**e
    assert descends(n, 2, P) and descends(n, 7, P)
    assert ratio(n, 14, P) == F(8, 5)
    count += 1
print(f'family A: {count} lengths, 2 and 7 descend, ratio 8/5')
for a in (4, 5):
    n = 2**a * 3**2 * 5**2 * 7**2
    print(f'family A boundary a={a}: 2 descends = {descends(n, 2, P)}')

count = 0
P = (2, 3, 5, 11)
for b, c, e in product(range(2, 6), range(2, 6), range(2, 6)):
    if (b, c, e) == (2, 2, 2):
        continue
    n = 16 * 3**b * 5**c * 11**e
    assert descends(n, 3, P)
    if b >= 3:
        assert descends(n // 3, 3, P)
        M = 9
    elif e >= 3:
        assert descends(n, 11, P)
        M = 33
    else:
        assert c >= 3 and descends(n, 5, P)
        M = 15
    assert ratio(n, M, P) == F(4 * M, 33) and F(4 * M, 33) > 1
    count += 1
print(f'family B: {count} lengths, each with a descent of index 9, 15 or 33 and ratio 4M/33 > 1')
n = 16 * 9 * 25 * 121
print('family B at (2,2,2): 5 descends =', descends(n, 5, P), '; 11 descends =', descends(n, 11, P))
