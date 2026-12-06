"""Exact rational length-1800 row, using SymPy's eighth cyclotomic field."""
from itertools import product
from math import gcd
from sympy import QQ

K = QQ.cyclotomic_field(8)
z = K.unit
one = K.one
i = z**2
t = 2 - 2*i
P, edges = [], {3: [], 5: []}


def coefficients(x):
    ascending = x.to_list()[::-1]
    return ascending + [QQ.zero] * (4 - len(ascending))


def conjugate(x):
    return sum((a * z**((-j) % 8) for j, a in enumerate(coefficients(x))), K.zero)


def valuation(x, p):
    if not x:
        return float("inf")
    n, d = abs(x.numerator), x.denominator
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    while d % p == 0:
        d //= p
        count -= 1
    return count


for k, phase in enumerate([0, 0, 1, -1, 0, 0, 1, -1]):
    U = i**(phase % 4)
    V = z**k if k % 2 else one
    P.append(U * V)
    for s, dyadic in [(3, one/V), (5, one/U)]:
        r = 15 // s
        # In the component Z^2=i, ell*conjugate(ell)=r.
        foreign = one
        if k % 4 == 1:
            ell = 2+i if r == 5 else 1+z**k+z**(3*k % 8)
            assert ell * conjugate(ell) == r * one
            foreign = ell / conjugate(ell)
        D = 15**12 * (1+dyadic) + (30//s)**12 * (2*one) + (30//r)**12 * (1+foreign)
        W = D / conjugate(D)
        assert W * conjugate(W) == one
        assert all(valuation(x, s) >= 2 for x in coefficients(W-one))
        if k == 1:
            # At r the integral basis is 1,z,z^2,z^3. Closeness to the
            # foreign target to positive valuation preserves its simple pole.
            assert all(valuation(x, r) >= 1 for x in coefficients(W-foreign))
        edges[s].append(W)
assert edges[3][0] == edges[5][0] == one

# Each C_{s^2} has a principal projector and its complement. Repeated
# nonprincipal spectra include both exact conductors s and s^2.
rows = {}
for a, b in product(range(2), repeat=2):
    spectrum = [15*t*P[k]*edges[3][k]**a*edges[5][k]**b for k in range(8)]
    assert all(x*conjugate(x) == 1800*one for x in spectrum)
    rows[a, b] = [sum((x*z**((-j*k) % 8) for k, x in enumerate(spectrum)), K.zero)/8
                  for j in range(8)]
print("All 32 character classes have squared modulus 1800.")
print("At k=1 the 3-edge has a simple pole above 5 and the 5-edge a simple pole above 3.")


def entry(j, n3, n5, zero3, zero5):
    # The principal projector has coefficient 1/n; its complement has
    # coefficient delta_identity - 1/n. Also works after a quotient map.
    return sum((((n3*zero3-1)**a)*((n5*zero5-1)**b)*row[j]
                for (a, b), row in rows.items()), K.zero) / (n3*n5)


for j, a, b in product(range(8), range(2), range(2)):
    re, odd1, im, odd3 = coefficients(entry(j, 9, 25, a, b))
    assert odd1 == odd3 == 0
    assert all(gcd(x.denominator, 30) == 1 for x in (re, im))
    assert (re.numerator + im.numerator) % 2 == 1
print("All 1800 coefficients are Gaussian rational, integral at 2,3,5 and odd at 1+i.")
# An integral 3-by-5 projection is necessary for a common quaternary fiber lift.
re, _, im, _ = coefficients(entry(0, 3, 5, 0, 0))
assert valuation(re, 11) == valuation(im, 11) == -1
print("At dyadic index 0 and nonzero 3,5 indices both projected coordinates have 11-valuation -1.")
print("Global integrality and quaternary fiber lifting both fail for this explicit witness.")
