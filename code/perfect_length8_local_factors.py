"""Exact certificates for the C8 argument. Gaussian integers are integer pairs."""
from itertools import product
from math import comb


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def conjugate(z):
    return z[0], -z[1]


def scale(n, z):
    return n*z[0], n*z[1]


def divide(z, n):
    assert z[0] % n == z[1] % n == 0
    return z[0] // n, z[1] // n


def convolution(x, y):
    return [tuple(map(sum, zip(*(mul(a, y[(j-k) % len(y)]) for k, a in enumerate(x)))))
            for j in range(len(x))]


def norm_row(x):
    return convolution(x, [conjugate(x[-j]) for j in range(len(x))])


def weighted_relation():
    # Twice the weight to keep the entire computation in the integers.
    weights = []
    for j in range(1, 9):
        n = comb(8, j)
        v2 = (n & -n).bit_length() - 1
        weights.append(4*v2 + j)
    assert min(weights) == 8
    print("Gauss weight of (1+T)^8-1 = 4, attained in degrees",
          [j for j, w in enumerate(weights, start=1) if w == 8])


def factors():
    zero = (0, 0)
    identity = [(1, 0)] + [zero] * 7
    a = [(1, 0), zero, (1, -1), zero, (0, 1), zero, zero, zero]  # 2U
    b = [(1, 0), (1, 0), zero, zero, (1, 0), (-1, 0), zero, zero]  # 2V
    for row in [a, b]:
        assert tuple(map(sum, zip(*row))) == (2, 0)
        assert norm_row(row) == [scale(4, x) for x in identity]
    h = [divide(mul((2, -2), z), 4) for z in convolution(a, b)]
    assert h == [(1, 0), (0, -1), (0, -1), (0, -1), (1, 0), (0, 1), (0, -1), (0, 1)]
    assert norm_row(h) == [scale(8, z) for z in identity]
    print("2U and 2V each have norm 4. (2-2i)UV is quaternary with all seven sidelobes zero.")
    return h, [mul((1, -1), z) for z in a], [mul((1, -1), z) for z in b], [mul((2, -2), z) for z in identity]


def quotient_certificate():
    p, q = 3, 5
    size = p * q
    M = size ** 2
    m = M ** 2
    fiber = m // size
    rows = factors()  # (2-2i) times UV, U, V, 1, in that order
    points = list(product(range(8), range(p), range(q)))
    z = {}
    for j, r, s in points:
        # Numerators of the two rational idempotents J/p and 1-J/p, likewise q.
        pr, qs = p*int(r == 0) - 1, q*int(s == 0) - 1
        value = (0, 0)
        for weight, row in zip((1, pr, qs, pr*qs), rows):
            value = add(value, scale(weight, row[j]))
        value = divide(scale(M, value), size)
        l1 = abs(value[0]) + abs(value[1])
        assert l1 <= fiber and (fiber - l1) % 2 == 0
        z[j, r, s] = value
    for a, b, c in points:
        corr = (0, 0)
        for j, r, s in points:
            shifted = z[(j+a) % 8, (r+b) % p, (s+c) % q]
            corr = add(corr, mul(z[j, r, s], conjugate(shifted)))
        assert corr == ((8*m, 0) if (a, b, c) == (0, 0, 0) else (0, 0))
    print(f"C8 x C3 x C5: all {len(points)} Gaussian correlations checked; identity = {8*m}.")
    print(f"Maximum coefficient l1 = {max(abs(a)+abs(b) for a,b in z.values())}; quaternary fiber size = {fiber}.")
    # At a prime above 3 the residue of a primitive eighth root cannot be 1:
    # its fourth power is -1, distinct from 1 in characteristic 3.
    assert (-1) % p != 1 % p
    print("The p-edge multiplier at primitive frequency has fourth power -1, so fails residue 1 above 3.")


if __name__ == "__main__":
    weighted_relation()
    quotient_certificate()
