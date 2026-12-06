"""Exact, compact C8 x C97 x C17 certificate. No full sequence search."""
from fractions import Fraction
from itertools import product


# Power basis of Q(xi), xi^4 = -1.
def scalar(n):
    return (n, 0, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(n, x):
    return tuple(n * a for a in x)


def mul(x, y):
    out = [0] * 4
    for j, a in enumerate(x):
        for k, b in enumerate(y):
            degree = j + k
            out[degree % 4] += a*b if degree < 4 else -a*b
    return tuple(out)


def autom(x, k):
    out = [0] * 4
    for j, a in enumerate(x):
        degree = (j * k) % 8
        out[degree % 4] += a if degree < 4 else -a
    return tuple(out)


def inverse(x):
    numerator = one
    for k in (3, 5, 7):
        numerator = mul(numerator, autom(x, k))
    norm = mul(x, numerator)
    assert norm == scalar(norm[0]) and norm[0] != 0
    return scale(Fraction(1, norm[0]), numerator)


def power(x, n):
    if n < 0:
        return power(inverse(x), -n)
    out = one
    while n:
        if n % 2:
            out = mul(out, x)
        n //= 2
        x = mul(x, x)
    return out


def sum_field(values):
    result = scalar(0)
    for value in values:
        result = add(result, value)
    return result


def dft(row):
    return [sum_field(mul(z, roots[k*j % 8]) for j, z in enumerate(row))
            for k in range(8)]


def idft(values):
    return [scale(Fraction(1, 8), sum_field(mul(z, roots[-k*j % 8])
                                            for k, z in enumerate(values)))
            for j in range(8)]


def residue(x, r, root):
    # root is a chosen xi residue in F_r, for r split completely.
    total = 0
    for j, z in enumerate(map(Fraction, x)):
        total += z.numerator * pow(z.denominator, -1, r) * pow(root, j, r)
    return total % r


one = scalar(1)
xi = (0, 1, 0, 0)
roots = [power(xi, j) for j in range(8)]
i = roots[2]
alpha = add(scalar(2), xi)
beta = add(scalar(4), scale(9, i))
u = mul(alpha, inverse(autom(alpha, 7)))
v = mul(beta, inverse(autom(beta, 7)))
s = mul(power(u, 20), power(autom(u, 5), 4))
b = power(v, -4)
p, q = 97, 17
M = p**5 * q**25
m = M*M
t = add(scalar(2), scale(-2, i))
phase = [0, 0, 1, -1, 0, 0, 1, -1]
ep = [mul(autom(s, k), roots[-k % 8]) if k % 2 else one for k in range(8)]
eq = [power(mul(b, roots[6]), a) for a in phase]
U = [power(i, a) for a in phase]
V = [roots[k] if k % 2 else one for k in range(8)]
P = list(map(mul, U, V))
principal_control = [0, 3, 3, 3, 0, 1, 3, 1]  # exponents of i
assert idft([mul(t, x) for x in P]) == [power(i, j) for j in principal_control]
coefficients = {}
spectra = {}
for a, c in product(range(2), repeat=2):
    values = [scale(M, mul(t, mul(P[k], mul(ep[k] if a else one, eq[k] if c else one))))
              for k in range(8)]
    assert values[0] == scale(M, t)
    assert all(mul(z, autom(z, 7)) == scalar(8*m) for z in values)
    row = idft(values)
    assert dft(row) == values
    for x, y, z, w in row:
        assert y == w == 0
        assert x % (p*q) == z % (p*q) == 0
        assert (x + z) % 2 == int((a, c) == (0, 0))
    coefficients[a, c] = row
    spectra[a, c] = values

for k in range(8):
    assert mul(spectra[0, 0][k], spectra[1, 1][k]) == mul(spectra[1, 0][k], spectra[0, 1][k])
    for other in range(2):
        p_edge = mul(spectra[1, other][k], inverse(spectra[0, other][k]))
        q_edge = mul(spectra[other, 1][k], inverse(spectra[other, 0][k]))
        assert p_edge == ep[k] and q_edge == eq[k]
        for prime, edge in ((p, p_edge), (q, q_edge)):
            places = [x for x in range(prime) if pow(x, 4, prime) == prime-1]
            assert len(places) == 4
            assert all(residue(edge, prime, x) == 1 for x in places)
print("32 frequency entries: scalar norms, common augmentation and all rectangles passed.")
print("Both parallel edges at each of 8 frequencies reduce to 1 at all 4 places of their own prime.")

# For the valuation test the power basis denominators of the *scaled* value
# must be prime to the tested prime. This also checks the upper pole bound.
assert residue(scale(q**20, ep[1]), q, (-pow(2, -1, q)) % q) != 0
beta_places = [x for x in range(p) if pow(x,4,p) == p-1 and (4+9*x*x) % p == 0]
assert len(beta_places) == 2
assert all(residue(scale(p**4, eq[2]), p, x) != 0 for x in beta_places)
print("Exact foreign valuations: -20 over 17 for the 97-edge at k=1; -4 over 97 for the 17-edge at k=2.")

# Each C_p x C_q coefficient depends only on whether each index is zero.
fiber = m // (p*q)
maximum = 0
for j, r_is_zero, s_is_zero in product(range(8), range(2), range(2)):
    weights_p = (1, p*r_is_zero-1)
    weights_q = (1, q*s_is_zero-1)
    entry = scale(Fraction(1,p*q), sum_field(
        scale(weights_p[a]*weights_q[c], coefficients[a,c][j])
        for a,c in product(range(2), repeat=2)
    ))
    x, y, z, w = entry
    assert y == w == 0 and x.denominator == z.denominator == 1
    size = abs(x) + abs(z)
    assert size <= 4*M <= fiber and (fiber-size) % 2 == 0
    maximum = max(maximum, size)
print(f"All {8*p*q} quotient coefficients checked in 32 symmetry classes: odd, Gaussian integral, and liftable.")
print("Maximum coefficient l1:", maximum)
print("Fiber size:", fiber)

# Full-group lift parameters. Check valuation bounds using eight Gaussian
# coefficients; large cyclic sums in the proof are represented symbolically.
def rational_valuation(z, prime):
    z = Fraction(z)
    if not z:
        return float('inf')
    def multiplicity(n):
        count = 0
        while n % prime == 0:
            n //= prime
            count += 1
        return count
    return multiplicity(z.numerator) - multiplicity(z.denominator)


for r, exponent, foreign, edge in [(p,10,q,ep),(q,50,p,eq)]:
    modulus = r**exponent
    d = 2**8 * foreign**21
    c = d * pow(d, -1, modulus)
    assert c % modulus == 1 and c % d == 0
    inv_part = idft([scale(2, inverse(add(one, a))) for a in edge])
    diff_part = idft([scale(Fraction(1,2), add(a, scalar(-1))) for a in edge])
    for row, bound2, bound_other in [(inv_part,-3,0),(diff_part,-4,-20)]:
        for z in row:
            assert z[1] == z[3] == 0
            assert all(rational_valuation(t,2) >= bound2 for t in z)
            assert all(rational_valuation(t,foreign) >= bound_other for t in z)
    # This is stronger than congruence only at the principal odd character.
    assert all(rational_valuation(t,r) >= 1 for z in diff_part for t in z)
    print(f"C_({r}^{exponent}) symbolic lift: CRT congruences and coefficient denominator bounds passed.")
