"""Exact Fourier check of the local lemma on normalized fourth- and third-root phases."""
from collections import Counter
from itertools import product

# Coordinates are in the integral basis 1,i,omega,i*omega of Z[zeta_12].
# Here omega is a primitive cube root, and zeta_12 = -i*omega.
def root(exponent):
    a, b = ((1, 0), (0, -1), (-1, 0), (0, 1))[exponent % 4]
    c, d = ((1, 0), (0, 1), (-1, -1))[exponent % 3]
    return a*c, b*c, a*d, b*d


def fourier_numerators(exponents):
    # Four times the inverse transform, in the ordinary group basis.
    return [tuple(map(sum, zip(*(root(s - 3*k*j) for k, s in enumerate(exponents)))))
            for j in range(4)]


def pi_times_row(numerators):
    coefficients = []
    for a, b, c, d in numerators:
        scaled = (a-b, a+b, c-d, c+d)
        if any(n % 4 for n in scaled):
            return None
        coefficients.append(tuple(n // 4 for n in scaled))
    return coefficients


def in_square_ideal(coefficients):
    # A multiple of T^2 mod pi has value and derivative zero at Z=1.
    for weights in [(1, 1, 1, 1), (0, 1, 2, 3)]:
        a, b, c, d = (sum(w*n for w, n in zip(weights, coordinate))
                      for coordinate in zip(*coefficients))
        if (a+b) % 2 or (c+d) % 2:
            return False
    return True


def check():
    counts = Counter()
    for tail in product(range(12), repeat=3):
        exponents = (0, *tail)
        numerator = fourier_numerators(exponents)
        direct = pi_times_row(numerator)
        inverse = pi_times_row(fourier_numerators(tuple(-s for s in exponents)))
        counts["spectra"] += 1
        if direct is None or inverse is None:
            continue
        counts["both cleared by pi"] += 1
        assert in_square_ideal(direct) and in_square_ideal(inverse)
        assert all(s % 3 == 0 for s in exponents)  # Every evaluation reduces to 1.
        if any(n % 4 for coefficient in numerator for n in coefficient):
            counts["in E but outside R"] += 1
    assert counts["in E but outside R"] > 0
    for label, count in counts.items():
        print(f"{label}: {count}")
    # m=1 control: h=(1,1,1,-1) gives normalized evaluations (1,i,1,-i).
    principal = fourier_numerators((0, 3, 0, 9))
    assert principal == [(2, 0, 0, 0)] * 3 + [(-2, 0, 0, 0)]
    assert pi_times_row(principal) is None
    print("Known perfect length 4: principal normalized row outside pi^-1 R")


if __name__ == "__main__":
    check()
