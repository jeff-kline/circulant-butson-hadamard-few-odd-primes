"""Exact finite arithmetic for the top-11 argument. No row search."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, prod
import sys


def order(base, modulus):
    residue = base % modulus
    exponent = 1
    while residue != 1:
        residue = residue*base % modulus
        exponent += 1
    return exponent


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * coefficient *
               determinant([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, coefficient in enumerate(matrix[0]))


def verify_residue_ranks(p):
    # det of the initial binomial minor equals Vandermonde / product of j!.
    count = 0
    for size in range(1, (p+1)//2+1):
        denominator = prod(factorial(j) for j in range(size))
        for cols in combinations(range(p), size):
            numerator = prod(b-a for a, b in combinations(cols, 2))
            assert numerator % denominator == 0 and numerator//denominator % p
            count += 1
    print("Nonvanishing binomial minors through size six:", count)


def verify_phases():
    cycle = [1, 3, 4, 5, 9]
    rows = []
    for d in range(1, 11):
        pairs = [(r, t) for r, t in permutations(cycle, 2) if (r-t) % 11 == d]
        augmented = [(r, t) for r, t in permutations([0]+cycle, 2) if (r-t) % 11 == d]
        assert len(pairs) == 2 and len(augmented) == 3
        if d <= 4:
            (r, t), (v, w) = pairs
            rows.append([int(i==r)-int(i==t)-int(i==v)+int(i==w) for i in cycle[1:]])
    assert abs(determinant(rows)) == 11
    print("Phase relation determinant in absolute value:", abs(determinant(rows)))


def main():
    assert sys.prefix != sys.base_prefix
    n = 32*9*25*121
    pairs = [(order(q, n//power//11), order(q, n//power))
             for q, power in [(2, 32), (3, 9), (5, 25)]]
    assert pairs == [(60, 660), (40, 40), (120, 1320)]
    print("Top 11 orders (lower, upper) at 2, 3, 5:", pairs)
    # exp(5/2)>11 by its positive partial series, hence log 11<5/2.
    assert sum(F(5, 2)**i/factorial(i) for i in range(7)) > 11
    lower = F(69, 50) - F(13, 100)*F(5, 2)
    assert lower == F(211, 200) > 1
    print("Trace bound for each nonzero normalized energy other than 1: >", lower)
    verify_residue_ranks(11)
    assert order(3, 11) == 5 and pow(3, 5, 5) in (2, 3)
    assert F(8, 5) < F(5, 3) < F(7, 4) < F(17719, 10000)
    verify_phases()
    quotient_density = F(1, 2)*F(2, 3)*F(4, 5)*F(10, 11)
    assert 11*quotient_density/2 == F(4, 3)
    assert 9*quotient_density/2 == F(12, 11)
    assert 6*F(1, 4)*F(2, 3)*F(10, 11) == F(10, 11) > F(8, 9)
    print("Faithful 11-coset demand / capacity:", 11*quotient_density/2)
    print("Index-nine family demand / capacity:", 9*quotient_density/2)
    print("Joint (2,3) test with both 5-classes: 10/11 > 8/9")


if __name__ == "__main__":
    main()
