"""Exact arithmetic for the common-row obstruction at 352800 (standard library)."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd
import sys


def order(base, modulus):
    residue = base % modulus
    exponent = 1
    while residue != 1:
        residue = residue * base % modulus
        exponent += 1
    return exponent


def weights(support):
    return [sum(gcd(32, k - other) for other in support if other != k)
            for k in support]  # units of 1/16


def support_checks():
    sizes = Counter()
    for mask in range(1, 256):
        support = [k for k in range(32) if mask & (1 << (k % 8))]
        values = weights(support)
        if min(values) >= 48 and (min(values) > 48 or max(values) == 48):
            sizes[len(support)] += 1
    partitions = [parts for count in range(1, 5)
                  for parts in combinations_with_replacement(sorted(sizes), count)
                  if sum(parts) == 32]
    assert partitions == [(32,), (8, 24), (16, 16), (8, 8, 16), (8, 8, 8, 8)]
    assert set(weights([k for k in range(32) if k % 8 in (0, 2, 4)])) == {48, 56}
    print("Passing nonempty masks by cardinality:", sorted(sizes.items()))
    print("Possible cardinality partitions:", partitions)


def energy(signs):
    mean = F(sum(signs), len(signs))
    return 1 - mean**2


def local_checks():
    # Possible sums of 15 signs, pairwise congruent modulo 30.
    totals = range(-15, 16, 2)
    assert [(a, b) for a in totals for b in totals if a < b and (b-a) % 30 == 0
            ] == [(-15, 15)]
    for length, cap in [(3, F(8, 9)), (7, F(48, 49))]:
        assert max(energy(seq) for seq in product((-1, 1), repeat=length)) == cap
    # Small positive controls. U switches the diagonal signs in a 2x2 corner
    # and preserves row and column sums. V switches a constant layer.
    layer = [[1, -1, 1, 1, 1], [-1, 1, 1, 1, 1], [1, 1, 1, 1, 1]]
    alt = [[-1, 1, 1, 1, 1], [1, -1, 1, 1, 1], [1, 1, 1, 1, 1]]
    diff = [[a-b for a, b in zip(row, other)] for row, other in zip(layer, alt)]
    assert any(any(row) for row in diff)
    assert all(sum(row) == 0 for row in diff) and all(sum(col) == 0 for col in zip(*diff))
    for value in (-1, 1):
        for u in (-1, 1):
            assert ((u+value)//2)**2 + ((u-value)//2)**2 == 1


def main():
    assert sys.prefix != sys.base_prefix
    n = 32*9*25*49
    size = n//7
    for prime, prime_power in [(2, 32), (3, 9), (5, 25)]:
        aux = n//prime_power
        assert order(prime, aux) == 7*order(prime, aux//7)
    fractions = [F(6*a*b*n, size**2) for a, b in [(6, 20), (6, 5), (3, 20), (3, 5)]]
    assert fractions == [F(w, 80) for w in (8, 2, 4, 1)]
    print("7 descends; normalized per-frequency energies HH, HL, LH, LL:", *fractions)
    support_checks()
    local_checks()
    cost = F(9, 8)*8*fractions[0] + F(49, 48)*8*fractions[3]
    assert cost == F(481, 480)
    capacity = 8 * (80*F(48, 49)//8)
    demand = 32*(2+4+1)
    assert (capacity, 3*capacity, demand) == (72, 216, 224)
    print(f"Least joint cost on an HH residue: {cost}; excess: {cost-1}")
    print(f"Three remaining residues: capacity {3*capacity}/80; demand {demand}/80")


if __name__ == "__main__":
    main()
