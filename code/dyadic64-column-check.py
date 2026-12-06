"""Exact replay for the dyadic 64 column derivative. Standard library only."""
from collections import Counter, defaultdict
from itertools import product
from math import comb, gcd
from pathlib import Path
import runpy
import sys


def discrete_weights(indices, d):
    """Return the internal weights multiplied by d/2."""
    return {sum(gcd(d, k-l) for l in indices if k != l) for k in indices}


def check_partitions():
    # The theorem needs only the two odd Galois orbits. For the census of
    # supports impose the earlier quarter shift as well to reduce the count.
    d = 64
    cells = sorted({tuple(sorted({(u*k + j*16) % d for u in range(1, d, 4)
                                  for j in range(4)})) for k in range(d)})
    assert len(cells) == 8
    counts = Counter()
    weight_cache = {}
    for labels in product(range(3), repeat=len(cells)):
        bins = [set() for _ in range(3)]
        for label, cell in zip(labels, cells):
            bins[label].update(cell)
        if max(map(len, bins)) >= 32:
            continue
        counts['size'] += 1
        profiles = []
        for indices in bins:
            key = frozenset(indices)
            if key not in weight_cache:
                weight_cache[key] = discrete_weights(indices, d)
            profiles.append(weight_cache[key])
        if any(any(w < 112 for w in profile) for profile in profiles):
            continue
        counts['pointwise'] += 1
        if any(112 in profile and len(profile) > 1 for profile in profiles):
            continue
        counts['propagated'] += 1
    assert [counts[k] for k in ('size', 'pointwise', 'propagated')] == [1848, 120, 0]
    print('64: 6561 labeled orbit assignments; 1848 below half; 120 pass the old pointwise bound; 0 pass propagation.')
    indices = {k for k in range(d) if k % 4 == 1 or k % 8 == 2}
    assert discrete_weights(indices, d) == {112, 136}
    mask = [j for j in range(d) if comb(j, d-len(indices)) % 2]
    assert mask == list(range(40, 48)) + list(range(56, 64))
    print('24-element mixed bin: weights 7/2 and 17/4; Hasse mask', mask)


# Represent Z[zeta_8] in the power basis 1,t,t^2,t^3 with t^4=-1.
def root(k):
    a = [0]*4
    a[k % 4] = -1 if k % 8 >= 4 else 1
    return tuple(a)


def linear(terms):
    result = [0]*4
    for coeff, power in terms:
        for j, value in enumerate(root(power)):
            result[j] += coeff*value
    return tuple(result)


def ring_product(a, b):
    return linear((x*y, i+j) for i, x in enumerate(a) for j, y in enumerate(b))


def bar(a):
    return linear((x, -j) for j, x in enumerate(a))


def check_remainder():
    # For b=1 the occupied polynomial at d=8 is (t^2-i)(t-i).
    # Its derivative is 3t^2-2it-i, with the ambient eighth root squared = i.
    # Test the degree-two remainder at all three distinct roots. The b=3
    # support is obtained by complex conjugation, also checked here.
    for sign in (1, -1):
        for frequency in (1, 5, 2):
            k = sign*frequency
            i = 2*sign
            derivative = linear([(3, 2*k), (-2, i+k), (-1, i)])
            remainder = linear([(5, 0), (1, i), (-4, k), (4, i+k),
                                (-1, 2*k), (-3, i+2*k)])
            assert ring_product(derivative, bar(derivative)) == remainder
    coefficients = (5, 1, -4, 4, -1, -3)
    for d in (64, 128):
        # Lifting t=Z^(d/8) scales A'(A')* by (d/8)^2.
        divisible = all((x*(d//8)**2) % (2*d) == 0 for x in coefficients)
        assert divisible == (d == 128)
        print(f'd={d}: both mixed-bin derivative remainders divisible by 2d: {divisible}')


def check_integral_control():
    # Build the selector in the original cyclic factors at m=9*121, g=33.
    # All y-coordinates are zero; retain Z_128 and x_9. Store the Gaussian
    # entries as pairs of integers; i^e is an eighth root to an even power.
    d, g = 128, 33
    row = defaultdict(lambda: [0, 0])
    for r, classes in enumerate((((1, 4), (2, 8)), ((3, 4), (6, 8)), ((0, 4),))):
        for b, h in classes:
            for s in range(h):
                exponent = -8*b*s//h
                assert exponent % 2 == 0
                phase = linear([(1, exponent), (1, exponent+2)])
                a = row[(s*d//h, r)]
                a[0] += (8//h)*g*phase[0]
                a[1] += (8//h)*g*phase[2]
    assert row[(0,0)] == [99, 99]
    assert all((a-b) % 2 == 0 for a,b in row.values())
    correlation = defaultdict(lambda: [0, 0])
    for (j,x), (a,b) in row.items():
        for (k,y), (c,f) in row.items():
            out = correlation[((j-k) % d, (x-y) % 9)]
            out[0] += a*c+b*f
            out[1] += b*c-a*f
    assert {key: value for key, value in correlation.items() if any(value)} == {(0,0): [128*g*g,0]}
    sizes = (48,48,32)
    assert all(2*10*s*9 < 8*11*d for s in sizes)
    print('128 control at m=1089: integral coefficients divisible by 1+i; exact FF*=139392; sizes 48,48,32.')
    print('First slice Gaussian coefficient 99+99i exceeds the primitive-character trace bound 4.')


def main():
    assert sys.prefix != sys.base_prefix
    check_partitions()
    check_remainder()
    check_integral_control()
    earlier = runpy.run_path(str(Path(__file__).with_name('higher-two-prime-check.py')))
    candidates = earlier['census'](64, 10**7)
    only_three = [n for n in sorted(candidates)
                  if [p for p in earlier['factor'](n) if p != 2 and earlier['descends'](n,p)] == [3]]
    assert len(candidates) == 116 and len(only_three) == 3
    print('Two-prime census at 64 through 10^7:', len(candidates), 'with a descent; only 3 descends at', only_three)


if __name__ == '__main__':
    main()
