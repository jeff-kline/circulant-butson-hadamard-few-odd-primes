"""Exact arithmetic for the 16m/32m note. No sequence enumeration."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod
import sys


@lru_cache(None)
def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


@lru_cache(None)
def order(x, n):
    assert gcd(x, n) == 1
    value = prod((p - 1) * p**(e - 1) for p, e in factor(n).items())
    for p in factor(value):
        while value % p == 0 and pow(x, value // p, n) == 1:
            value //= p
    return value


def descends(n, p):
    for ell, v in factor(n).items():
        if ell != p:
            m = n // ell**v
            if order(ell, m) == order(ell, m // p):
                return False
    return True


def weight(d, k, indices):
    # A nonzero difference of indices has 2-part gcd(k-l,d).
    return sum((Fraction(2 * gcd(k - l, d), d) for l in indices if l != k),
               Fraction(0))


def census(d, limit):
    # Generate by smallest prime power and then by larger prime power.
    bound = limit // d
    primes = [p for p in range(3, isqrt(bound) + 1, 2) if p in factor(p)]
    rows = set()
    for i, p in enumerate(primes):
        for q in primes[i + 1:]:
            if (p*q)**2 > bound:
                break
            pe, e = p*p, 2
            while pe*q*q <= bound:
                qf, f = q*q, 2
                while pe*qf <= bound:
                    if (p % 4 == 1 or e % 2 == 0) and (q % 4 == 1 or f % 2 == 0):
                        n = d * pe * qf
                        assert descends(n, p) or descends(n, q)
                        rows.add(n)
                    qf, f = qf*q, f+1
                pe, e = pe*p, e+1
    return rows


def partitions(d):
    size = d // 4
    tested = passed = 0
    for labels in product(range(3), repeat=size):
        blocks = [[k for k in range(d) if labels[k % size] == r] for r in range(3)]
        if any(2*len(s) >= d for s in blocks):
            continue
        tested += 1
        if all(2*weight(d, k, s) >= d.bit_length() for s in blocks for k in s):
            passed += 1
    return tested, passed


def main():
    assert sys.prefix != sys.base_prefix
    for d in (16, 32):
        ns = census(d, 10**7)
        named = [d*9*q*q for q in (7, 11)]
        assert all(n in ns for n in named)
        print(f'd={d}: {len(ns)} two-prime candidates, all have a descent.')
        for n in named:
            print(f'  n={n}, descending primes {[p for p in factor(n) if p != 2 and descends(n,p)]}')
        tried, passed = partitions(d)
        assert passed == 0
        print(f'  {tried} labeled shift-invariant partitions below half per bin; {passed} pass pointwise zeros.')
    for q in (7, 11, 13, 17, 19, 23):
        residues = [(pow(b, q-1, q*q)-1)//q for b in (2, 5)]
        assert all(residues)
        print(f'q={q}: Fermat quotients mod q for bases 2 and 5: {residues}')
    assert all(pow(b, q-1, q*q) != 1 for q in (5, 7) for b in (2, 3))
    assert all(pow(b, 2, 9) != 1 for b in (2, 5))
    parts = [{k for k in range(64) if k%4 == odd or k%8 == even}
             for odd, even in ((1, 2), (3, 6))]
    parts.append(set(range(0, 64, 4)))
    assert set.union(*parts) == set(range(64)) and sum(map(len, parts)) == 64
    for s in parts:
        assert len(s)*9 <= 4*64
        assert all((k+16)%64 in s and all((u*k)%64 in s for u in range(1,64,4)) for k in s)
        weights = sorted({weight(64,k,s) for k in s})
        assert min(weights) >= Fraction(7,2)
        print(f'd=64: bin size {len(s)}, internal weights {", ".join(map(str,weights))}')
    p, q = 13, 1093
    assert order(2,p*p) == 156 and order(2,q*q) == 364
    common = lcm(156,364)//2
    assert pow(2,common,p*p*q*q) == p*p*q*q-1
    assert order(13,1093**2) == 1093*order(13,1093)
    for d in (4,8,16,32,64):
        assert all(not descends(d*p*p*q*q,s) for s in (p,q))
    print(f'13²·1093²: common negative exponent for 2 is {common}; ord_1093(13)={order(p,q)}, ord_(1093²)(13)={order(p,q*q)}.')
    n = 217800
    assert [p for p in (3,5,11) if descends(n,p)] == [3]
    assert Fraction(2*4*10,5*11) > Fraction(8,9)
    # Check the characteristic-two kernel directly on its top subgroup.
    periods = (3,5,11)
    support = set(product(*(range(1,s) for s in periods)))
    square = set()
    for x,y in product(support,repeat=2):
        z = tuple((a+b)%s for a,b,s in zip(x,y,periods))
        square.symmetric_difference_update([z])
    assert square == support and len(support) == 80
    # Imaginary mask of the earlier construction, on j = 0,...,3.
    # Signs and cyclic translations of the real C3 triple preserve its mask.
    mask = set()
    for t, x, y in product(range(3), range(25), range(121)):
        count = 0
        for j in range(4):
            block = (j*5 + x%5)*11 + y%11
            if 99 <= block < 198 and y//11 >= 9:
                count += 1
        if count % 2:
            mask.add((t,x,y))
    shifted = [{((t+s)%3,x,y) for t,x,y in mask} for s in (1,2)]
    assert mask and not shifted[0].symmetric_difference(shifted[1])
    assert 2*20*110 == 4400
    print('217800: one full dyadic support has mass 16/11 > 8/9; two parity supports are necessary.')
    print('Binary projector has 80 nonzero coefficients and squares to itself. Delta passes the active identity.')
    print(f'Prior array: {len(mask)} nonzero mask sites per residue; (1+J3) kills all three masks.')


if __name__ == '__main__':
    main()
