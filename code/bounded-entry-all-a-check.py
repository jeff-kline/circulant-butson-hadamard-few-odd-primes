"""Exact checks for bounded-entry-all-a.md; no search over sequences."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import runpy
import sys


def arithmetic_checks():
    previous = runpy.run_path(str(Path(__file__).with_name('higher-two-prime-check.py')))
    order = previous['order']
    descends = previous['descends']
    n = 128 * 9 * 121
    assert [p for p in (2, 3, 11) if descends(n, p)] == [2, 3]
    pairs = [(order(ell, 128*m), order(ell, 64*m)) for ell,m in ((3,121),(11,9))]
    assert pairs == [(160,80),(96,48)]
    assert pow(2,165,9*121) == 9*121-1
    print(f'{n}: descending primes 2 and 3; dyadic order pairs {pairs}; 2^165 = -1 modulo 1089.')
    q = 1093
    assert order(2,q) == order(2,q*q) == 364
    assert order(q,9) == 3 and order(q,3) == 1
    assert order(2,9) == 6
    print('q=1093 control: top 3 descends, top q fails at 2 for e=f=2, all a>=2.')


def quaternary_blocks():
    # Check the five constituent dyadic spectra in an exact finite field.
    # Orthogonality plus the factored formulas in the proof lift the supports.
    d, field = 128, 65537
    z = pow(3, (field-1)//d, field)
    assert pow(z, d//2, field) == field-1
    for c, length in ((1,4),(2,8),(3,4),(6,8),(0,4)):
        size = d//length
        coeffs = []
        for j in range(d):
            u, b = divmod(j, size)
            if (c,length) == (1,4):
                epsilon = (-1)**bin(b).count('1')
            elif c == 0 and b == 0:
                epsilon = pow(z, d//4, field)
            else:
                epsilon = 1
            coeffs.append(epsilon*pow(z, (-c*u*size) % d, field) % field)
        support = set()
        for k in range(d):
            value = sum(v*pow(z, (k*j) % d, field) for j,v in enumerate(coeffs)) % field
            if value:
                support.add(k)
        assert support == set(range(c,d,length))
    for a in (7,8,19,59):
        d = 2**a
        assert 4 + sum(Fraction(2 * 2**s,d) for s in range(a-2)) == Fraction(9,2)-Fraction(2,d)
    print('Quaternary control: all five dyadic orbit supports checked at d=128; Thue–Morse valuation 9/2-2/d.')


def legendre_profile(p):
    squares = {(x*x) % p for x in range(1,p)}
    return [0] + [1 if x in squares else -1 for x in range(1,p)]


def flat_control():
    q = 1093
    M = 3*q
    a, b = -33403353, -2012339  # lambda=a+b*w, w^2-w+820=0
    trace, norm = 2*a+b, a*a+a*b+820*b*b
    assert trace % 2 and norm == 2**52
    chars = [legendre_profile(p) for p in (3,q)]
    for p, profile in zip((3,q), chars):
        assert sum(profile) == 0
        for offset in range(p):
            corr = sum(x*profile[(i-offset) % p] for i,x in enumerate(profile))
            assert corr == (p-1 if offset == 0 else -1)
    assert chars[0][-1] == -1 and chars[1][2] == -1
    prev_T, T = 2, trace
    prev_U, U = 0, b
    for k in range(1,10):
        assert T % 2 and U % 2 and U % b == 0
        assert T*T + M*U*U == 4*norm**k
        if k in (1, 2, 9):
            def coefficient(x,y):
                me = (3*int(x == 0)-1)*(q*int(y == 0)-1)
                v = chars[0][x]*chars[1][y]
                num = T*me + M*U*v
                assert num % 2 == 0
                return num//2 + (M*int(x == y == 0)-me)*2**(26*k)
            for x in range(3):
                for y in range(q):
                    coefficient(x,y)
            contrast = coefficient(0,2) - coefficient(2,2) - coefficient(0,1) + coefficient(2,1)
            assert contrast == -M*U and contrast % 2
        prev_T, T = T, trace*T - norm*prev_T
        prev_U, U = U, trace*U - norm*prev_U
    print(f'Global flat control: quadratic trace {trace}, norm 2^52; exact Gauss autocorrelations.')
    print('a=7+52k: the same nonzero folded contrast has v_2=7/2; coefficient formulas checked at k=1,2,9.')


def sieve(limit):
    prime = bytearray([1])*(limit+1)
    prime[0:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            prime[p*p::p] = bytes((limit-p*p)//p+1)
    candidates = [q for q in range(11,limit+1,2)
                  if (q % 32 == 1 or q % 64 == 63) and prime[q]]
    hits = [(q, base) for q in candidates for base in (2,3)
            if pow(base, q-1, q*q) == 1]
    assert len(candidates) == 62226 and not hits
    # Control: the same test over all primes q <= limit finds exactly the known
    # Wieferich primes to bases 2 and 3, none in the necessary residue classes.
    found = {base: [q for q in range(3, limit+1, 2) if prime[q] and pow(base, q-1, q*q) == 1]
             for base in (2, 3)}
    assert found == {2: [1093, 3511], 3: [11, 1006003]}
    assert all(q % 32 != 1 and q % 64 != 63 for L in found.values() for q in L)
    print(f'control: Wieferich primes to bases 2, 3 below {limit}: {found}; residues mod 64:',
          [q % 64 for L in found.values() for q in L])
    print(f'q<={limit}: {len(candidates)} primes in the necessary residue classes; simultaneous candidates {hits}.')


if __name__ == '__main__':
    assert sys.prefix != sys.base_prefix
    arithmetic_checks()
    quaternary_blocks()
    flat_control()
    sieve(10**7)
