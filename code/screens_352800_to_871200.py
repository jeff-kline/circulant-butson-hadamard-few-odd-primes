"""Exact arithmetic and parameter censuses. No row search."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
import sys

assert sys.prefix != sys.base_prefix


@lru_cache(None)
def factors(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    return out


def phi(n):
    return prod((p-1)*p**(e-1) for p, e in factors(n).items())


@lru_cache(None)
def order(b, n):
    t = phi(n)
    for p in factors(t):
        while t % p == 0 and pow(b, t//p, n) == 1:
            t //= p
    assert pow(b, t, n) == 1
    return t


def bad_primes(n, p):
    bad = []
    for q, e in factors(n).items():
        if q == p:
            continue
        top = n // q**e
        if order(q, top) == order(q, top//p):
            bad.append(q)
    return bad


def original_count_excludes(n):
    for p, e in factors(n).items():
        if p == 2:
            continue
        bad = bad_primes(n, p)
        c = prod(q**factors(n)[q] for q in bad) // (2 if 2 in bad else 1)
        N = n//p
        lower = Fraction(p**3*phi(N), 2*N*(p*p-1))
        least = -(-lower.numerator//lower.denominator)
        E = phi(p**(e-1))
        if least**E > c**E*p:
            return True
    return False


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j*a*determinant([r[:j]+r[j+1:] for r in matrix[1:]])
               for j, a in enumerate(matrix[0]))


A = [1, 3, 4, 5, 9]
assert set(A) == {pow(3, i, 11) for i in range(5)}
M = []
for d in range(1, 11):
    pairs = [(r,t) for r in A for t in A if (r-t)%11 == d]
    assert len(pairs) == 2
    assert sum((r-t)%11 == d for r in A+[0] for t in A+[0]) == 3
    if d <= 4:
        (r,t),(v,w) = pairs
        M.append([int(j==r)-int(j==t)-int(j==v)+int(j==w) for j in A[1:]])
print("Five-cycle four-row determinant:", determinant(M))
assert abs(determinant(M)) == 11
assert pow(2,55,3*121) == 3*121-1 and 11 % 12 == 11
assert bad_primes(217800, 3) == [] and bad_primes(217800, 11) == [3]
assert order(2, 9*25*11) == 60 and order(2, 9*25*121) == 660
assert order(2, 15*121) == 220 and order(2, 15*11) == 20
assert 4*20*110 + 4*5*110 > Fraction(4,9)*24200
assert 11*3**10 < 4**10 and 5*25 > 11**2
assert 400*8712 == 2*1320**2
assert bad_primes(176400,7) == [] and 5*720*176400 == 25200**2
print("217800: 3-step good; top 11 bad only at 3; 8800+2200 exceeds the 3-coset capacity.")
print("217800: principal norm 9; final spectral demand", 400*8712, "capacity", 1320**2)
print("176400: five frequencies cost", 5*720*176400, "capacity", 25200**2)
for q,p,j in [(2,3,2),(5,3,2),(11,3,2),(3,11,5),(2,11,10),(5,11,5),
              (2,5,4),(3,5,4),(11,5,1),(2,7,3),(3,7,6),(5,7,6)]:
    v = factors(q**j-1)[p]
    assert v == (2 if (q,p)==(3,11) else 1)
print("Prime-power lifting valuations in both family arguments checked.")

limit = 10**6
rows = set()
for a in range(3, limit.bit_length()):
    odd_max = limit // 2**a
    b = 1
    while b**3 <= odd_max:
        if all(e == 1 for e in factors(b).values()):
            for u in range(1,isqrt(odd_max//b**3)+1,2):
                m = u*u*b**3
                ps = factors(m)
                if len(ps)>=2 and all(p%4!=3 or e%2==0 for p,e in ps.items()):
                    rows.add((2**a*m,a))
        b += 2
survivors = sorted((n,a) for n,a in rows if not original_count_excludes(n))
assert len(rows) == 304 and len(survivors) == 65
print("Owner's coset-count screen (exact):",len(rows),"candidates,",len(rows)-len(survivors),"excluded,",len(survivors),"survivors.")
print("Odd primes among the 65:", sorted(set().union(*(set(factors(n))-{2} for n,a in survivors))))
decisions = Counter()
left = []
for n,a in survivors:
    primes = set(factors(n))-{2}
    if a == 3:
        decisions["8m through 10^7 (425 earlier + 217800)"] += 1
    elif primes == {3,5} and not bad_primes(n,3) and not bad_primes(n,5):
        decisions["simultaneous 3,5 descent; A0 gives 8>4"] += 1
    elif primes == {3,11} and a == 4 and not bad_primes(n,3):
        decisions["two odd primes at 16 with descent"] += 1
    elif primes == {3,11} and a>4:
        m=n//2**a
        t=order(2,m)
        assert t%2==0 and pow(2,t//2,m)==m-1
        decisions["dyadic self-conjugacy gives a<=4"] += 1
    elif a == 4 and primes == {3,5,7}:
        decisions["16-family in sixteen.md"] += 1
    elif a == 4 and primes == {3,7,11} and not bad_primes(n,7):
        # Identical proof: primitive dyadic quartet, cap strictly below 5.
        u=n//(16*7**factors(n)[7])
        assert Fraction(16*48*u,49*6*phi(u))<5
        decisions["same 16-quartet bound at 7"] += 1
    else:
        left.append(n)
print("Further screens on the 65:",dict(decisions))
print("Unremoved by this specific list of screens:",left)
