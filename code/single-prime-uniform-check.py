"""Exact arithmetic for the single-odd-prime proof. No sequence enumeration."""
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def dyadic_base(p):
    return valuation(p - 1, 2) if p % 4 == 1 else valuation(p + 1, 2) + 1


odd_primes = [n for n in range(3, 33, 2) if is_prime(n)]
print("p and 2^(p-1) modulo p^2 for the even-order branch bound p <= 32")
for p in odd_primes:
    residue = pow(2, p - 1, p*p)
    assert residue != 1
    print(p, residue)

for order in (1, 3, 5, 7):
    mersenne = 2**order - 1
    assert mersenne == 1 or (is_prime(mersenne) and mersenne % 4 == 3)
print("Odd possible orders 1,3,5,7 yield 1,7,31,127.")

assert pow(2, 6, 49) != 1
assert dyadic_base(3) == 3
for p, index in ((3, 6), (5, 5), (7, 7)):
    assert index * (p - 1) >= 4*p
print("Index M*(p-1) is 12,20,42 versus strict bounds 12,20,28 for p=3,5,7.")

p = 3511
assert is_prime(p) and dyadic_base(p) == 4
assert 2**(dyadic_base(p) + 2 - valuation(p + 1, 2)) == 8 < p
print("3511: a <= 6, and the compressed coefficient bound requires 3511^(e/2) <= 8 for even e.")
