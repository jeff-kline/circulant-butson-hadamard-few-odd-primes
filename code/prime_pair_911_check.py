"""Exact arithmetic for Proposition 8.11 (length 8*911^2*318917^2).

Checks the hypotheses used in the proof and the trace inequality
    d t - t(t-1)/h <= q^2 <= d t + C + t/h
for every admissible t, with exact rationals.
"""
from fractions import Fraction as Fr
from math import floor
from sympy import isprime, n_order

p, q = 318917, 911
n = 8 * p**2 * q**2
print("n =", n)
assert isprime(p) and isprime(q)
print("p mod 8 =", p % 8, "; q mod 4 =", q % 4, "; -q mod 8 =", (-q) % 8)
assert p % 8 == 5 and q % 4 == 3 and (-q) % 8 in (1, 5)
assert ((p - 1) // 4) % 2 == 1
assert pow(q, p - 1, p * p) == 1 and pow(p, q - 1, q * q) == 1
print("both congruences: q^(p-1) = 1 mod p^2:", pow(q, p - 1, p * p) == 1,
      "; p^(q-1) = 1 mod q^2:", pow(p, q - 1, q * q) == 1)
d = n_order(q, p); h = (p - 1) // d
print("d = ord_p(q) =", d, "; h =", h)
assert d == 24532 and h == 13 and d * h == p - 1
print("2^(p-1) mod p^2 =", pow(2, p - 1, p * p))
assert pow(2, p - 1, p * p) != 1
o = n_order(2, q * q)
print("ord_{q^2}(2) =", o, "; divisible by p:", o % p == 0)
assert o == 82901 and o % p != 0
C = Fr(4 * q**3 * (p + 1), p**2)
print("C =", float(C), "< 9483:", C < 9483)
assert C < 9483
tmax = floor(Fr(2 * (p - 1) * q**2, p * d))
print("t_max =", tmax)
assert tmax == 67
Q = q * q
hi33 = max(d * t + C + Fr(t, h) for t in range(0, 34))
lo34 = min(d * t - Fr(t * (t - 1), h) for t in range(34, tmax + 1))
print("max right side, t<=33 :", float(hi33))
print("min left side, 34<=t<=67:", float(lo34))
print("q^2 =", Q)
assert hi33 < 819042 and lo34 > 834001
bad = [t for t in range(tmax + 1)
       if d * t - Fr(t * (t - 1), h) <= Q <= d * t + C + Fr(t, h)]
print("admissible t:", bad)
assert bad == []
print("ALL CHECKS PASS")
