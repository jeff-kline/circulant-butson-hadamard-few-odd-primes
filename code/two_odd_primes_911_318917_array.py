"""Check the ingredients of the explicit control without allocating a length-n row."""
from fractions import Fraction
from math import isqrt


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))


s, large = 911, 318917
n = 8 * (s * large) ** 2
assert prime(s) and prime(large) and n == 675277191693534152
for p, q in ((s, large), (large, s)):
    assert pow(q, p-1, p*p) == 1
    digit = (pow(q, p-1, p**3)-1) // (p*p)
    assert digit == {911: 183, 318917: 242589}[p]
    assert pow(2, p-1, p*p) != 1
    assert (q-1) % p != 0 and q*q > p
print("n =", n, "both opposite-base valuations exactly 2; neither dyadic base exceptional")
assert pow(s, (large-1)//2, large) == large-1 and large % 8 == 5
assert all(r <= 16*b*b for r, b in ((s, large), (large, s)))
print("column bounds pass; ord_318917(911) is divisible by four")

# A one-way case missed by the two-prime theorem but caught by the column bound.
p = 20771
assert prime(p) and pow(5, p-1, p*p) == 1 and pow(p, 4, 25) == 6
assert (p-1) % 5 == 0 and pow(2, (p-1)//5, p) == 6215
assert p > 16 * 25
print("s=5, P=20771, e=f=2: escapes the theorem; violates P <= 400")

support = {j*j % s for j in range(s)}
correlations = [sum((j+d) % s in support for j in support) for d in range(s)]
assert correlations == [456] + [228] * (s-1)
print("embedded 911-term support: weight 456; 910 off-peak overlaps all 228")

# Exact Gaussian correlation using integer coordinate pairs.
h8 = [(1, 0), (0, -1), (0, -1), (0, -1),
      (1, 0), (0, 1), (0, -1), (0, 1)]
for shift in range(8):
    real, imag = 0, 0
    for j, (a, b) in enumerate(h8):
        c, d = h8[(j+shift) % 8]
        real += a*c+b*d
        imag += b*c-a*d
    assert (real, imag) == ((8, 0) if shift == 0 else (0, 0))
assert sum(b != 0 for _, b in h8) == 6
assert 456 % 8 == 0 and all((2*c) % 8 == 0 for c in correlations)
print("control factors: dyadic norm 8; cross terms vanish mod 8; 2DD* vanishes mod 8")
print("217800 high and low block sizes:", 4*20*110, 4*5*110,
      "capacity:", Fraction(4*24200, 9))
