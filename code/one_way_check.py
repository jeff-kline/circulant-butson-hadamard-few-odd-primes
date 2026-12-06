"""Arithmetic certificates for the M1 and square-conductor arguments."""
from fractions import Fraction as F
from math import ceil, comb, isqrt


def primes_to(limit):
    return [p for p in range(2, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def log_upper(x):
    # log(x) = 2 atanh((x-1)/(x+1)); bound the remaining absolute tail.
    t = (x - 1) / (x + 1)
    terms = 12
    series = sum(2*t**(2*j+1)/(2*j+1) for j in range(terms))
    return series + 2*abs(t)**(2*terms+1)/((2*terms+1)*(1-t*t))


def trace_bound():
    def derivative_numerator(t):
        return 10*t*t - 23*t + 8

    for low, high in [(F(427, 1000), F(428, 1000)),
                      (F(1872, 1000), F(1873, 1000))]:
        assert derivative_numerator(low)*derivative_numerator(high) < 0
        lower = low - F(4, 5)*log_upper(high) - F(1, 2)*log_upper(
            max(abs(low-1), abs(high-1)))
        assert lower > F(69, 50)

    assert log_upper(F(3)) < F(11, 10)
    assert log_upper(F(5)) < 2
    assert F(69, 50) - F(13, 10)*F(11, 10)/54 > F(4, 3)
    assert F(69, 50) - F(13, 10)*2/20 > 1
    assert F(45, 64)**54 < F(1, 3**6)
    print("trace inequality: both minima > 69/50; degree-six norm comparison strict")


def small_exponents():
    for s, cutoff, expected in [(3, 1296, [11]), (5, 400, [])]:
        primes = [p for p in primes_to(cutoff) if p >= 11]
        survivors = [p for p in primes if pow(s, p-1, p*p) == 1]
        assert survivors == expected
        print(f"base {s}, 11 <= P <= {cutoff}, {len(primes)} primes: {survivors}")
    assert pow(2, 10, 11) == 1 and 10 % 3 != 0
    assert 4**6*7 < 6**6 and 4**20*5 < 5**20


if __name__ == "__main__":
    trace_bound()
    small_exponents()
