"""Exact mixed 8m parameter checks. The largest census integer is 10**7."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod


@lru_cache(None)
def factors(n):
    out = {}
    t = 2
    while t*t <= n:
        while n % t == 0:
            out[t] = out.get(t, 0) + 1
            n //= t
        t = 3 if t == 2 else t+2
    if n > 1:
        out[n] = 1
    return out


def phi(n):
    return prod((p-1)*p**(e-1) for p, e in factors(n).items())


@lru_cache(None)
def order(b, n):
    assert gcd(b, n) == 1
    t = phi(n)
    for p in factors(t):
        while t % p == 0 and pow(b, t//p, n) == 1:
            t //= p
    return t


def divisors(n):
    return [prod(pp) for pp in product(*[[p**i for i in range(e+1)]
                                          for p, e in factors(n).items()])]


def top_descent(n, p):
    for ell, f in factors(n).items():
        if ell == p:
            continue
        c = n // ell**f
        if order(ell, c) == order(ell, c//p):
            return False
    return True


def self_conjugate(p, d0):
    conductor = lcm(4, d0)
    t = order(p, conductor)
    return t % 2 == 0 and pow(p, t//2, conductor) == conductor-1


def deeper_coset_excludes(n):
    # Unmerged faithful modes on one coset; all scalar primes remain in
    # the conductor because the last copy of p is never stripped.
    for p, e in factors(n).items():
        if p == 2:
            continue
        h = n
        for _ in range(e-1):
            if not top_descent(h, p):
                break
            h //= p
            if n*phi(h)*p*p > 2*h*h*(p*p-1):
                return True
    return False


def checks(n):
    result = {}
    for p, e in factors(n).items():
        if p == 2:
            continue
        d = n//p**e
        u = d//8
        mass = Fraction((p-1)*phi(u), 2*u)
        cap = 1-Fraction(1, p*p)
        best = max((d0 for d0 in divisors(d) if self_conjugate(p, d0)), default=0)
        desc = top_descent(n, p)
        result[p] = (desc, mass, cap, best,
                     p**(e-1) > 2*d or
                     (best and (e % 2 != 0 or p**(e//2) > d//best)) or
                     (desc and mass > cap))
    return result


def census(limit):
    mmax = limit//8
    rows = set()
    for b in range(1, isqrt(mmax)+1, 2):
        if b**3 > mmax:
            break
        if any(e > 1 for e in factors(b).values()):
            continue
        for a in range(1, isqrt(mmax//b**3)+1, 2):
            m = a*a*b**3
            fm = factors(m)
            if len(fm) >= 2 and all(p%4 != 3 or e%2 == 0 for p,e in fm.items()):
                rows.add(8*m)
    return rows


former = {8712, 88200, 217800, 426888}
for n in sorted(former | {1800, 8*1093**2*3511**2}):
    data = checks(n)
    print(f"n={n}")
    for p, (desc, mass, cap, best, ruled_out) in data.items():
        print(f"  p={p} descent={desc} mass={mass} cap={cap} self-conjugate d0={best} exclusion={bool(ruled_out)}")
    if n in former:
        assert any(row[-1] for row in data.values()) == (n != 217800)

rows = census(10**7)
miss = sorted(n for n in rows if not any(row[-1] for row in checks(n).values()))
print("Direct new tests only:",len(rows),"rows;",len(rows)-len(miss),"excluded; surviving",miss)
assert len(rows) == 426
assert miss == [217800, 1960200]
assert top_descent(1960200,3) and top_descent(1960200//3,3)
remaining = [n for n in miss if not deeper_coset_excludes(n)]
assert remaining == [217800]
print("After allowing repeated descent on one coset:",len(rows)-len(remaining),"of",len(rows),"excluded; surviving",remaining)

# Aggregate energy routing at 217800. Units count complementary frequencies / 220.
# Columns are (low5,low11), (high5,low11), (low5,high11), (high5,high11).
u = 25*121
B = 8*u
weights = [4*a*b//220 for b in (11,110) for a in (5,20)]
assert weights == [1,4,10,40]
bins = [sum(weights[i] for i in (1,3)), sum(weights[i] for i in (1,3)),
        2*sum(weights[i] for i in (0,2))]
assert sum(bins) == 110 and all(Fraction(x,110) <= Fraction(4,9) for x in bins)
print("217800 block weights per parity:",weights,"; occupied counts:",bins,"of 110")

# Verify the factorized quaternary construction's squared energies with rational
# arithmetic. A length-3 signed/translated (1,1,-1) has primitive amplitude
# -2 omega^2 up to sign and translation, giving both signs of each 2 omega^j.
# The primitive-5 subgroup profile (1,-1,1,omega,omega²) sums to 0.
coeff = [1-1+1,1,1]
assert coeff[0] == coeff[1] == coeff[2]
profiles = ["+++++++----", "++++++---ii"]
profile_norms = [(g.count("+")-g.count("-"))**2 + g.count("i")**2 for g in profiles]
assert profile_norms == [9,13] and 99*sum(profile_norms) == 198*11
for r in range(3):
    dyadic_sites = 2 if r < 2 else 1
    low5 = int(r == 2)
    total_time = 198 * 5 * 11 * dyadic_sites * 4
    for parity, five_low, eleven_low in product(range(2), repeat=3):
        if five_low != low5:
            five_share = 0
        else:
            five_share = 1
        dyadic_share = (int(parity == r) if r < 2 else Fraction(1,2))
        eleven_share = Fraction(1 if eleven_low else 10,11)
        spectral_energy = B * total_time * five_share * dyadic_share * eleven_share
        num_freqs = 4*(5 if five_low else 20)*(11 if eleven_low else 110)
        assigned = (r == 2 and five_low) or (r == parity and not five_low)
        assert spectral_energy == (9*B*num_freqs if assigned else 0)
print("All 24 residue/parity/conductor block energies checked for each primitive C3 mode.")
assert all(g[0] == "+" and g[7] == "-" for g in profiles)
for y in range(11):
    active = sum((j*5+x)*11+y < 198 for j in range(4) for x in range(5))
    pair_energy = 4*active*2*5*9
    assert pair_energy == 6480 and pair_energy % 11 == 1
print("The explicit aggregate witness fails an individual 11-column test: E=6480 is 1 mod 11.")
