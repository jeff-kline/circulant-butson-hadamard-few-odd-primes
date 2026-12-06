"""Checks for write-out lane W2 (Theorem 3 cases (iii) a=3, (iv), (v), joint
{3,5} descent, Proposition 217800 family).  Exact integer arithmetic only.
Run: python -I -B check_w2.py > check_w2.log
"""
from fractions import Fraction as Fr
from math import gcd

FAIL = []


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def lcm(a, b):
    return a // gcd(a, b) * b


def ord_pk(b, p, k):
    """multiplicative order of b modulo p^k (gcd(b,p)=1)."""
    if k == 0:
        return 1
    m = p ** k
    g = (p - 1) * p ** (k - 1) if p != 2 else 2 ** (k - 1)
    if p == 2 and k == 1:
        return 1
    o = g
    for r in factor(g):
        while o % r == 0 and pow(b, o // r, m) == 1:
            o //= r
    return o


def ord_mod(b, fac):
    """order of b modulo prod p^k given as dict fac."""
    o = 1
    for p, k in fac.items():
        o = lcm(o, ord_pk(b, p, k))
    return o


def fixed_at(l, p, fac):
    """is l fixed at p in n = prod fac (definition in the paper's introduction)."""
    nl = {r: k for r, k in fac.items() if r != l}
    nlp = dict(nl)
    nlp[p] -= 1
    return ord_mod(l, nl) > ord_mod(l, nlp)


def descends(p, fac):
    assert fac[p] >= 2 and (p != 2 or fac[p] >= 3)
    return all(fixed_at(l, p, fac) for l in fac if l != p)


def phi_ratio(primes):
    r = Fr(1)
    for p in primes:
        r *= Fr(p - 1, p)
    return r


def primes_upto(N):
    s = bytearray([1]) * (N + 1)
    s[0] = s[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
    return [i for i in range(N + 1) if s[i]]


SMALLP = primes_upto(3000)

# ---------------------------------------------------------------- Task 1
print("== Task 1: a=3, 3 descends, q>=11")
# orbit of odd frequencies in C_8: v = 1 mod 4 gives {k,5k}; quarter turn adds 2
orb = {1 * v % 8 for v in (1, 5)}
check(orb == {1, 5}, "Galois orbit of k=1 in C_8 under v=1 mod 4 is {1,5}")
check({(k + 2) % 8 for k in orb} | orb == {1, 3, 5, 7}, "orbit + quarter turn = all odd k")
# capacity: (p-1) phi(u)/u |S|/d <= 1-1/p^2 with p=3, u=q^f, |S|=4, d=8
for q in SMALLP:
    if q < 5:
        continue
    lhs = 2 * Fr(q - 1, q) * Fr(4, 8)
    holds = lhs <= Fr(8, 9)
    if q >= 11:
        assert not holds, q
    else:
        assert holds, q
check(True, "capacity at |S|=4,d=8,p=3 fails exactly for q>=11 (q=5,7 pass), primes q<3000")
# |S_r| <= 4qd/(9(q-1)) < d/2 for q >= 11
check(all(Fr(4 * q, 9 * (q - 1)) < Fr(1, 2) for q in SMALLP if q >= 11),
      "4q/(9(q-1)) < 1/2 for all q>=11")
check(Fr(4 * 7, 9 * 6) >= Fr(1, 2), "4q/(9(q-1)) >= 1/2 at q=7 (so q>=11 is needed)")
# q in {5,7}: q descends in 2^a 3^e q^f
ok = True
for q in (5, 7):
    for a in range(3, 11):
        for e in range(2, 6):
            for f in range(2, 6):
                ok &= descends(q, {2: a, 3: e, q: f})
check(ok, "q in {5,7} descends in 2^a 3^e q^f, 3<=a<=10, 2<=e,f<=5")
check(pow(2, 4, 25) != 1 and pow(3, 4, 25) != 1 and pow(2, 3, 49) != 1 and pow(3, 6, 49) != 1,
      "2^4,3^4 != 1 mod 25 and 2^3,3^6 != 1 mod 49")
check(ord_pk(2, 5, 1) == 4 and ord_pk(3, 5, 1) == 4 and ord_pk(2, 7, 1) == 3 and ord_pk(3, 7, 1) == 6,
      "ord_5(2)=ord_5(3)=4, ord_7(2)=3, ord_7(3)=6")

# ---------------------------------------------------------------- Task 2
print("== Task 2: case (iv), compression with d0 = 4 r^j")


def legendre(a, p):
    t = pow(a, (p - 1) // 2, p)
    return -1 if t == p - 1 else t


P3 = [p for p in SMALLP if p % 4 == 3 and p < 400]
npairs = 0
ok_orient = ok_minus1 = True
for i, p in enumerate(P3):
    for q in P3[i + 1:]:
        npairs += 1
        lp, lq = legendre(p, q), legendre(q, p)
        if sorted((lp, lq)) != [-1, 1]:
            ok_orient = False
        s, r = (p, q) if lp == -1 else (q, p)
        for j in range(1, 4):
            o = ord_pk(s, r, j)
            if o % 2 or (o // 2) % 2 == 0:
                ok_minus1 = False
            mp = o // 2
            if pow(s, mp, 4 * r ** j) != 4 * r ** j - 1:
                ok_minus1 = False
check(ok_orient, f"QR: exactly one of (p/q),(q/p) is -1 for all {npairs} pairs p<q<400, p=q=3 mod 4")
check(ok_minus1, "for the nonresidue s mod r: ord_{r^j}(s)=2*odd and s^(ord/2) = -1 mod 4r^j, j=1..3")
check(pow(11, 3, 36) == 35, "8712: 11^3 = -1 mod 36")
check(legendre(3, 11) == 1 and legendre(11, 3) == -1, "8712: orientation s=11, r=3")
# the bound s^{E/2} <= D/d0 = 2^{a-2}: fails at a=3 for every s>=3, E>=2
check(all(s ** (E // 2) > 2 for s in (3, 7, 11) for E in (2, 4, 6)), "s^{E/2} > 2 = 8r^j/(4r^j)")
# ell^1 lower bound: nonzero pi*w has |Re|+|Im| >= 2
check(min(abs((a - b)) + abs(a + b) for a in range(-3, 4) for b in range(-3, 4) if (a, b) != (0, 0)) == 2,
      "nonzero (1+i)w has Gaussian l1 norm >= 2")

# ---------------------------------------------------------------- Task 3
print("== Task 3: case (v)")
# (a) q fails to descend  <=>  q^f | 2^{q-1}-1 or q^f | 3^{q-1}-1   (q>=5)
ok = True
cnt = 0
for q in [p for p in SMALLP if 5 <= p <= 1200] + [1093]:
    for a in (3, 7, 9):
        for e in (2, 3):
            for f in (2, 3):
                fac = {2: a, 3: e, q: f}
                lhs = not descends(q, fac)
                rhs = (pow(2, q - 1, q ** f) == 1) or (pow(3, q - 1, q ** f) == 1)
                ok &= (lhs == rhs)
                cnt += 1
check(ok, f"q non-descent <=> q^f | 2^(q-1)-1 or 3^(q-1)-1 ({cnt} cases incl. q=1093, 11)")
check(not descends(11, {2: 7, 3: 2, 11: 2}) and descends(11, {2: 7, 3: 2, 11: 3}),
      "q=11 (3^5=1 mod 121): moved at f=2, descends at f=3")
# (b) 2 fails to descend  =>  q = 1 mod 2^{a-2} or q = -1 mod 2^{a-1}; and exact form
ok_nec = ok_exact = True
cnt = 0
for q in [p for p in SMALLP if 5 <= p <= 3000]:
    for a in range(3, 13):
        for e in (2, 3):
            for f in (2,):
                fac = {2: a, 3: e, q: f}
                fail2 = not descends(2, fac)
                cnt += 1
                nec = (q - 1) % 2 ** (a - 2) == 0 or (q + 1) % 2 ** (a - 1) == 0
                if fail2 and not nec:
                    ok_nec = False
                # exact: 3 moved <=> v2(ord_{q^f}(3)) >= a-2 ; q moved <=> v2(ord(q mod 2^a 3^e)) unchanged
                o3 = ord_pk(3, q, f)
                v = (o3 & -o3).bit_length() - 1
                moved3 = v >= a - 2 if a >= 4 else not fixed_at(3, 2, fac)
                if a >= 4 and moved3 != (not fixed_at(3, 2, fac)):
                    ok_exact = False
                if q % 4 == 1:
                    t = ((q - 1) & -(q - 1)).bit_length() - 1
                    w = ((ord_pk(q, 3, e)) & -ord_pk(q, 3, e)).bit_length() - 1
                    movedq = (t >= a) or (t == a - 1 and w == 1)
                else:
                    t = ((q + 1) & -(q + 1)).bit_length() - 1
                    movedq = t >= a - 1
                if movedq != (not fixed_at(q, 2, fac)):
                    ok_exact = False
check(ok_nec, f"2 not descending => q=1 mod 2^(a-2) or q=-1 mod 2^(a-1) ({cnt} cases, q<3000, 3<=a<=12)")
check(ok_exact, "exact criteria: 3 moved at 2 <=> 2^(a-2) | ord_{q^f}(3) (a>=4); q moved <=> stated v2 conditions")
check(all(ord_pk(3, 2, a) == 2 ** (a - 2) for a in range(3, 20)), "ord_{2^a}(3) = 2^(a-2), a>=3")
# index-6 inequality: (1-1/q) + 1/9 > 1 iff q > 9
check(all((Fr(q - 1, q) + Fr(1, 9) > 1) == (q > 9) for q in range(5, 200)), "(1-1/q)+1/9>1 iff q>9")
# phi(h)/2 * n = (1-1/q) h^2 for h = n/6 = 2^{a-1} 3^{e-1} q^f
for (a, e, f, q) in [(7, 2, 2, 11), (9, 3, 2, 13), (7, 2, 3, 17)]:
    n = 2 ** a * 3 ** e * q ** f
    h = n // 6
    ph = h * phi_ratio([2, 3, q])
    assert n * ph / 2 == Fr(q - 1, q) * h * h
check(True, "n*phi(h)/2 = (1-1/q) h^2 with h=n/6 (spot checks)")
# example 139392 = 128*9*121 from the source note
fac = {2: 7, 3: 2, 11: 2}
check(descends(3, fac) and descends(2, fac) and not descends(11, fac), "139392: 3 and 2 descend, 11 does not")
# the sieve
PR = primes_upto(10 ** 7)
cand = [q for q in PR if q >= 11 and (q % 32 == 1 or q % 64 == 63)]
check(len(cand) == 62226, f"number of primes 11<=q<=1e7 with q=1 mod 32 or q=-1 mod 64: {len(cand)}")
hits = [q for q in cand if pow(2, q - 1, q * q) == 1 or pow(3, q - 1, q * q) == 1]
check(hits == [], f"Wieferich (base 2 or 3) hits among them: {hits}")
w2 = [q for q in PR if q > 2 and pow(2, q - 1, q * q) == 1]
w3 = [q for q in PR if q > 3 and pow(3, q - 1, q * q) == 1]
print("     base-2 Wieferich primes <=1e7:", w2, [(q % 32, q % 64) for q in w2])
print("     base-3 Wieferich primes <=1e7:", w3, [(q % 32, q % 64) for q in w3])
check(w2 == [1093, 3511] and w3 == [11, 1006003], "control: known Wieferich primes found by the same test")

# ---------------------------------------------------------------- Task 4
print("== Task 4: joint {3,5} descent")
ok = True
for a in range(1, 9):
    for e in range(2, 6):
        for f in range(2, 6):
            ok &= descends(3, {2: a, 3: f, 5: e})
check(ok, "3 descends in 2^a 3^f 5^e, 1<=a<=8, 2<=e,f<=5")
for (a, e, f) in [(2, 2, 2), (3, 2, 2), (5, 3, 4), (7, 5, 2)]:
    n = 2 ** a * 3 ** f * 5 ** e
    h0 = n // 15
    ratio = Fr(n) * (h0 * phi_ratio([2, 3, 5])) / 2 / (h0 * h0)
    assert ratio == 2, ratio
check(True, "n*phi(h0)/2 / h0^2 = 2 for h0=n/15 (the '2 <= 1')")
check(Fr(1, 4) * Fr(2, 3) <= Fr(6, 25), "p=5,q=3 passes the one-step capacity ((1-1/3)/4 <= 6/25): joint step needed")
# degree [Q(zeta_n):Q(zeta_{n/M})] = M when every prime of M divides n/M
for n, M in [(1800, 15), (2 ** 7 * 9 * 121, 6), (8 * 9 * 25 * 121, 15)]:
    ph = lambda x: x * phi_ratio(factor(x).keys())
    assert ph(n) / ph(n // M) == M
check(True, "phi(n)/phi(n/M) = M in the joint-step examples")
# CRT: r mod 15 determined by (zeta_3^r, zeta_5^r)
check(len({(r % 3, r % 5) for r in range(15)}) == 15, "r mod 15 <-> (r mod 3, r mod 5)")
check(len({(r % 2, r % 3) for r in range(6)}) == 6, "r mod 6 <-> (r mod 2, r mod 3)")
# exponent sums for the relative norm
ok = True
for n in [8 * 9 * 25, 2 ** 7 * 9 * 121, 16 * 49]:
    for l in factor(n):
        if n % (l * l) or (l == 2 and n % 8):
            continue
        s = sum(pow(1 + n // l, k, n) for k in range(l)) % n
        if l == 2:
            ok &= (s == (2 + n // 2) % n) and gcd(1 + n // 4, n) == 1
        else:
            ok &= (s == l % n)
check(ok, "exponent sum = l mod n for odd l; = 2+n/2 = 2(1+n/4), 1+n/4 a unit, for l=2")

# ---------------------------------------------------------------- Task 5
print("== Task 5: 8*3^a*5^b*11^c")
ok_cover = True
table = []
for a in range(2, 7):
    for b in range(2, 7):
        for c in range(2, 7):
            fac = {2: 3, 3: a, 5: b, 11: c}
            d3 = descends(3, fac)
            d5 = descends(5, fac)
            d11 = descends(11, fac)
            d3b = a >= 3 and descends(3, {2: 3, 3: a - 1, 5: b, 11: c})
            if d11 != (c >= 3) or d5 != (b >= 3) or not d3 or d3b != (a >= 3):
                ok_cover = False
                print("     unexpected pattern", a, b, c, d3, d3b, d5, d11)
            covered = d11 or (d3 and d3b) or d5
            if (a, b, c) == (2, 2, 2):
                ok_cover &= not covered
            else:
                ok_cover &= covered
check(ok_cover, "for 2<=a,b,c<=6: 3 always descends; 3 descends again in n/3 iff a>=3; "
      "5 descends iff b>=3; 11 descends iff c>=3; only (2,2,2) uncovered")
# order facts used
check(ord_pk(2, 11, 1) == 10 and pow(2, 10, 121) != 1, "ord_11(2)=10, 2^10 != 1 mod 121")
check(ord_pk(3, 11, 1) == 5 and pow(3, 5, 121) == 1 and pow(3, 5, 1331) != 1, "ord_11(3)=5, v_11(3^5-1)=2")
check(ord_pk(5, 11, 1) == 5 and pow(5, 5, 121) != 1, "ord_11(5)=5, 5^5 != 1 mod 121")
check(all(ord_pk(x, 3, 1) == 2 and pow(x, 2, 9) != 1 for x in (2, 5, 11)), "ord_3 of 2,5,11 is 2; squares != 1 mod 9")
check(ord_pk(2, 5, 1) == 4 and pow(2, 4, 25) != 1 and ord_pk(3, 5, 1) == 4 and pow(3, 4, 25) != 1,
      "ord_5(2)=ord_5(3)=4, lift to 25")
check(ord_pk(11, 5, 1) == 1 and (11 - 1) % 25 != 0, "11 = 1 mod 5, v_5(11-1)=1")
check(ord_pk(2, 11, 2) == 110 and ord_pk(3, 11, 2) == 5, "ord_121(2)=110 (one factor 5), ord_121(3)=5")
# inequalities
check(10 * phi_ratio([3, 5]) * Fr(1, 2) == Fr(8, 3) and Fr(8, 3) > Fr(120, 121), "c>=3: 8/3 > 120/121")
check(4 * phi_ratio([3, 11]) * Fr(1, 2) == Fr(40, 33) and Fr(40, 33) > Fr(24, 25), "b>=3: 40/33 > 24/25")
for (a, b, c) in [(3, 2, 2), (4, 3, 2), (3, 2, 5)]:
    n = 8 * 3 ** a * 5 ** b * 11 ** c
    h = n // 9
    lhs = Fr(n) * h * phi_ratio([2, 3, 5, 11]) / 2
    assert lhs / (h * h) == Fr(12, 11)
check(True, "a>=3: n*phi(h)/2 = (12/11) h^2 with h=n/9  (A0 form 48/11 > 4)")
check(3 * 2 * Fr(4, 5) * Fr(10, 11) == Fr(48, 11), "A0 product 3*2*(4/5)*(10/11) = 48/11")

print()
print("FAILURES:", len(FAIL))
for m in FAIL:
    print("  ", m)
