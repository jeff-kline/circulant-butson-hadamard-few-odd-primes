"""Exact checks for the oscillation bound on the
flat integral control CW(121,81), and the arithmetic of the test pair."""
from math import log

M = 3**6  # work in W = (Z/3^6)[x]/(x^5 - x + 1), unramified over Z_3


def mul(a, b):
    c = [0] * 9
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i + j] += u * v
    for k in range(8, 4, -1):  # x^5 = x - 1
        t = c[k]
        c[k] = 0
        c[k - 4] += t
        c[k - 5] -= t
    return [v % M for v in c[:5]]


def power(a, e):
    r = [1, 0, 0, 0, 0]
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


def val(a):
    """3-adic valuation of an element of W (6 means 0 mod 3^6)."""
    k = 0
    while k < 6 and all(v % 3**(k + 1) == 0 for v in a):
        k += 1
    return k


def trace_row():
    pw = (1, 0, 0, 0, 0)
    pws = []
    for _ in range(242):
        pws.append(pw)
        a, b, c, d, e = pw
        pw = (-e % 3, (a + e) % 3, b, c, d)
    row = []
    for j in range(121):
        terms = [pws[(2 * j * 3**k) % 242] for k in range(5)]
        tr = tuple(sum(c) % 3 for c in zip(*terms))
        assert tr[1:] == (0, 0, 0, 0)
        row.append((0, 1, -1)[tr[0]])
    return row


def main():
    row = trace_row()
    assert [sum(a * row[(j + s) % 121] for j, a in enumerate(row))
            for s in range(121)] == [81] + [0] * 120
    # Teichmueller lift of an element of order 121
    w = power([0, 1, 0, 0, 0], 2 * 243**6)
    one = [1, 0, 0, 0, 0]
    assert power(w, 121) == one and power(w, 11) != one
    wp = [power(w, t) for t in range(121)]

    def ev(coeffs, t):  # sum_j coeffs[j] * w^(t j)
        s = [0] * 5
        for j, a in enumerate(coeffs):
            if a:
                s = [(u + a * v) % M for u, v in zip(s, wp[t * j % 121])]
        return s

    H3 = [1, 3, 9, 5, 4]  # <3> mod 11
    print("CW(121,81): primes of Q(zeta_121) above 3 <-> t in (Z/121)^*/<3>;"
          " a_t = v(A(w^t))")
    for t0, name in [(1, "Q"), (2, "Qbar")]:
        assert (t0 % 11 in H3) == (t0 == 1)
        a = [val(ev(row, t0 * (1 + 11 * u) % 121)) for u in range(11)]
        abar = [val(ev(row, -t0 * (1 + 11 * u) % 121)) for u in range(11)]
        assert all(x + y == 4 for x, y in zip(a, abar))
        osc = max(a) - min(a)
        # slices x_r = sum_v row[r+11v] zeta_11^v at zeta_11 = w^(11 t0)
        vx, vxb = [], []
        for r in range(11):
            sl = [row[r + 11 * v] for v in range(11)]
            vx.append(val(ev_slice(sl, wp, 11 * t0)))
            vxb.append(val(ev_slice(sl, wp, -11 * t0)))
        vy = [x + y for x, y in zip(vx, vxb)]
        assert all(v < 6 for v in vx + vxb)
        assert all(x >= min(a) for x in vx)
        assert all(x >= 4 - max(a) for x in vxb)
        assert all(y >= 4 - osc for y in vy)
        print(f" orbit over {name}: a_j = {a}, osc = {osc}")
        print(f"   v_{name}(x_r)      = {vx}")
        print(f"   v_{name}(x_r xbar_r) = {vy}  (Lemma C bound: >= {4 - osc})")
    print(" all 11 slices nonzero; f = 4")

    s, P = 911, 318917
    for p, q in [(P, s), (s, P)]:
        assert pow(q, p - 1, p * p) == 1 and pow(q, p - 1, p**3) != 1
        assert pow(2, p - 1, p * p) != 1
        assert (q - 1) % p != 0 and (q * (q - 1)) % p != 0
        lb = p * (1 - 1 / q) * (1 - 1 / p) / (4 * (1 - 1 / p**2))
        corr = p ** (1 / (p - 1))
        need = log(lb / corr) / log(q)
        print(f"top {p}-step, mover {q}: lower bound on occupied cosets "
              f"{lb:.1f}; q = {q}, q^2 = {q*q}; needs mean osc >= {need:.4f}"
              f" ({'window: extreme orbits forced' if need > 1 else 'no window'})")


def ev_slice(sl, wp, t):
    s = [0] * 5
    for v, a in enumerate(sl):
        if a:
            s = [(x + a * y) % M for x, y in zip(s, wp[t * v % 121])]
    return s


if __name__ == "__main__":
    main()
