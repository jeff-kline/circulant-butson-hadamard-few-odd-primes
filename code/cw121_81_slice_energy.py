"""Exact checks on one trace construction and its slice energies."""
from fractions import Fraction
from math import isqrt


def trace_row():
    # Multiplication by x modulo x^5 - x + 1 over F_3.
    power = (1, 0, 0, 0, 0)
    powers = []
    for _ in range(242):
        powers.append(power)
        a, b, c, d, e = power
        power = (-e % 3, (a + e) % 3, b, c, d)
    assert power == powers[0] and len(set(powers)) == 242
    row = []
    for j in range(121):
        terms = [powers[(2 * j * 3**k) % 242] for k in range(5)]
        trace = tuple(sum(coordinate) % 3 for coordinate in zip(*terms))
        assert trace[1:] == (0, 0, 0, 0)
        row.append((0, 1, -1)[trace[0]])
    return row


def autocorrelations(row):
    return [sum(a * row[(j + shift) % len(row)].conjugate()
                for j, a in enumerate(row)) for shift in range(len(row))]


def primitive_energies(row):
    # Sum over the ten nontrivial characters of the cyclic fiber of order 11.
    return [11 * sum(x*x for x in row[r::11]) - sum(row[r::11])**2
            for r in range(11)]


def main():
    # At this mutually exceptional square pair, the dyadic prime is fixed
    # in both top steps and the opposite inertia group has prime-to-step order.
    for p, q in [(318917, 911), (911, 318917)]:
        assert all(p % d for d in range(2, isqrt(p) + 1))
        assert pow(q, p-1, p*p) == 1 and pow(2, p-1, p*p) != 1
        assert (q-1) % p != 0
    print("911 and 318917: reciprocal exceptions; both difference-rank tests apply")
    assert pow(3, 5, 121) == 1 and pow(3, 1, 11) != 1
    assert pow(2, 10, 121) != 1 and pow(2, 10, 11) == 1
    row = trace_row()
    assert autocorrelations(row) == [81] + [0] * 120
    assert sum(row) == 9 and all(row[j] == row[3*j % 121] for j in range(121))
    assert all(len(set(row[r::11])) > 1 for r in range(11))
    dilated = [row[2*j % 121] for j in range(121)]
    first, second = primitive_energies(row), primitive_energies(dilated)
    assert [a+b for a, b in zip(first, second)] == [60] + [156] * 10
    print("trace row: norm 81; 120 zero sidelobes; 11 occupied slices")
    print("primitive energy, original:", first)
    print("primitive energy, dilated: ", second)

    # Gaussian values here have small integer coordinates, exactly representable.
    h = [1, -1j, -1j, -1j, 1, 1j, -1j, 1j]
    assert autocorrelations(h) == [8] + [0] * 7
    for a, b in zip(h, h[4:] + h[:4]):
        assert a == b or a == -b  # both parity components are Gaussian integral

    fraction = Fraction(1, 27)  # t=3, f=10
    center = 10*fraction + (1-fraction)*Fraction(30, 81)
    other = (1-fraction)*Fraction(78, 81)
    capacity = 1-Fraction(1, 121)
    assert center < capacity and other < capacity
    assert Fraction(78, 81) < capacity  # also in the limit t -> infinity
    assert center + 10*other == 10
    print("t=3: singleton fraction =", fraction)
    print("primitive energy / full slice capacity:", center, "(center),",
          other, "(each other); available after projection reserve:", capacity)


if __name__ == "__main__":
    main()
