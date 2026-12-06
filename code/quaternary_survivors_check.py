"""Exact checks for the two quaternary exclusions and the 352800 target."""
from fractions import Fraction as F
import sys


def order(base, modulus):
    residue = base % modulus
    exponent = 1
    while residue != 1:
        residue = residue*base % modulus
        exponent += 1
    return exponent


def steps(n, p, powers):
    return [(order(q, n//power), order(q, n//power//p))
            for q, power in powers.items() if q != p]


assert sys.prefix != sys.base_prefix
n = 16*9*25*121
factors = {2: 16, 3: 9, 5: 25, 11: 121}
assert all(x == 3*y for x, y in steps(n, 3, factors))
assert F(8, 9)*16/(2*F(4, 5)*F(10, 11)) == F(88, 9)
assert 8*25*2*110*n > F(8, 9)*(n//3)**2
assert pow(2, 55, 363) == 362 and 11 % 12 == 11
assert 11*3**10 < 4**10 and 5**3 > 11**2
assert n//25 == 11**2*16*9
assert 400*(n//25) == 2640**2
assert F(9, 4)*F(2, 3)*F(4, 5)*F(10, 11) == F(12, 11)
print('435600: 3 descends; high bin <=88/9; mixed-bin demand exceeds capacity')
print('400 x 17424 = 2640^2; disjoint energy >=880^2 =', 880**2)

n = 64*9*25*49
factors = {2: 64, 3: 9, 5: 25, 7: 49}
for p in (2, 7):
    pairs = steps(n, p, factors)
    assert all(x == p*y for x, y in pairs)
    print(f'705600: top {p} orders (before, after) = {pairs}')
assert F(14, 4)*F(2, 3)*F(4, 5)*F(6, 7) == F(8, 5)
print('joint index 14: required energy / available energy = 8/5')

base = 32*9*25
assert order(7, base) == order(7, base//2) == 12
high = 6*F(2, 3)*F(4, 5)*F(8, 32)
assert F(48, 49)*8/high == F(480, 49)
assert high == F(4, 5) and high + high/4 > F(48, 49)
assert high + high/2 > F(48, 49)
print('352800: high/high bins have size 8; both mixed classes avoid those four bins')
