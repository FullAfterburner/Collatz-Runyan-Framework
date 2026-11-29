"""Exact tests for family representatives and the finite part of the 29/32 bound.
The infinite product estimate uses the separate harmonic-sum argument.
"""
from fractions import Fraction


def eligible(x):
    return x >= 5 and x % 2 != 0 and x % 3 != 0


def allowed(x):
    return eligible(x) and (x == 5 or x % 24 != 5) and x % 96 != 85


def shortcut(x):
    return x // 2 if x % 2 == 0 else (3*x+1)//2


def iterate(x, k):
    for _ in range(k):
        x = shortcut(x)
    return x


def representative(x):
    assert eligible(x)
    y = x
    best = x
    while y % 8 == 5:
        y = (y-1)//4
        if eligible(y):
            best = y
    return best


def core4(u):
    while u % 4 == 0:
        u //= 4
    return u


def run():
    residues = [r for r in range(96)
                if r%2 and r%3 and r%24 != 5 and r != 85]
    assert len(residues) == 27
    rep_count = 0
    by_core = {}
    for x in range(5, 100001):
        if not eligible(x):
            continue
        y = representative(x)
        assert allowed(y) and y <= x
        assert core4(3*x+1) == core4(3*y+1)
        assert (x == y) == allowed(x)
        key = core4(3*x+1)
        assert by_core.setdefault(key, y) == y
        rep_count += 1
    merges = 0
    for x in range(1, 1000, 2):
        y = x
        for r in range(1, 7):
            y = 4*y+1
            assert 3*y+1 == 4**r*(3*x+1)
            assert iterate(y, 2*r) == 3*x+1
            assert iterate(y, 2*r+1) == shortcut(x)
            merges += 1
    s0 = sum((Fraction(1, 3*x) for x in range(1, 96) if allowed(x)), Fraction(0))
    assert s0 < Fraction(7,20)
    # log(384)=7 log(2)+log(3) > 7*(56/81)+13/12,
    # by the first two terms of the positive atanh-series.
    assert 7*Fraction(56,81)+Fraction(13,12) > Fraction(25,12)+Fraction(32,3)*Fraction(7,20)
    # Exhaustive exact finite part: P(R)^32 <= R^3 for 1 <= R < 384.
    p = Fraction(1)
    for R in range(1,384):
        if allowed(R):
            p *= Fraction(3*R+1,3*R)
        assert p.numerator**32 <= R**3*p.denominator**32, R
    print('Allowed residue count:',len(residues))
    print('Eligible values checked:',rep_count)
    print('Family merge and penultimate identities checked:',merges)
    print('First-block sum < 7/20:',s0 < Fraction(7,20))
    print('Finite product inequalities verified exactly:',383)
    print('All checks passed.')

if __name__ == '__main__':
    run()
