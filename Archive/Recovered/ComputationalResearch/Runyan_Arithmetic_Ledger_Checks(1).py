from math import isqrt, comb
from fractions import Fraction
x, y = 3, 1
for _ in range(2):
    x, y = 2*x+3*y, x+2*y
m, n = (x-1)//2, (y-1)//2
T = lambda j: j*(j+1)//2
H = 6*y
assert (m,n,H) == (16,9,114)
assert T(m) == 3*T(n)+1 == 136
assert H*H == 96*T(m)-60
assert sum(range(37,40)) == H
assert comb(139,4) == 14891626
primes = [p for p in range(2,500) if all(
    p%d for d in range(2,isqrt(p)+1))]
powers = set()
for p in primes:
    q = p
    while q < 500:
        powers.add(q); q *= p
assert len(powers) == H and max(powers) == 499
N = 100
r = max(range(1,N), key=lambda r: Fraction(r,N)*sum(
    Fraction(1,j) for j in range(r,N)))
assert r == 37
v = 305065927
steps = odd = even = 0
while v != 1:
    if v%2: v = 3*v+1; odd += 1
    else: v //= 2; even += 1
    steps += 1
assert (steps,odd,even) == (243,83,160)
