"""Finite exact checks; not a substitute for Lean or an infinite proof."""
from fractions import Fraction

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

def rep(x):
    return x//4 if x%24==5 and x>=29 else x

def compress(r):
    return r-(r-1)//8

def rank(x):
    return compress(rep(x)//3)

local=0
seen={}
for x in range(5,100001,2):
    if x%3==0: continue
    y=rep(x); r=rank(x); d=max(1,r-1)
    assert 5<=y<=x and y%2 and y%3 and (y==5 or y%24!=5)
    assert 1<=r<=x//3 and 10*d+5<=3*x
    assert (3*x+1)**10*d <= (3*x)**10*(d+1)
    assert T(T(T(4*x+1)))==T(x)
    if r in seen:
        z=seen[r]
        assert x==4*z+1 or z==4*x+1
    else: seen[r]=x
    local+=1
p=Fraction(1)
for r in range(1,1001):
    d=max(1,r-1)
    p*=Fraction(d+1,d)
    assert p==2*r
orbits=records=visits=0
for n in range(2,10001):
    if n%3==0: continue
    x=n; a=k=0; R=n; used=set(); oddranks=set()
    while x!=1:
        assert x not in used
        used.add(x)
        assert x%3
        if x%2:
            r=rank(x); assert r not in oddranks; oddranks.add(r); a+=1
        x=T(x); k+=1; visits+=1
        if x>=R:
            R=x; records+=1
            assert R**9 * 2**(10*k) <= (n*3**a)**10
    orbits+=1
print(f'Local odd-value and rank checks: {local}')
print('Exact telescoping checks: 1000')
print(f'Finite terminating trajectories: {orbits}')
print(f'Visited steps: {visits}')
print(f'Record inequalities checked: {records}')
print('All checks passed. No infinite-orbit claim is established by these tests.')
