"""Exact finite tests of Collatz run transitions and chain growth.
These tests neither search for all cycles nor prove convergence.
"""
def next_minimum(m):
    assert m > 0 and m % 2 == 1
    x=m
    a=b=0
    while x%2:
        x=(3*x+1)//2
        a+=1
    peak=x
    while x%2==0:
        x//=2
        b+=1
    u=(m+1)//2**a
    assert a>=1 and b>=1 and u>0 and u%2==1
    assert m+1==2**a*u
    assert peak+1==3**a*u
    assert 2**b*x+1==3**a*u
    assert x%3!=0
    assert (x+1)**5 <= (m+1)**8
    return x

if __name__=='__main__':
    checked=0
    for m in range(1,20000,2):
        x=m
        for i in range(1,4):
            x=next_minimum(x)
            assert (x+1)**(5**i)<=(m+1)**(8**i)
            checked+=1
    print(f'{checked:,} exact run transitions and chain bounds passed.')
