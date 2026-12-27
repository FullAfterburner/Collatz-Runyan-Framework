# CRF v3.7 | Capped hitting times and survivor fractions

Let X=2^k, L=(k+1)^2 and d(n) be the first shortcut time at 1, capped
at L, for positive n<X. Assign L if the trajectory never hits 1.
Write M=Σd(n), A=M/(XL), S(t)=#{n : d(n)>t}. The strict inequality
matters. For t<L this counts starts that avoid 1 through time t, including
time zero. At t=L the capped count is zero by definition.

## Lean results

Tails37 proves the cap, the interpretation of S for t<L, and

    M = Σ_{0≤t<L} S(t),       (t+1) S(t) ≤ M ≤ tX + L S(t).

Each start contributes exactly d(n) unit terms. Splitting at t bounds
the contribution by t per start plus L for each survivor. All positive
starts are included, even those that temporarily exceed X².

Criterion37 proves the following equivalence without a density hypothesis.

- For every c>0 there are arbitrarily large k with A<c.
- For every 0<ε<1 there are arbitrarily large k with
  S(floor(εL))/X < ε.

For the forward direction choose A<ε² and use floor(εL)+1>εL.
For the reverse choose ε=min(c/2,1/2), giving A<2ε≤c.
The successful k can depend on ε. A single fixed fraction is insufficient.
It suffices to test ε=1/q along unbounded integer q and unbounded k
jointly, since survival decreases with time. This final observation
is a mathematical consequence outside the named Lean inventory.

The remaining two theorems give conditional implications to convergence
from either test using Mazur36, the fixed-target positive predecessor
density premise. The uncapped conjecture and the two statistical tests
remain unresolved. Lech Mazur's separate proof is not linked into this
Lean build. The named statements explicitly retain the hypothesis.

## Finite evidence and a constraint on the next approach

The Python check reused v3.6 histograms, verified all 25 sums and 6,925
individual time bounds and evaluated 250 rational-threshold comparisons
using exact integers. These measurements do not extrapolate to infinity.
At k=26, X=67,108,864 and L=729. With ε=1/4 the count at time 182 is
4,356,601, below X/4. At ε=1/5 the count at time 145 is 15,244,902,
above X/5. At the full deadline the uncapped histogram has no remaining
survivors. The contrast illustrates why that one endpoint alone cannot
give a small capped mean.

A useful next target is an explicit growing scale k(q) with
q S(floor(L/q)) < X. There is an elementary restriction on this choice.
Because T(n)≥n/2, hitting 1 by t requires n≤2^t. Hence S(t)≥X−1−2^t
for t<L. For q≥3 and k≥3 a successful comparison requires t≥k,
so q≤(k+1)^2/k. This necessary condition does not supply a successful
sequence. It rules out increasing q arbitrarily fast relative to k.
