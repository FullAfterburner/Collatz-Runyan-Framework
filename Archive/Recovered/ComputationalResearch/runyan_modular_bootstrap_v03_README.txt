COLLATZ–RUNYAN ARITHMETIC MODULAR BOOTSTRAP v0.3

Run: python runyan_modular_bootstrap_v03.py
Dependencies: Python 3, numpy, scipy, sympy; v0.2 file in the same directory.
Optional: OPENBLAS_NUM_THREADS=1 for reproducibility/performance.

Scope: unitary compact bosonic CFTs with c_L=c_R=2 and U(1)^2 current algebra in each chirality, unique vacuum, positive discrete primary multiplicities, integer spin, modular invariance. The gap bounds refer to nonvacuum current-algebra primaries, not arbitrary oscillator excitations or spacetime particles.

The v0.2 partition function is the product of diagonal circle CFTs of squared radii 1 and D. Its momentum/winding lattice is U ⊕ U. Exact weights h=(m+Dn)^2/(4D), hbar=(m-Dn)^2/(4D), and h-hbar=mn establish integer spin. Standard compact free boson OPEs (with lattice cocycles) give a known local unitary CFT. Spectrum enumeration through Delta=2 independently matches v0.2. The equality of the full partition functions follows by writing the diagonal character charges as u=m+Dn, v=m-Dn, with u=v mod 2D.

BOOTSTRAP CERTIFICATES
Strip oscillator characters with |eta|^4 and multiply by Im(tau) on the thermal axis. For independent inverse temperatures beta_L=2*pi*exp(t_L), beta_R=2*pi*exp(t_R), use the reduced term proportional to exp((t_L+t_R)/2-beta_L*h-beta_R*hbar). Modular S sends (t_L,t_R) to (-t_L,-t_R), so odd total derivatives of the reduced partition function vanish. The derivative polynomials obey P_0=1, P_(n+1)=(w-x)P_n+x P_n', w=1/2 per chirality, or w=1 on the common thermal axis. Positive functional value on the vacuum and on all candidate nonvacuum states contradicts crossing. Common positive Gaussian factors have been stripped from the polynomial inequalities.

Thermal search: odd orders through N, x=2*pi*Delta. Spinning search: symmetrized products of left/right derivative polynomials of odd total order through N, x=2*pi*h and y=2*pi*hbar. For spin zero set x=y=z/2; nonzero integer spin implies |x-y|>=2*pi>157/25. Enforce coefficientwise positivity after x=y+157/25+s with s,y>=0. This relaxes the exact spin lattice to a continuous cone; thus certified bounds remain valid but need not be optimal. The reported spinning cuts are below one in Delta, so all nonzero-spin states are covered by this cone. The linear program is only a candidate generator. Convert the coefficients to rational numbers, check vacuum positivity, check every cone coefficient exactly, and use exact polynomial root counting to certify positivity on the entire scalar half-line. The raw results contain rational certificates. A failed search is NOT proof of feasibility; the binary search only locates a certified upper bound among attempted cuts.

MODULI SEARCH
Use Delta=1/2[(m+B*n)^T G^-1(m+B*n)+n^T G n] with integer two-vectors, positive G, antisymmetric B. Optimize a finite charge box by differential evolution in a bounded parameter domain. This search is not a global proof. The A2 benchmark at G=[[1,1/2],[1/2,1]], B=[[0,1/2],[-1/2,0]] is verified by exact arithmetic with an exhaustive bound for states of Delta<=2/3 (see source). Its first-level multiplicity is 18. Neither 114 nor 185/234 enters any objective or constraint.

LIMITATIONS
Finite derivative current-algebra bootstrap, not an all-orders or unrestricted Virasoro bootstrap, not full OPE crossing, not an interacting CFT discovery or a string compactification. The known toroidal models are consistent by construction, not because torus modular invariance alone is sufficient for an arbitrary CFT. The moduli search selects a known enhanced-symmetry point, not the Pell parameters. No independent derivation of 114 or 185/234.

Background: Afkhami-Jeddi, Cohn, Hartman, Tajdini, Free partition functions and an averaged holographic duality, JHEP 01 (2021) 130, arXiv:2006.04839.
