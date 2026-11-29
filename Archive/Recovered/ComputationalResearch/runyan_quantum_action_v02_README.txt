COLLATZ–RUNYAN COMMON ACTION: ONE-LOOP AUDIT v0.2
Research prototype, not a unified fundamental theory.

Reproduce: Python 3, pip install numpy scipy sympy mpmath
  python runyan_common_action_v01.py
  python runyan_quantum_action_v02.py
The first command checks the existing local anomaly sums and modular covariance.
The second checks one Majorana eigenmode of the canonical rank-one weight-four
texture, and evaluates the tree-level CM stiffness and a sample one-loop shift.
No experimental measurements are used. The three D values are separate tests of
one modulus and one massive eigenmode, not three independent measured particles.

Definitions: y=Im(tau)>0, F=3 y^2 sum_i |Y_i|^2, m=M F. F is modular invariant.
Canonical real coordinate along the imaginary axis: phi=f log(y/y0).
Tree V=A |H(j)|^2/(1+|j|^2)^h, with y0=sqrt(D). Its local dimensionless stiffness
C=f^2 m_phi^2/A=2 y0^2 |H'(j0) j'(tau0)|^2/(1+|j0|^2)^h.
CM class polynomial coefficients are reconstructed at two working precisions,
not certified with interval arithmetic.
One Majorana fermion: V1=-m^4/(32 pi^2)[ln(m^2/mu^2)-3/2].
At fixed mass function, dV1/dln(mu)=+m^4/(16 pi^2); Vtree needs compensating running.
F^4 is not in the linear span of the bounded class-polynomial potential and a
constant, since F~3 y^2 at the cusp. This is an analytic nonclosure result for
this one-loop contribution, not a claim about the full spectrum's supertrace.
For fixed mu=m(y0), no additional finite field-dependent matching terms, and
epsilon=m(y0)^4/A=0.01, delta ln(y)=-epsilon k/(8 pi^2 C) at leading order,
k=dln(m)/dln(y). Compare the direct local extremum along the imaginary axis.
The example is scheme/matching dependent. It is not a prediction of a physical
vacuum shift. Other loops and finite counterterms have not been included.

The EFT must admit all allowed invariant operators, including vacuum-energy
and Einstein-Hilbert counterterms and nonminimal curvature couplings. The
symmetries used do not determine those coefficients or the flavor couplings.
The rank-one sterile mass matrix is singular; two sterile modes remain light
at this order and cannot be integrated out by a full inverse seesaw formula.

No realistic spectrum, positive observed cosmological constant, absolute
Newton coupling, quantum vacuum cancellation or UV quantum gravity is derived.
The next research question is whether a microscopic arithmetic model fixes
these Wilson coefficients and produces a continuum quantum gravitational limit.

Background references:
J. F. Donoghue, arXiv:gr-qc/9405057 (gravity EFT)
Chen, Ramos-Sanchez, Ratz, arXiv:1909.06910 (modular flavor kinetic terms)
Phys. Rev. D 108, 115038 (2023), DOI:10.1103/PhysRevD.108.115038 (radiative moduli stabilization)
S. Weinberg, DOI:10.1103/RevModPhys.61.1 (cosmological constant problem)
