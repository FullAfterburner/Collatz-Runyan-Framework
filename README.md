# The Collatz–Runyan Framework

## v3.7 · Capped hitting times and survivor bounds

[Research note](CRF-v3.7/Research.md) · [Lean sources](CRF-v3.7/source) · [Reproduction instructions](CRF-v3.7/README.md) · [Axiom inventory](CRF-v3.7/expected-axioms.json)

This release extends v3.0 with 22 proof modules. The v3.7 Lean development
relates normalized capped hitting times to survivor counts at fractional
deadlines. It also formalizes conditional reductions using a fixed-target
predecessor-density hypothesis. The joint audit matches 1,685 selected
axiom reports across 148 proof modules. The statistical estimates needed
to obtain universal convergence are open. See CRF-v3.7/README.md for
reproduction instructions and CRF-v3.7/Research.md for mathematical scope.

The fresh Windows rebuild and the Linux joint audit produced byte-for-byte identical reports for 1,685 selected declarations across 148 proof modules.

### Independent research and AI assistance

I first learned of Dorian Wiebrecht’s independent research on December 25, 2026. Before then, I had studied these mathematical relationships independently of his work. I began by learning on my own and later used AI assistance to explore the mathematics, develop Lean proofs, and check my results.

I acknowledge the overlap between our investigations of triangular numbers, centered hexagonal numbers, and Pell-type equations over ℚ(√6). I appreciate Wiebrecht’s contribution to the study of these relationships. My work in the Collatz–Runyan Framework examines them in connection with Collatz dynamics, parity sequences, and arithmetic reflection symmetries.

Jake Thomas Runyan

Wiebrecht, D. (2026).
*Triangular Core Relations Between Octagonal, Hexagonal,
and Quantum State Systems*. Zenodo.

https://doi.org/10.5281/zenodo.23107050

### Related work on Collatz predecessors

I acknowledge Lech Mazur's *Positive Lower Density of Collatz Predecessors*
(2026), developed with OpenAI Codex as documented by ProofAtlas.
The CRF v3.6 conditional reductions use a statement of the fixed-target
predecessor result as an explicit hypothesis. The external proof is
separate from the CRF verification.

https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/

## v3.0 · Pell–triangular dynamics and reflection symmetry

[Research overview](CRF-v3.0/README.md) · [Lean sources](CRF-v3.0/source) · [Reproduce the audit](CRF-v3.0/VERIFICATION.md) · [Declaration inventory](CRF-v3.0/expected-axioms.json)

The Lean 4.19.0 rebuild checked 126 modules and matched 1,575 selected declarations and their axiom dependencies. The 21 new modules study a Pell-generated family of triangular numbers. They establish reflection symmetry for finite parity patterns and necessary conditions for a first failure of the proposed contraction deadline. The deadline question and universal Collatz convergence remain open.

## v2.9 · First crossings and parity bands

[Research note](CRF-v2.9/CRF-v2.9.pdf) · [Lean sources](CRF-v2.9/source) · [Reproduce the audit](CRF-v2.9/VERIFICATION.md) · [Declaration inventory](CRF-v2.9/expected-axioms.json)

The Windows rebuild checked 105 modules and matched 1,382 selected declarations and their axiom dependencies. The prefix-credit threshold is 39 for horizons 54–484. The sixth-power visit bound assumes no first multiplicative crossing. Universal convergence remains open. The inventory includes supplementary physical models and does not establish empirical validity.

## Earlier releases and preservation notes


**A formally verified research program in arithmetic dynamics,
number theory, modular geometry and spectral analysis.**

## v2.7 published release and v2.7.1 preservation candidate

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24633224.svg)](https://doi.org/10.5281/zenodo.24633224)

![Lean](https://img.shields.io/badge/Lean-4.19.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.19.0-blue)
![Theorems](https://img.shields.io/badge/Audited_theorems-1056-success)
![Modules](https://img.shields.io/badge/Proof_modules-64-success)
![Local audit](https://img.shields.io/badge/Unified_local_audit-passed-success)
![Collatz](https://img.shields.io/badge/Collatz_conjecture-open-orange)

The Collatz-Runyan Framework investigates the arithmetic structure
of Collatz dynamics through machine-checked mathematical proofs,
exact affine identities, parity rigidity, cycle constraints,
modular decompositions and analytical reformulations.

The v2.7 consolidation combines the original arithmetic framework
with Geometric Spectral Stages 1-6 and Lepton Modular Stages 1-9.

On November 28, 2026, all 64 proof-bearing modules were compiled
and imported into one Lean environment. The unified kernel axiom
audit passed for 1,056 distinct theorem names.

The original local audit is complete. A fresh Windows audit on November 28, 2026
reproduced all 64 source identities, 1,056 theorem names and individual axiom
dependencies after the preservation changes were staged. The preservation
update adds archival and visualization resources, not new audited theorems.
See [verification status](VERIFICATION.md) and [preservation documentation](Documentation/Preservation/README.md).
The candidate still requires clean-checkout CI and publication review.

## Start here

| Resource | Description |
|---|---|
| [Master Research Paper](Papers/Collatz_Runyan_Framework_v2_7_Master_Research_Paper.pdf) | Comprehensive mathematical synthesis and scientific visualizations |
| [Complete theorem catalog](Documentation/Research-Index/README.md) | All 1,056 audited theorem names |
| [Theorem index CSV](Documentation/Research-Index/THEOREM-INDEX.csv) | Searchable machine-readable inventory |
| [Module index](Documentation/Research-Index/MODULE-INDEX.csv) | Source locations and checksums |
| [Verification documentation](VERIFICATION.md) | Kernel audit methodology and reproduction |
| [Reproducibility package](Reproducibility/Collatz_Runyan_v2_7_Master_Paper_Reproducibility.zip) | Manuscript, Python scripts, figures and inventories |
| [Visualizations](Visualizations/README.md) | Scientific figure resources |
| [Interactive visualization lab](docs/index.html) | v5.1 animation edition; static hosting pending |
| [Research preservation](Documentation/Preservation/README.md) | Historical assets and preservation checkpoint |
| [Changelog](CHANGELOG.md) | Research development history |
| [Historical archive](Archive/README.md) | Earlier papers, programs and experiments |

## Verified mathematical inventory

| Research collection | Modules | Audited theorems |
|---|---:|---:|
| Foundational Lean library | 4 | 16 |
| v2.3 arithmetic research | 13 | 121 |
| v2.4 arithmetic rigidity | 19 | 168 |
| v2.5 coefficient rigidity | 7 | 113 |
| v2.6 binary and adelic research | 19 | 142 |
| Geometric Spectral Stages 1-6 | 1 | 138 |
| Lepton Modular Stages 1-9 | 1 | 358 |
| **Total** | **64** | **1,056** |

## Principal research directions

### Arithmetic dynamics

- Exact shortcut Collatz orbit identities.
- Finite parity cylinders and affine coefficients.
- Conditional descent and non-descent restrictions.
- Coalescence and odd-predecessor family rigidity.
- The conditional 29/32 coefficient-growth bound.

### Cycle rigidity

- Accelerated odd-to-odd iteration.
- Binary valuation budgets and correction products.
- Affine cycle identities and divisibility constraints.
- Prefix admissibility and cyclic rotation certificates.

### Binary and geometric spectral analysis

- Abstract binary conjugation and involutions.
- Rational spectral decompositions.
- Real and 2-adic norm relationships.
- Missing-basin propagation and residue constraints.
- Positive kernel and theta-defect equivalences.

### Modular and analytical research

- Lepton and neutrino mass-model algebra.
- Conditional spectral and covariance obstructions.
- Parity-word probability models.
- Positive Dirichlet series and Basel-sum equivalences.
- Analytical extensions and outstanding Mellin-transform questions.

Physical interpretations are investigated as mathematical models,
not established physical laws.

## Kernel verification

The unified audit permits only the following standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

| Axiom dependency set | Audited names |
|---|---:|
| Classical.choice, Quot.sound, propext | 780 |
| Quot.sound, propext | 210 |
| propext | 40 |
| None | 26 |
| Unexpected dependencies | 0 |

See the [complete local audit inventory](Collatz%20Research%20v2.7/audit/evidence/declaration-inventory.json)
and [unified axiom report](Collatz%20Research%20v2.7/audit/evidence/unified-axiom-audit.txt).

## Repository organization

The original versioned Lean research directories retain their
published paths. Historical material is preserved under `Archive/Legacy/` and
`Archive/Recovered/`, with historical visualizations under `Visualizations/`.
Recovered historical Lean files and stage archives are not active build inputs.

The canonical new spectral sources are located in
`Collatz Research v2.7/`.

## Scientific scope and limitations

The framework does not claim a proof of the Collatz conjecture
or the Riemann hypothesis.

The verified results include conditional statements, finite
certificates, equivalences and obstruction theorems. A verified
equivalence is not an independent proof of either side.

The audited declaration count measures distinct fully qualified
theorem names, not mathematical independence or originality.

Kernel verification is not a substitute for external peer review.

## Citation

[Zenodo record for all versions](https://doi.org/10.5281/zenodo.24517627) · [v3.0 archive](https://doi.org/10.5281/zenodo.25593306)

The v2.7 archive remains available at

https://doi.org/10.5281/zenodo.24633224

Runyan, J. T. (2026). Collatz-Runyan Framework v2.7:
Unified Formal Verification and Research Consolidation.
Zenodo. https://doi.org/10.5281/zenodo.24633224

The previous v2.6 archival DOI remains:

https://doi.org/10.5281/zenodo.24573216

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
