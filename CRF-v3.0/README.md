# Collatz–Runyan Framework v3.0
## Pell–triangular dynamics and reflection symmetry

Jake Thomas Runyan

The 21 Pell modules extend the 105-module v2.9 baseline. The release checks 1,575 selected declarations across 126 modules. The count includes supporting results across the framework. It is not a count of new independent discoveries.

For N(0)=0, N(1)=5 and N(m+2)=10N(m+1)−N(m)+4, consider A(m)=3N(m)(N(m)+1)+1. The shortcut map halves even inputs and sends odd x to (3x+1)/2. The first parity bit is taken before the first step.

For k positive, each parity word arising in the window 0 ≤ m < 2^k occurs exactly at m and its distinct reflection 2^k−1−m. The two starts agree in multiplier survival at every prefix through k. Their actual orbit values need not agree.

An index survives depth k if 3^s ≥ 2^i at each prefix of length i ≤ k with s odd inputs. The open deadline question asks whether every m ≥ 3 loses survival by 3m. A first failure must occupy the least surviving index at four consecutive depths, obey the modulo-16 and odd-count restrictions, and satisfy both direct and reflected residue conditions. Stage 21 proves an equivalent exclusion criterion. The candidate definition retains the plateau condition, so the criterion alone gives no elimination of all candidates.

### Reading guide

- [Parity windows](source/PellParity30.lean) and [frontier](source/PellFrontier30.lean)
- [Deadline](source/PellDeadline30.lean), [index restrictions](source/PellIndexRigidity30.lean) and [modulo 16](source/PellResidueElimination30.lean)
- [Reflection](source/PellReflection30.lean) and [synthesis](source/PellSynthesis30.lean)
- [Reproduction instructions](VERIFICATION.md) and [joint audit](source/Joint126.lean)

Neither the deadline conjecture nor global Collatz convergence is proved. Kernel checking does not establish novelty or empirical validity. The underlying figurate sequence is recorded in [OEIS A006244](https://oeis.org/A006244). For general parity encoding see [Rozier](https://arxiv.org/abs/1805.00133).
