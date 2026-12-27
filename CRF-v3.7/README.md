# The Collatz–Runyan Framework v3.7

Jake Thomas Runyan

This version studies the time required for positive starts to reach 1.
It proves a finite tail-sum identity and an equivalence between a vanishing
subsequence of normalized capped means and a family of survivor bounds.
The statistical bounds remain open. The implications to universal
convergence require an explicit predecessor-density hypothesis. This
release does not prove the Collatz conjecture.

See [Research.md](Research.md) for definitions, scope and limitations.
The finite observations in that note come from separate experiments.
The archive contains the Lean results and their axiom inventory.
The 148 proof modules include the 126 proof files from v3.0, unchanged
against that release's checksum manifest. The later 22 cover Pell and
Lucas dynamics, the missing theta function, inverse branches, escape,
renewal, weighted moments and capped survivor counts.

## Reproduce the audit

Use Python 3.10+, Git, elan and the pinned Lean 4.19.0 project. From
this directory run the following commands.

    python verify.py
    lake exe cache get
    lake env python verify.py --rebuild

The first command checks archive integrity and 1,685 selected axiom
reports. The final command builds the 148 modules in dependency order,
then runs MeanCheck36 and Joint148. It writes new logs in a separate
rebuild directory. The joint inventory checks names and transitive
axioms. Mathematical hypotheses remain part of theorem statements.
The archived report was produced on Linux using existing v3.6 objects
and newly compiled v3.7 modules. The fresh verifier rebuilds from source.
Use the verifier for the complete audit. The default Lake target alone
does not perform it.

The fresh Windows rebuild and the Linux joint audit produced byte-for-byte identical reports for 1,685 selected declarations across 148 proof modules.

## Independent research and AI assistance

I first learned of Dorian Wiebrecht’s independent research on December 25, 2026. Before then, I had studied these mathematical relationships independently of his work. I began by learning on my own and later used AI assistance to explore the mathematics, develop Lean proofs, and check my results.

I acknowledge the overlap between our investigations of triangular numbers, centered hexagonal numbers, and Pell-type equations over ℚ(√6). I appreciate Wiebrecht’s contribution to the study of these relationships. My work in the Collatz–Runyan Framework examines them in connection with Collatz dynamics, parity sequences, and arithmetic reflection symmetries.

Jake Thomas Runyan

Wiebrecht, D. (2026).
*Triangular Core Relations Between Octagonal, Hexagonal,
and Quantum State Systems*. Zenodo.

https://doi.org/10.5281/zenodo.23107050

## Related work on Collatz predecessors

I acknowledge Lech Mazur's *Positive Lower Density of Collatz Predecessors*
(2026), developed with OpenAI Codex as documented by ProofAtlas.
The CRF v3.6 conditional reductions use a statement of the fixed-target
predecessor result as an explicit hypothesis. The external proof is
separate from the CRF verification.

https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/
