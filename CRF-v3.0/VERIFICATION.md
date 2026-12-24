# Reproduction
From this folder with Python 3.10+, Git, elan and the pinned Lean 4.19.0 toolchain, run

    python verify.py --files-only
    lake exe cache get
    lake env python verify.py

On Windows the Python command can be replaced with py -3.15. The verifier checks package hashes, rebuilds the modules into a temporary directory, imports them together and compares all selected names and axiom sets with expected-axioms.json. Use the original ZIP bytes or a checkout respecting .gitattributes. A fresh cache may require network access.

The accepted dependency set is propext, Classical.choice and Quot.sound. No sorryAx is accepted in the selected reports. Individual theorem hypotheses remain part of the results.
