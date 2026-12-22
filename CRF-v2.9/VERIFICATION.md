# Reproduce the audit
Use Git, elan, and Python 3.10+ from this directory on a clean checkout. Use python3 on Linux or py -3.15 on Windows in place of python.

    python verify.py --files-only
    lake exe cache get
    lake env python verify.py

The first check reads the manifest and index only. The final command checks Lean and Mathlib, builds 105 project modules into an empty temporary directory in the archived order, then compares the Joint105 output with the expected inventory. Standard Mathlib caches are allowed. A plain lake build does not perform this audit. The original Lake project name and package version are preserved for dependency reproduction. CRF's release version is 2.9.

The supplied Windows audit recorded Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The portable runner also passed on Windows with all 105 modules and 1,382 reports. The GitHub workflow performs a separate Linux check. The audit covers named dependencies, not completeness of the inventory or physical validity.
