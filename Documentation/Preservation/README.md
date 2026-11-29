# Preservation checkpoint — proposed v2.7.1

This is an additive archival and visualization update, not a new mathematical result. The published v2.7 tag (`c3edc4928e8eebfc6400ec75bad37b12add6339c`) and DOI (https://doi.org/10.5281/zenodo.24633224) remain unchanged. The starting main commit is `92dbb13f38df5b5c32cf21a4e49dca81f9d502e8`.

## Phase 1: visualizations

- v1–v3 original HTML: [existing archive](../../Archive/Legacy/).
- [Recovered historical visualization files](../../Visualizations/Historical/): source archives, previews, validation record, and v4 HTML.
- [v5.1 animation lab](../../docs/index.html): static hosting entry point. GitHub Pages deployment is pending.
- [v5.1 source and distribution notes](../../Visualizations/v5.1/PACKAGE-NOTE.md).
- [Phase 1 exact-byte checksums](PHASE1-SHA256SUMS.txt).

## Phase 2: recovered research candidates

Additional historical research is staged under [Archive/Recovered](../../Archive/Recovered/). See [Phase 2 exact-byte checksums](PHASE2-SHA256SUMS.txt). Archive content is not covered by the unified v2.7 kernel audit. Private inventories, raw audit transcripts and unreviewed archives remain outside Git. Complete preservation is provided by the separate verified backups, not by the public tree alone.

## Phase 3: spectral stage archives

[Stage archives](../../Archive/Recovered/StageArchives/) preserve 8 Geometric Spectral and 16 Lepton Modular historical ZIP files. These are not active proof inputs.

## Phase 4: final candidate documentation

The fresh local audit on 2026-11-28 reproduced the original 64 modules, 1,056 theorem names and individual axiom dependencies. See [verification](../../VERIFICATION.md). [Final staged-file SHA-256 manifest](FINAL-CANDIDATE-SHA256SUMS.txt) covers changed Git blob bytes, excluding the manifest itself. The earlier phase manifests record their original preservation checkpoints. On Windows, hash Git blobs rather than potentially CRLF-normalized working files.

[Planned release assets](PLANNED-RELEASE-ASSETS.md) are not yet published. The original v2.7 DOI remains the current citation until a new version-specific DOI is assigned.

## Release gates and scope

Review archived material for privacy, licensing, and scientific claims before public push; clean-checkout CI, Pages deployment and Zenodo publication remain pending. Keep private transcripts, inventories and unreviewed files outside Git. Complete preservation is provided by the separate verified backups, not by the public tree alone. Numerical demonstrations are illustrative, not proofs of Collatz, the Riemann hypothesis or physical laws.
