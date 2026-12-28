# Every Higher Dirichlet Eigenvalue Locally Minimized on a Smooth Bounded Fixed-Volume Shape in 2D and Up Equals the Preceding One

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/GZPPQ.QSLHQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25679836  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25679835

## Abstract

In every dimension d ≥ 2, any smooth bounded nonempty open set locally minimizing its j-th Dirichlet eigenvalue at fixed volume, j ≥ 2, satisfies λ_j = λ_{j-1}. The set need not be convex or connected. If λ_{j-1} < λ_j, the first variation forces λ_j to be simple, and stability then gives a Robin inequality for every real H¹ solution of the Helmholtz equation at that energy. We test this inequality on the spatial derivatives of a preceding eigenfunction after a correction by dilation and a Dirichlet resolvent. In the plane we combine a directional refinement of the spectral sum rule with a second test using quadratic conformal vector fields. For j ≥ 2 the same conclusion holds without boundary regularity if the minimizer is convex and competes globally against all bounded nonempty open sets whose sections perpendicular to some direction are convex or empty at almost every height. The direction may vary with the competitor. Our results do not cover unrestricted nonsmooth minimizers or minimization among convex competitors alone.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dirichlet_eigenvalue_multiplicity_minimizers/tree/main/lean

The [Lean proof](lean/README.md) gives two conditional results, verified in Lean 4 with `lake comparator` against `lean/RegistryChallenge.lean` and independently checked with `nanoda 0.4.32` using only Lean's three standard axioms. In every dimension at least two and rank at least two, the minimizing Dirichlet eigenvalue equals its predecessor. Theorem 1.1 concerns smooth bounded nonempty open sets locally minimizing at fixed volume under smooth deformations. Theorem 1.2 concerns bounded nonempty open convex sets globally minimizing at fixed volume among bounded nonempty open stacks. A stack has convex or empty sections at almost every height in some unit direction, which can vary with the competitor. The cited external inputs are explicit hypotheses and are not proved here. The [Lean overview](lean/README.md) gives the precise conditions and alternative arguments.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dirichlet_eigenvalue_multiplicity_minimizers/

## Contents

- `paper/dirichlet_eigenvalue_multiplicity_minimizers_v1.pdf`: the paper (v1, 11 pages).
- `paper/dirichlet_eigenvalue_multiplicity_minimizers_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: rights notice for the new Lean files and documentation.
- `NOTICE`: third-party license notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see [LICENSE](LICENSE)). Third-party contributions retain their original licenses (see [NOTICE](NOTICE) and `lean/THIRD_PARTY.md`). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981817** (`2026-12-27 08:51:47 UTC`)
- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](timestamps/v1-lean/SHA256SUMS.txt) (2100 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-28 06:13:23 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-28 06:13 UTC`

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
