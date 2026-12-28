# Every Higher Dirichlet Eigenvalue Locally Minimized on a Smooth Bounded Fixed-Volume Shape in 2D and Up Equals the Preceding One
<!-- version 1.20 - Identify the conditional results, comparison and source locations for the first edition. -->

Dave Goel

[Version 1 of the paper](https://doi.org/10.5281/zenodo.25679836) gives the statements. In every dimension and rank at least two, the minimizing Dirichlet eigenvalue equals its predecessor. The comparison covers Theorem 1.1 for smooth bounded nonempty open local minimizers along smooth ambient deformations starting at the identity and Theorem 1.2 for bounded nonempty open convex sets minimizing globally among all bounded nonempty open stacks. A stack has convex or empty sections at almost every height in some unit direction. Both deductions use `SmoothTheory`. Theorem 1.2 also requires `ScalarHornik`, `GeometryInputs` and `BoundaryTheory`. These cited external inputs are explicit hypotheses and are not proved here. See the [Lean overview](lean/README.md), [statements](lean/RegistryChallenge.lean) and [claim map](lean/CLAIM_MAP.tsv) for the scope of the formalization and its alternative arguments.

Copyright (C) Dave Goel 2026–now. New Lean files and documentation in this distribution are licensed under CC BY-NC-SA 4.0. See [LICENSE](LICENSE).

Earlier grants and third-party terms are preserved. See the [source notices](lean/THIRD_PARTY.md) and [license copies](third_party/).
