# Reading the audit
## version 1.00 - Distinguish logical dependencies of the checked declarations from hypotheses of the mathematical deductions.

The [audit](AUDIT.md) records Lean's dependency output for the declarations in [the map](CLAIM_MAP.tsv). The three standard logical axioms are propositional extensionality, classical choice and quotient soundness. The [domain module](Multiplicity/Defs/Domain.lean) contains the mathematical hypotheses of the two main results. Those include elliptic, geometric and approximation statements. The [guide](WHAT_TO_READ.md) describes how the proof uses them. No entry in the audit discharges a mathematical hypothesis by itself.

Both compared statements have open bodies in the comparison file only. Their proofs are in the library. Run `scripts/check.sh` from this directory to check the source manifest, scan the sources, build the project and check the mapped results. The source scan ignores nested comments in the imported third-party files. It checks the proof library and rejects extra open goals in the comparison file. To regenerate the table after a build, run `python3 -B scripts/audit.py --markdown`.

The map includes some intermediate declarations whose hypotheses are established elsewhere in the proof. In particular `RidgeDensity`, `WeakIdentification`, `ZeroTraceRestriction`, `MotionStep` and `ShapeLaw` are interfaces used along the deduction. The actual inputs of the two main statements are those in `Paper.smooth` and `Paper.stack`. See the README for their exact scope.
