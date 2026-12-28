# Kernel axiom audit

Lean reported dependencies for 63 distinct declarations in 63 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Multiplicity.DirichletCore.actual_family` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.FormSpectrum.finite_loss` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.conformal_tests` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.dense_away` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.derivative_tests` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.geometric_exclusion` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.local_stable` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.simple` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Geometry.stack_stable` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Paper.smooth` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Paper.stability` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Paper.stack` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Paper.weak` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.ShapeCoefficients.second_robin` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.SpectralFrame.weak_matrix` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Surface.classical_data` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.Surface.pressure_law` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.TestData.unstable` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.analytic_cover` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.campanato_hodograph` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.campanato_strip` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.candidate_ridge` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.conformal_test` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.connected_boundary` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.convex_pressure` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.coordinate_rule` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.dilation_sum` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.dirichletComposition` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.exact_remainder` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.extend_smooth` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.flat_cover` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.geometry_frame` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.higher_impossible` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.lift_equation` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.local_pressure` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.lower_block_min_second` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.moments_exclude` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.normal_motion` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.normal_stationarity` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.one_side` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.planar_threshold` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.plane_variance` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.positive_chart` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.previous_loss` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.radial_bound` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.realize_pencil` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.remove_thin` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.resolvent_test` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.reynolds` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.ridge_density_of_scalar_hornik` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.scalar_transport` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.shape_law` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.smoothGradientClosure` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.smoothZero` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.smooth_deformation` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.smooth_stationary` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.smooth_to_analytic` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.stationary_analytic` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.stress_of_pressure` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.transport_of_pullback` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.weakIdentification` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.weak_frame` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Multiplicity.zero_continuous` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
