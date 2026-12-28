-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Assemble all conformal test data explicitly from the classical mode at the cutoff.
module
public import Multiplicity.Proofs.QuadTrace
public import Multiplicity.Proofs.Weighted

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


namespace Geometry
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} (G : Geometry S)

/-- The two-dimensional tests are constructed before applying stress or stability. -/
def conformal_tests (hd : d = 2) (ho : Domain O) (hk : eig O k = 1)
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (T : DerivativeTests G k) : ConformalTests T := by
  have hw := G.weighted_test ho k hk T.A.o
  rw [show (d:ℝ) = 2 by exact_mod_cast hd] at hw
  have hu := (G.modes k).2.1
  exact {
    g := fun i => G.gMode k T.A.o (T.A.e i)
    value := fun _ _ => rfl
    stressQ := evaluate_quad hd T
    radial := by
      rw [summed_variance ho T.A T.high]
      exact stress_radial hd ho hu T.A.o hw
    weighted := by
      rw [summed_variance ho T.A T.high, ← hw]
      exact radial_bound_integral ho _ hu
    force := G.g_force hd ho hc T
    trace := G.g_trace hd ho hc hp T
  }

end Geometry
end Multiplicity
