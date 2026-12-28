-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Produce the derivative and dilation tests from individual eigenfunction regularity and completeness.
module
public import Multiplicity.Proofs.RadialPair
public import Multiplicity.Defs.Tests

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


namespace Geometry

variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} (G : Geometry S)

/-- The derivative tests require no simplicity, minimality or stability assumption. -/
def derivative_tests (ho : Domain O) (hk : Gap O k)
    (P : G.Parseval) (A : Frame G k)
    (hc : ∀ l, ClassicalData S (G.F.mode l).val (eig O l))
    (hp : S.PressureLaw (G.F.mode k).val) : DerivativeTests G k := by
  have hl := hc (k-1)
  have ht := hc k
  rw [hk.2] at ht
  let low := G.coordinates ho P A (k-1) (-(1-eig O (k-1))) (by ring) hl.equation
  let high := G.coordinates ho P A k 0 (by rw [hk.2, sub_self]) (hc k).equation
  refine {
    A := A
    low := low
    high := high
    D := G.dilation A.o k
    value := fun _ => rfl
    dilation := G.dilation_pairing ho k A.o A.e ht hp
    dpart := G.dilation_mass ho k A.o A.e
    parts := ?_
    derivative := ?_
    trace := ?_
  }
  · intro i
    rw [G.coeff, G.coeff]
    exact field_parts ho S (A.e i) (G.modes (k-1)).2.1 (G.modes k).2.1 (G.modes (k-1)).2.2
  · intro i l
    have h := derivative_eq ho (G.modes (k-1)).2.1 hl.equation (A.e i)
    have hproj := G.project_eigen ho (G.derivativeMode (k-1) (A.e i)) l h
    rw [show eig O (k-1) - 1 = -(1-eig O (k-1)) by ring] at hproj
    exact hproj
  · have htr := G.derivative_trace ho (k-1) hl A.e
    rw [show eig O (k-1) - 1 = -(1-eig O (k-1)) by ring] at htr
    exact htr

end Geometry
end Multiplicity
