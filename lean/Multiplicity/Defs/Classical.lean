-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Specify local elliptic identities for individual smooth eigenfunctions independently of variations.
module
public import Multiplicity.Proofs.Coordinates

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set

variable {d : ℕ} {O : Set (Space d)}

/-- The classical Dirichlet boundary identities for one smooth eigenfunction:
the gradient is normal, and the trace of its tangential Hessian is H times the normal derivative.
The last condition is the tangential derivative rule when the normal derivative is locally constant. -/
structure ClassicalData (S : Surface O) (u : Scalar d) (a : ℝ) : Prop where
  equation : ClassicalEquation O u a
  normal : ∀ x ∈ frontier O, grad u x = S.normal u x • S.N x
  nn : ∀ x ∈ frontier O,
    ⟪S.N x, fderiv ℝ (grad u) x (S.N x)⟫_ℝ = -S.H x * S.normal u x
  tangential : ∀ x ∈ frontier O,
    (∀ᶠ y in 𝓝[frontier O] x, S.normal u y = S.normal u x) →
    ∀ v, ⟪S.N x, v⟫_ℝ = 0 → ⟪v, fderiv ℝ (grad u) x (S.N x)⟫_ℝ = 0

end Multiplicity
