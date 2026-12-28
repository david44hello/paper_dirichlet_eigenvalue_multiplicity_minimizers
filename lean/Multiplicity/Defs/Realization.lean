-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Express a transported smooth test space by its physical representatives and unexpanded integrals.
module
public import Multiplicity.Defs.Path

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)}

structure Realization (O : Set (Space d)) (Y : Field d) (P : Pencil O k) where
  M : MatrixPath O k realTrial (fun t => variation Y t '' O)
  F : Coeff k → Path d
  material : ∀ z, Material Y (P.T z) (P.J z) (F z)
  integral : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z w,
    M.A t z w = moving O Y (jetDensity (F z) (F w)) t +
      (restore O (variation Y t '' O) - 1) * moving O Y (jetEnergy (F z) (F w)) t

/-- Smooth composition, zero trace and finite-form realizability.
The matrix needs a smooth extension only as a germ at zero. -/
def SmoothRealization (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (Y : Field d), Domain O → Smooth O →
    ContDiff ℝ ∞ Y → Deformation (variation Y) →
    ∀ k (P : Pencil O k), Nonempty (Realization O Y P)

end Multiplicity
