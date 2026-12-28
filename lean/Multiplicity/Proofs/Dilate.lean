-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the sum of the corrected Robin energies by polarization.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- The derivative Robin form and dilation pairings determine the full corrected trace. -/
theorem dilation_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, R x y = R y x)
    {d : ℕ} (p : ℝ) (D : V) (v : Fin d → V) (b : Fin d → ℝ)
    (hD : R D D = -((d:ℝ)+2)) (hpair : ∀ i, R D (v i) = 2 * b i)
    (hdiag : ∑ i, R (v i) (v i) = -p * (1-p)) :
    ∑ i, R (v i + (p/2 * b i) • D) (v i + (p/2 * b i) • D) =
      -p * (1-p) + (2*p - ((d:ℝ)+2)/4*p^2) * ∑ i, (b i)^2 := by
  rw [← hdiag, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    symm (v i) D, hD, hpair]
  ring

end Multiplicity
