-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - A nonzero normal trace determines every vector in the cutoff eigenspace.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- Pointwise constant squared normal trace for all unit modes forces simplicity. -/
theorem simple_by_trace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →ₗ[ℝ] ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ v : V, ‖v‖ = 1 → (a v)^2 = c)
    (u : V) (hu : ‖u‖ = 1) :
    ∀ v : V, ∃ r : ℝ, v = r • u := by
  have hker (v : V) (hv : a v = 0) : v = 0 := by
    by_contra hn
    have hh := h (‖v‖⁻¹ • v) (by rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)])
    rw [map_smul, hv, smul_zero] at hh
    linarith
  have hau : a u ≠ 0 := by
    intro hh
    have h0 := hker u hh
    simp [h0] at hu
  intro v
  refine ⟨a v / a u, sub_eq_zero.mp (hker _ ?_)⟩
  rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hau, sub_self]

end Multiplicity
