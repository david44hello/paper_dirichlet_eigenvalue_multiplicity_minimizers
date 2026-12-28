-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Recover the coordinate sum rule, including the entire repeated eigenspace at the pole.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- Here a is the coordinate-product coefficient, b the derivative coefficient, t the energy difference. -/
theorem coordinate_rule (a b t : ℕ → ℝ) (hcomm : ∀ l, t l * a l = -2 * b l)
    (hpair : HasSum (fun l => a l * b l) (-1/2 : ℝ)) :
    (∀ l, t l = 0 → b l = 0) ∧ HasSum (fun l => b l ^ 2 / t l) (1/4 : ℝ) := by
  have hz (l : ℕ) (h : t l = 0) : b l = 0 := by
    have := hcomm l
    rw [h, zero_mul] at this
    linarith
  refine ⟨hz, ?_⟩
  have hs := hpair.mul_left (-1/2)
  rw [show (-1/2:ℝ) * (-1/2) = 1/4 by norm_num] at hs
  refine hs.congr_fun fun l => ?_
  by_cases ht : t l = 0
  · rw [hz l ht]
    ring_nf
  have hl : b l = -(t l * a l)/2 := by linarith [hcomm l]
  rw [hl]
  field_simp

/-- Centering removes the zero mode from the coordinate-product expansion for a simple eigenvalue. -/
theorem centered_moment (a b t : ℕ → ℝ) (hcomm : ∀ l, t l * a l = -2 * b l)
    (hzero : ∀ l, t l = 0 → a l = 0) (M : ℝ)
    (hm : HasSum (fun l => a l ^ 2) M) :
    HasSum (fun l => b l ^ 2 / (t l)^2) (M/4) := by
  refine (hm.div_const 4).congr_fun fun l => ?_
  by_cases ht : t l = 0
  · simp [ht, hzero l ht]
  have hl : b l = -(t l * a l)/2 := by linarith [hcomm l]
  rw [hl]
  field_simp
  ring

end Multiplicity
