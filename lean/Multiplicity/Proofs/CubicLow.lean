-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Bound the positive cubic tail from the first directional moment and the preceding term.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- The previous mode is omitted before applying the cubic supporting line. -/
theorem cubic_tail_lower (k : ℕ) (p Z : ℝ) (s c C : ℕ → ℝ)
    (hprev : s k = -1) (hc : ∀ l, 0 ≤ c l) (hle : ∀ l, c l ≤ C l)
    (hm : HasSum c (1/2 : ℝ)) (hfirst : HasSum (fun l => c l * s l) (p/4))
    (hz : HasSum (fun l => C l * (max (s l) 0)^3) Z) (r : ℝ) (hr : 0 ≤ r) :
    3*r^2*(p/4+c k) - 2*r^3*(1/2-c k) ≤ Z := by
  have lone : HasSum (fun l => if l = k then c k else 0) (c k) := hasSum_ite_eq k (c k)
  apply hasSum_le _ (((hfirst.add lone).mul_left (3*r^2)).sub
    ((hm.sub lone).mul_left (2*r^3))) hz
  intro l
  by_cases h : l = k
  · subst l
    rw [hprev, ite_eq_left rfl, max_eq_right (by norm_num : (-1:ℝ) ≤ 0)]
    ring_nf
    exact le_rfl
  rw [ite_eq_right h]
  let x := max (s l) 0
  have hx : 0 ≤ x := le_max_right _ _
  have lower : 3*r^2*s l - 2*r^3 ≤ x^3 := by
    have h₁ := mul_le_mul_of_nonneg_left (show s l ≤ x from le_max_left _ _)
      (show 0 ≤ 3*r^2 by positivity)
    linarith only [h₁, mul_nonneg (sq_nonneg (x-r)) (show 0 ≤ x+2*r by positivity)]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left lower (hc l)] : _ ≤ c l * x^3)
    (mul_le_mul_of_nonneg_right (hle l) (by positivity))

end Multiplicity
