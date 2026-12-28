-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compare signed second and third moments with the positive tail by summing pointwise bounds.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- Only the lower bound −1 on the scaled inverse spectral gaps enters. -/
theorem cubic_tail_upper (Z M N : ℝ) (s C : ℕ → ℝ) (hc : ∀ l, 0 ≤ C l)
    (hl : ∀ l, -1 ≤ s l) (hm : HasSum C 1)
    (hsecond : HasSum (fun l => C l * (s l)^2) M)
    (hthird : HasSum (fun l => C l * (s l)^3) N)
    (hz : HasSum (fun l => C l * (max (s l) 0)^3) Z) :
    Z - 1 ≤ N ∧ M ≤ 1 + Z ∧ ∀ r : ℝ, 0 ≤ r → 3*r*M ≤ 3*r + 2*Z + r^3 := by
  refine ⟨hasSum_le ?_ (hz.sub hm) hthird, hasSum_le ?_ hsecond (hm.add hz), ?_⟩
  · intro l
    rcases le_total (s l) 0 with h|h
    · rw [max_eq_right h]
      have ha : (-1:ℝ)^3 ≤ (s l)^3 := by
        have hh : s l ^ 2 ≤ 1 := by nlinarith [hl l]
        nlinarith [mul_nonneg (sq_nonneg (s l)) (show 0 ≤ s l + 1 by linarith [hl l])]
      linarith only [mul_le_mul_of_nonneg_left ha (hc l)]
    · rw [max_eq_left h]
      linarith only [hc l]
  · intro l
    have h : s l ^ 2 ≤ 1 + max (s l) 0 ^ 3 := by
      rcases le_total (s l) 1 with h|h
      · nlinarith [hl l, pow_nonneg (le_max_right (s l) (0:ℝ)) 3]
      rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (s l)) (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left h (hc l)]
  · intro r hr
    have h1 := hm.mul_left (3*r)
    rw [mul_one] at h1
    have h2 := hm.mul_left (r^3)
    rw [mul_one] at h2
    apply hasSum_le _ (hsecond.mul_left (3*r)) ((h1.add (hz.mul_left 2)).add h2)
    intro l
    have h : 3*r*s l^2 ≤ 3*r + 2*(max (s l) 0)^3 + r^3 := by
      rcases le_total (s l) 0 with h|h
      · rw [max_eq_right h]
        have hh : s l ^ 2 ≤ 1 := by nlinarith [hl l]
        linarith [mul_le_mul_of_nonneg_left hh hr, pow_nonneg hr 3]
      rw [max_eq_left h]
      linarith only [mul_nonneg (sq_nonneg (s l-r)) (show 0 ≤ 2*s l+r by positivity), hr]
    linarith only [mul_le_mul_of_nonneg_left h (hc l)]

end Multiplicity
