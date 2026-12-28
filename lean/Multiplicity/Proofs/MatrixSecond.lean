-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Deduce a nonnegative quadratic coefficient when the top and mixed derivatives vanish.
module
public import Multiplicity.Proofs.TrialMatrix
public import Multiplicity.Proofs.MinMax

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {k d : ℕ} {O : Set (Space d)} {U : ℝ → Set (Space d)}
  {p : ℝ} {A : ℝ → Bilin k}

theorem lower_persists (hp : 0 < p) (hi : Initial A p) (hc : ContinuousAt A 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Space k,
      A t (baseVec x) (baseVec x) ≤ -(p/2)*‖x‖^2 := by
  change Tendsto A (𝓝 0) (𝓝 (A 0)) at hc
  have he : ∀ᶠ t in 𝓝 (0:ℝ), dist (A t) (A 0) < p/2 :=
    Metric.tendsto_nhds.mp hc _ (half_pos hp)
  filter_upwards [he] with t ht
  have ht' : ‖A t - A 0‖ < p/2 := (dist_eq_norm (A t) (A 0)).symm.trans_lt ht
  intro x
  have h := bilin_bound (A t - A 0) (baseVec x) (baseVec x)
  rw [norm_base] at h
  have hdiff : A t (baseVec x) (baseVec x) - A 0 (baseVec x) (baseVec x)
      ≤ ‖A t - A 0‖ * ‖x‖ * ‖x‖ := (le_abs_self _).trans h
  linarith only [hi.lower x, hdiff, mul_le_mul_of_nonneg_right ht'.le (sq_nonneg ‖x‖)]

theorem cross_order_two (hi : Initial A p) (hs : ContDiff ℝ 3 A)
    (h : ∀ x, deriv A 0 (baseVec x) (lastVec k) = 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Space k,
      |A t (baseVec x) (lastVec k)| ≤ C * |t|^2 * ‖x‖ := by
  obtain ⟨C,_,hc⟩ := first_remainder (hs.of_le (by norm_num))
  refine ⟨C, ?_⟩
  filter_upwards [hc] with t ht
  intro x
  have hl := bilin_bound (A t - (A 0 + t • deriv A 0)) (baseVec x) (lastVec k)
  rw [norm_base, norm_last, mul_one] at hl
  change |A t (baseVec x) (lastVec k) -
    (A 0 (baseVec x) (lastVec k) + t * deriv A 0 (baseVec x) (lastVec k))| ≤ _ at hl
  rw [hi.cross, h, mul_zero, add_zero, sub_zero] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem top_order_three (hi : Initial A p) (hs : ContDiff ℝ 3 A)
    (h : deriv A 0 (lastVec k) (lastVec k) = 0) :
    ∃ D : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      |A t (lastVec k) (lastVec k) - t^2 * second A (lastVec k) (lastVec k)| ≤ D * |t|^3 := by
  obtain ⟨C,_,hc⟩ := second_remainder hs
  refine ⟨C, ?_⟩
  filter_upwards [hc] with t ht
  have hl := bilin_bound (A t - (A 0 + t • deriv A 0 + t^2 • second A))
    (lastVec k) (lastVec k)
  rw [norm_last, mul_one, mul_one] at hl
  change |A t (lastVec k) (lastVec k) -
    (A 0 (lastVec k) (lastVec k) + t * deriv A 0 (lastVec k) (lastVec k) +
      t^2 * second A (lastVec k) (lastVec k))| ≤ _ at hl
  rw [hi.top, h, mul_zero, add_zero, zero_add] at hl
  exact hl.trans ht

theorem matrix_second (ho : Domain O) (hk : eig O k = 1)
    (M : MatrixPath O k realTrial U) (hmin : ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (U t) k)
    (hp : 0 < p) (hi : Initial M.A p)
    (hcross : ∀ x, deriv M.A 0 (baseVec x) (lastVec k) = 0)
    (htop : deriv M.A 0 (lastVec k) (lastVec k) = 0) :
    0 ≤ second M.A (lastVec k) (lastVec k) := by
  obtain ⟨C,hC⟩ := cross_order_two hi M.smooth hcross
  obtain ⟨D,hD⟩ := top_order_three hi M.smooth htop
  refine lower_block_second_variation (f := fun t => asForm (M.A t))
    (diag := fun t => M.A t (lastVec k) (lastVec k)) (C := C) (D := D)
    (half_pos hp) ?_ ?_ hD
  · filter_upwards [lower_persists hp hi M.smooth.continuous.continuousAt,hC] with t hl hm
    intro x a
    rw [bilin_expand _ (M.symm t)]
    have hmul := (le_abs_self (M.A t (baseVec x) (lastVec k)*a)).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hm x) (abs_nonneg a) :
        |M.A t (baseVec x) (lastVec k)*a| ≤ C * |t|^2 * ‖x‖ * |a|)
    linarith only [hmul,hl x]
  · filter_upwards [hmin, M.valid] with t ht hv
    exact trial_bound k _ _ ho hk ht _ hv

end Multiplicity
