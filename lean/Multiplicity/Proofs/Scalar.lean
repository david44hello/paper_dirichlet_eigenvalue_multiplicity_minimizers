-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Exclude the high-dimensional inequality and separate the two sharp planar thresholds.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


/-- The normalized spectral inequality cannot hold above the plane. -/
theorem higher_impossible (d p A : ℝ) (hd : 3 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (hA : 0 ≤ A) (ha : d*A ≤ 1)
    (he : 0 ≤ -(1-p) - d*p/4 + (3-(d+2)/4*p)*A) : False := by
  have hd' : 0 < d := by linarith
  have hpos : 0 < 3-(d+2)/4*p := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hA, mul_pos hd' hp]
  have htr := mul_le_mul_of_nonneg_left ha hpos.le
  have hstrict := mul_pos (mul_pos (show 0 < d-1 by linarith)
    (show 0 < d-2 by linarith)) hp
  linarith only [mul_nonneg hd'.le he, htr, hstrict, hd]

def threshold : ℝ := (3 - Real.sqrt 5) / 2

theorem threshold_bounds : 3/8 < threshold ∧ threshold < 1/2 ∧
    threshold^2 - 3*threshold + 1 = 0 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold threshold
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith

/-- Evaluate two supporting lines for the exact directional remainder.
The first gives the gap bound. The second gives the sharp lower threshold. -/
theorem planar_threshold (p A : ℝ) (hp : 0 < p) (hp' : p < 1) (ha : A ≤ 1/2)
    (he : ∀ q : ℝ, 0 ≤ -1+p/2+(3-p)*A-2*q*A+q^2*(1-3*p/2)) :
    p ≤ 1/3 ∧ threshold < A := by
  have hbound : p ≤ 1/3 := by
    linarith only [he 1, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'.le)]
  refine ⟨hbound, ?_⟩
  obtain ⟨hlo, hhi, ht⟩ := threshold_bounds
  have hpos : 0 < 3 - p - 2*threshold := by linarith
  have hneg : 1/2 - threshold - 3/2*threshold^2 < 0 := by nlinarith
  by_contra! h
  linarith only [he threshold, mul_le_mul_of_nonneg_left h hpos.le, ht,
    mul_neg_of_pos_of_neg hp hneg]

/-- The lower bound uses a supporting line at 1 + √5 for the cubic. -/
theorem above_four (p A Z : ℝ) (hp : 0 < p) (ha : threshold < A)
    (he : ∀ r : ℝ, 0 ≤ r → 3*r^2*(p/4+A) - 2*r^3*(1/2-A) ≤ Z) : 4 < Z := by
  let r := 1 + Real.sqrt 5
  have hr : 0 < r := by unfold r; positivity
  have hi : 3*r^2*threshold - 2*r^3*(1/2-threshold) = 4 := by
    unfold r threshold
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    ring_nf
    simp only [show Real.sqrt 5 ^ 4 = 25 by
        calc
          _ = (Real.sqrt 5 ^ 2)^2 := by ring
          _ = 25 := by rw [hs]; norm_num,
      show Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 by rw [pow_succ, hs], hs]
    ring
  have hleft := mul_lt_mul_of_pos_left (show threshold < p/4+A by linarith)
    (show 0 < 3*r^2 by positivity)
  have hright := mul_lt_mul_of_pos_left (show 1/2-A < 1/2-threshold by linarith)
    (show 0 < 2*r^3 by positivity)
  linarith only [hi, he r hr.le, hleft, hright]

/-- Incompatible moments after multiplying the stability bound by the cube of the spectral gap. -/
theorem cubic_impossible (p Z M N : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hZ : 4 < Z) (hl : Z-1 ≤ N) (hm : M ≤ 1+Z) (he : 16*N ≤ 2*p^3 + 4*p*M) : False := by
  have hp3 : p^3 ≤ 1 := by simpa using pow_le_pow_left₀ hp.le hp'.le 3
  have hpm : p*M ≤ 1+Z := (mul_le_mul_of_nonneg_left hm hp.le).trans
    (mul_le_of_le_one_left (by linarith) hp'.le)
  linarith only [hZ, hl, he, hp3, hpm]

end Multiplicity
