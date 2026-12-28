-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Use the positive cubic tail to contradict the stability inequality in the plane.
module
public import Multiplicity.Proofs.Scalar
public import Multiplicity.Proofs.CubicHigh
public import Multiplicity.Proofs.CubicLow

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


/-- The positive cubic tail is summable whenever the signed real third moment is summable. -/
theorem positive_cubic_summable (s C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l)
    (h : Summable (fun l => C l * (s l)^3)) :
    Summable (fun l => C l * (max (s l) 0)^3) := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hC l)
    (pow_nonneg (le_max_right _ _) _)) ?_ h.abs
  intro l
  rcases le_total (s l) 0 with hl|hl
  · rw [max_eq_right hl, zero_pow (by decide : 3 ≠ 0), mul_zero]
    exact abs_nonneg _
  rw [max_eq_left hl]
  exact le_abs_self _

/-- With a previous mode at scaled gap −1, the planar moment identities and stability
are incompatible with the strict directional threshold. -/
theorem moments_exclude (k : ℕ) (p M N : ℝ) (s c C : ℕ → ℝ)
    (hp : 0 < p) (hp' : p < 1) (ha : threshold < c k)
    (hs : ∀ l, -1 ≤ s l) (hk : s k = -1)
    (hc : ∀ l, 0 ≤ c l) (hle : ∀ l, c l ≤ C l)
    (hm : HasSum c (1/2 : ℝ)) (ht : HasSum C 1)
    (hfirst : HasSum (fun l => c l * s l) (p/4))
    (hsecond : HasSum (fun l => C l * (s l)^2) M)
    (hthird : HasSum (fun l => C l * (s l)^3) N)
    (hstab : 16*N ≤ 2*p^3 + 4*p*M) : False := by
  have hC (l) := (hc l).trans (hle l)
  have hz := (positive_cubic_summable s C hC hthird.summable).hasSum
  have h4 := above_four p (c k) _ hp ha
    (cubic_tail_lower k p _ s c C hk hc hle hm hfirst hz)
  have hh := cubic_tail_upper _ M N s C hC hs ht hsecond hthird hz
  exact cubic_impossible p _ M N hp hp' h4 hh.1 hh.2.1 hstab

/-- Scaling the signed moments by the gap. All sums include the simple pole with zero value. -/
theorem unscaled_exclude (k : ℕ) (p U N : ℝ) (t c C : ℕ → ℝ)
    (hp : 0 < p) (hp' : p < 1) (ha : threshold < c k)
    (hg : ∀ l, t l ≤ -p ∨ 0 ≤ t l) (hk : t k = -p)
    (hc : ∀ l, 0 ≤ c l) (hle : ∀ l, c l ≤ C l)
    (hm : HasSum c (1/2 : ℝ)) (ht : HasSum C 1)
    (hfirst : HasSum (fun l => c l / t l) (1/4))
    (hsecond : HasSum (fun l => C l / (t l)^2) (U/4))
    (hthird : HasSum (fun l => C l / (t l)^3) N)
    (hstab : 16*N ≤ 2+U) : False := by
  refine moments_exclude k p (p^2*(U/4)) (p^3*N) (fun l => p/t l) c C hp hp' ha
    ?_ ?_ hc hle hm ht ?_ ?_ ?_ ?_
  · intro l
    rcases hg l with h|h
    · apply (le_div_iff_of_neg (show t l < 0 by linarith)).2
      linarith
    · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (div_nonneg hp.le h)
  · simp [hk, hp.ne']
  · have h := hfirst.mul_left p
    rw [show p*(1/4:ℝ) = p/4 by ring] at h
    refine h.congr_fun fun l => ?_
    ring
  · refine (hsecond.mul_left (p^2)).congr_fun fun l => ?_
    rw [div_pow]
    ring
  · refine (hthird.mul_left (p^3)).congr_fun fun l => ?_
    rw [div_pow]
    ring
  linarith only [mul_le_mul_of_nonneg_left hstab (pow_nonneg hp.le 3)]

end Multiplicity
