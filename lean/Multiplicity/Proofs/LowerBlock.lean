-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Completing-the-square lower-block bound for first and second eigenvalue variations.
module
public import Multiplicity.Defs.Domain
@[expose] public noncomputable section
namespace Multiplicity

open Filter Topology

/-!
# Lower-block square completion for first and second eigenvalue variations

In Section 2 of the paper, trial spaces of dimension `k + 1` on a deformed domain `O_t` decompose
into a fixed-dimension lower-mode coefficient space `E` with spectral gap `δ > 0` and a scalar
coordinate `a : ℝ` along a top-mode trial `u_t`.

* If mixed entries between lower modes and `u_t` are `O(|t|^m)`, completing the square against the
  strictly negative lower block `-δ * ‖x‖^2` shifts the top diagonal coefficient `diag t` by at
  most `(C^2 / δ) * |t|^(2 * m)`.
* Both variations also require that for every sufficiently small `|t|` there is a nonzero pair
  `(x, a)` with `0 ≤ f t x a`. Minimality and min–max give this in the application.
  Together with the upper bound above, this gives the following implications.
* For `m = 1` the cost is `O(|t|^2)`, so `diag t = t * A + O(|t|^2)` implies `A = 0`.
* For `m = 2` the cost is `O(|t|^4)`, so `diag t = t^2 * B + O(|t|^3)` implies `0 ≤ B`.
-/

/-- Algebraic completing-the-square identity against a nonvanishing lower-block gap `δ`:
mixed terms of order `|t|^m` shift the `a^2` coefficient by `(C^2 / δ) * |t|^(2 * m)`. -/
theorem lower_block_complete_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : δ ≠ 0) (C t d : ℝ) (m : ℕ) (x : E) (a : ℝ) :
    -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + d * a ^ 2 =
      -δ * (‖x‖ - C / δ * |t| ^ m * |a|) ^ 2 + (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 := by
  have hpow : C ^ 2 / δ * |t| ^ (2 * m) * a ^ 2 = C ^ 2 / δ * (|t| ^ m) ^ 2 * |a| ^ 2 := by
    rw [mul_comm 2 m, pow_mul, sq_abs]
  calc
    -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + d * a ^ 2
        = -δ * (‖x‖ - C / δ * |t| ^ m * |a|) ^ 2 +
            (d * a ^ 2 + C ^ 2 / δ * (|t| ^ m) ^ 2 * |a| ^ 2) := by
          field_simp [hδ]
          ring
    _ = -δ * (‖x‖ - C / δ * |t| ^ m * |a|) ^ 2 + (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 := by
          rw [add_mul, hpow]

/-- Eliminating the lower-mode vector `x : E` by completing the square against `δ > 0` costs
`(C^2 / δ) * |t|^(2 * m)` on the scalar `a^2` block. -/
theorem lower_block_upper_le_completed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (C t d : ℝ) (m : ℕ) (x : E) (a : ℝ) :
    -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + d * a ^ 2 ≤
      (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 := by
  rw [lower_block_complete_sq hδ.ne' C t d m x a]
  have hsq : 0 ≤ δ * (‖x‖ - C / δ * |t| ^ m * |a|) ^ 2 :=
    mul_nonneg hδ.le (sq_nonneg _)
  linarith

/-- First-variation square completion (`m = 1`): mixed entries of order `|t|` cost order **two**
(`(C^2 / δ) * |t|^2`) on the top diagonal entry. -/
theorem first_variation_mixed_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (C t d : ℝ) (x : E) (a : ℝ) :
    -δ * ‖x‖ ^ 2 + 2 * C * |t| * ‖x‖ * |a| + d * a ^ 2 ≤
      (d + C ^ 2 / δ * |t| ^ 2) * a ^ 2 := by
  simpa using lower_block_upper_le_completed hδ C t d 1 x a

/-- Second-variation square completion (`m = 2`): mixed entries of order `|t|^2` cost order **four**
(`(C^2 / δ) * |t|^4`) on the top diagonal entry. -/
theorem second_variation_mixed_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) (C t d : ℝ) (x : E) (a : ℝ) :
    -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ 2 * ‖x‖ * |a| + d * a ^ 2 ≤
      (d + C ^ 2 / δ * |t| ^ 4) * a ^ 2 :=
  lower_block_upper_le_completed hδ C t d 2 x a

/-- Pointwise lower-block diagonal estimate at a fixed parameter `t`: if a form `f` satisfies the
block upper bound and admits a non-both-zero pair `(x, a)` with `0 ≤ f x a`, then
`-(C^2 / δ) * |t|^(2 * m) ≤ d`. -/
theorem lower_block_min_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} {δ C t d : ℝ} {m : ℕ}
    (hδ : 0 < δ)
    (hbound : ∀ (x : E) (a : ℝ),
      f x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + d * a ^ 2)
    (hnonneg : ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f x a) :
    -(C ^ 2 / δ) * |t| ^ (2 * m) ≤ d := by
  rcases hnonneg with ⟨x, a, hxa, hf⟩
  by_cases ha : a = 0
  · have hx : x ≠ 0 := hxa.resolve_right (not_not.mpr ha)
    have h0 : f x 0 ≤ -δ * ‖x‖ ^ 2 := by simpa using hbound x 0
    rw [ha] at hf
    have hnx : 0 < δ * ‖x‖ ^ 2 := mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hx))
    linarith
  · have hle : 0 ≤ (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 :=
      hf.trans ((hbound x a).trans (lower_block_upper_le_completed hδ C t d m x a))
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    by_contra! hlt
    have hneg : (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) ha2
    linarith

/-- Filter-general version of `lower_block_min` over any filter `l : Filter ℝ` (for example
`𝓝 (0 : ℝ)` or the punctured neighborhood `𝓝[≠] (0 : ℝ)`). -/
theorem lower_block_min_of_filter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℝ} {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C : ℝ} {m : ℕ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in l, ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in l, ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a) :
    ∀ᶠ t in l, -(C ^ 2 / δ) * |t| ^ (2 * m) ≤ diag t :=
  (hbound.and hnonneg).mono fun _ ⟨hb, hn⟩ => lower_block_min_at hδ hb hn

/-- General lower-block estimate for both first (`m = 1`) and second (`m = 2`) variations:
if `f t x a ≤ -δ * ‖x‖^2 + 2 * C * |t|^m * ‖x‖ * |a| + diag t * a^2` eventually near `0` with
`δ > 0`, and min-max prevents strict negativity (`∃ x a` not both zero with `0 ≤ f t x a`),
then `-(C^2 / δ) * |t|^(2 * m) ≤ diag t` eventually near `0`. -/
theorem lower_block_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C : ℝ} {m : ℕ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), -(C ^ 2 / δ) * |t| ^ (2 * m) ≤ diag t :=
  lower_block_min_of_filter hδ hbound hnonneg

/-- Specialization of `lower_block_min` to first variation (`m = 1`), where mixed entries of order
`|t|` cost order **two** (`(C^2 / δ) * |t|^2`). -/
theorem lower_block_min_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), -(C ^ 2 / δ) * |t| ^ 2 ≤ diag t := by
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ 1 * ‖x‖ * |a| + diag t * a ^ 2 := by
    simpa only [pow_one] using hbound
  exact lower_block_min hδ hb hnonneg

/-- Specialization of `lower_block_min` to second variation (`m = 2`), where mixed entries of order
`|t|^2` cost order **four** (`(C^2 / δ) * |t|^4`). -/
theorem lower_block_min_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ 2 * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a) :
    ∀ᶠ t in 𝓝 (0 : ℝ), -(C ^ 2 / δ) * |t| ^ 4 ≤ diag t :=
  lower_block_min (m := 2) hδ hbound hnonneg

/-- Punctured-neighborhood first-order asymptotic corollary: if `-M * |t|^2 ≤ diag t` and
`|diag t - t * A| ≤ D * |t|^2` eventually for `t ≠ 0` near `0`, then `A = 0`. -/
theorem lower_block_first_variation_diag_punctured {diag : ℝ → ℝ} {M D A : ℝ}
    (hlow : ∀ᶠ t in 𝓝[≠] (0 : ℝ), -M * |t| ^ 2 ≤ diag t)
    (happrox : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |diag t - t * A| ≤ D * |t| ^ 2) :
    A = 0 := by
  have hcomb := hlow.and happrox
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  rcases hcomb with ⟨r, hr, h⟩
  set K : ℝ := |D + M| + 1
  have hK : 0 < K := by positivity
  have hDM : D + M ≤ K := by
    have := le_abs_self (D + M)
    linarith
  have hineq : ∀ t : ℝ, t ≠ 0 → |t| < r → -t * A ≤ K * t ^ 2 := by
    intro t ht0 htr
    have hdist : dist t 0 < r := by simpa [Real.dist_eq] using htr
    rcases h hdist ht0 with ⟨h1, h2⟩
    have h3 : diag t - t * A ≤ D * |t| ^ 2 := (le_abs_self _).trans h2
    have h4 : -t * A ≤ (D + M) * t ^ 2 := by
      rw [sq_abs] at h1 h3
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_right hDM (sq_nonneg t))
  by_contra hA
  set s : ℝ := min (r / 2) (|A| / (2 * K))
  have hs_pos : 0 < s :=
    lt_min (half_pos hr) (div_pos (abs_pos.mpr hA) (by positivity))
  have hs_lt_r : s < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hKs_lt : K * s < |A| := by
    have hs_le : s ≤ |A| / (2 * K) := min_le_right _ _
    have h1 : K * s ≤ K * (|A| / (2 * K)) := mul_le_mul_of_nonneg_left hs_le hK.le
    have h2 : K * (|A| / (2 * K)) = |A| / 2 := by
      field_simp [hK.ne']
    have hA_pos : 0 < |A| := abs_pos.mpr hA
    linarith
  rcases lt_or_gt_of_ne hA with hA_neg | hA_pos
  · have ht := hineq s hs_pos.ne' (by simpa [abs_of_pos hs_pos] using hs_lt_r)
    have hstrict : K * s ^ 2 < s * |A| := by
      have := mul_lt_mul_of_pos_left hKs_lt hs_pos
      linarith
    rw [abs_of_neg hA_neg] at hstrict
    linarith
  · have ht := hineq (-s) (neg_ne_zero.mpr hs_pos.ne')
      (by simpa [abs_neg, abs_of_pos hs_pos] using hs_lt_r)
    have hstrict : K * (-s) ^ 2 < s * |A| := by
      have := mul_lt_mul_of_pos_left hKs_lt hs_pos
      linarith
    rw [abs_of_pos hA_pos] at hstrict
    linarith

/-- First-variation diagonal corollary (`m = 1`): if `diag t` is bounded below by `-M * |t|^2`
and `|diag t - t * A| ≤ D * |t|^2` eventually near `0`, then `A = 0`. -/
theorem lower_block_first_variation_diag {diag : ℝ → ℝ} {M D A : ℝ}
    (hlow : ∀ᶠ t in 𝓝 (0 : ℝ), -M * |t| ^ 2 ≤ diag t)
    (happrox : ∀ᶠ t in 𝓝 (0 : ℝ), |diag t - t * A| ≤ D * |t| ^ 2) :
    A = 0 :=
  lower_block_first_variation_diag_punctured
    (hlow.filter_mono nhdsWithin_le_nhds)
    (happrox.filter_mono nhdsWithin_le_nhds)

/-- End-to-end first-variation corollary (`m = 1`): under the `lower_block_min` hypotheses with
order-`|t|` mixed terms (which cost order `|t|^2` after square completion) and
`|diag t - t * A| ≤ D * |t|^2` eventually near `0`, one has `A = 0`. -/
theorem lower_block_first_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C D A : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a)
    (happrox : ∀ᶠ t in 𝓝 (0 : ℝ), |diag t - t * A| ≤ D * |t| ^ 2) :
    A = 0 := by
  have hlow := lower_block_min_first hδ hbound hnonneg
  exact lower_block_first_variation_diag (M := C ^ 2 / δ) hlow happrox

/-- Variant of `lower_block_first_variation` written explicitly with `|t| ^ 1` (`m = 1`). -/
theorem lower_block_min_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C D A : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ 1 * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a)
    (happrox : ∀ᶠ t in 𝓝 (0 : ℝ), |diag t - t * A| ≤ D * |t| ^ 2) :
    A = 0 :=
  lower_block_first_variation_diag (M := C ^ 2 / δ)
    (lower_block_min (m := 1) hδ hbound hnonneg) happrox

/-- Positive half-neighborhood second-order asymptotic corollary: if `-M * |t|^4 ≤ diag t` and
`|diag t - t^2 * B| ≤ D * |t|^3` eventually for `t > 0` near `0`, then `0 ≤ B`. -/
theorem lower_block_second_variation_diag_nhdsGT {diag : ℝ → ℝ} {M D B : ℝ}
    (hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), -M * |t| ^ 4 ≤ diag t)
    (happrox : ∀ᶠ t in 𝓝[>] (0 : ℝ), |diag t - t ^ 2 * B| ≤ D * |t| ^ 3) :
    0 ≤ B := by
  have hcomb := hlow.and happrox
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  rcases hcomb with ⟨r, hr, h⟩
  set K : ℝ := |D| + |M| + 1
  have hK : 0 < K := by positivity
  by_contra! hB
  set t : ℝ := min (r / 2) (min 1 ((-B) / (2 * K)))
  have ht_pos : 0 < t :=
    lt_min (half_pos hr) (lt_min one_pos (div_pos (by linarith) (by positivity)))
  have ht_lt_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_B : t ≤ (-B) / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hdist : dist t 0 < r := by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_r
  rcases h hdist ht_pos with ⟨h1, h2⟩
  have h3 : diag t - t ^ 2 * B ≤ D * |t| ^ 3 := (le_abs_self _).trans h2
  rw [abs_of_pos ht_pos] at h1 h3
  have hmul : t ^ 2 * (-B) ≤ t ^ 2 * (D * t + M * t ^ 2) := by linarith
  have hcancel : -B ≤ D * t + M * t ^ 2 :=
    le_of_mul_le_mul_left hmul (sq_pos_of_pos ht_pos)
  have hDt : D * t ≤ |D| * t :=
    mul_le_mul_of_nonneg_right (le_abs_self D) ht_pos.le
  have ht2_le : t ^ 2 ≤ t := by nlinarith
  have hMt : M * t ^ 2 ≤ |M| * t := by
    calc
      M * t ^ 2 ≤ |M| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)
      _ ≤ |M| * t := mul_le_mul_of_nonneg_left ht2_le (abs_nonneg M)
  have hKt : K * t ≤ (-B) / 2 := by
    have h4 : K * t ≤ K * ((-B) / (2 * K)) := mul_le_mul_of_nonneg_left ht_le_B hK.le
    have h5 : K * ((-B) / (2 * K)) = (-B) / 2 := by
      field_simp [hK.ne']
    linarith
  have hsum : D * t + M * t ^ 2 < K * t := by
    calc
      D * t + M * t ^ 2 ≤ (|D| + |M|) * t := by linarith
      _ < (|D| + |M| + 1) * t := by nlinarith
  linarith

/-- Punctured-neighborhood second-order asymptotic corollary (`t ≠ 0` near `0`). -/
theorem lower_block_second_variation_diag_punctured {diag : ℝ → ℝ} {M D B : ℝ}
    (hlow : ∀ᶠ t in 𝓝[≠] (0 : ℝ), -M * |t| ^ 4 ≤ diag t)
    (happrox : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |diag t - t ^ 2 * B| ≤ D * |t| ^ 3) :
    0 ≤ B :=
  have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
  lower_block_second_variation_diag_nhdsGT
    (hlow.filter_mono hmono)
    (happrox.filter_mono hmono)

/-- Second-variation diagonal corollary (`m = 2`): if `diag t` is bounded below by `-M * |t|^4`
and `|diag t - t^2 * B| ≤ D * |t|^3` eventually near `0`, then `0 ≤ B`. -/
theorem lower_block_second_variation_diag {diag : ℝ → ℝ} {M D B : ℝ}
    (hlow : ∀ᶠ t in 𝓝 (0 : ℝ), -M * |t| ^ 4 ≤ diag t)
    (happrox : ∀ᶠ t in 𝓝 (0 : ℝ), |diag t - t ^ 2 * B| ≤ D * |t| ^ 3) :
    0 ≤ B :=
  lower_block_second_variation_diag_nhdsGT
    (hlow.filter_mono nhdsWithin_le_nhds)
    (happrox.filter_mono nhdsWithin_le_nhds)

/-- End-to-end second-variation corollary (`m = 2`): under the `lower_block_min` hypotheses with
order-`|t|^2` mixed terms (which cost order `|t|^4` after square completion) and
`|diag t - t^2 * B| ≤ D * |t|^3` eventually near `0`, one has `0 ≤ B`. -/
theorem lower_block_second_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ → ℝ} {diag : ℝ → ℝ} {δ C D B : ℝ}
    (hδ : 0 < δ)
    (hbound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (x : E) (a : ℝ),
      f t x a ≤ -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ 2 * ‖x‖ * |a| + diag t * a ^ 2)
    (hnonneg : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (x : E) (a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f t x a)
    (happrox : ∀ᶠ t in 𝓝 (0 : ℝ), |diag t - t ^ 2 * B| ≤ D * |t| ^ 3) :
    0 ≤ B :=
  lower_block_second_variation_diag (M := C ^ 2 / δ)
    (lower_block_min_second hδ hbound hnonneg) happrox

/-!
## Sharpness example on real coefficients (`E = ℝ`)

Taking `E = ℝ`, the quadratic form
`f t x a = -δ * x^2 + 2 * C * |t|^m * x * a - (C^2 / δ) * |t|^(2 * m) * a^2`
satisfies all hypotheses of `lower_block_min` when `δ > 0` and `C ≥ 0` and attains the lower bound
`diag t = -(C^2 / δ) * |t|^(2 * m)` for every `t : ℝ`. Any strictly smaller diagonal value makes
the form strictly negative for all `(x, a) ≠ (0, 0)`.
-/

/-- Explicit real-coefficient quadratic form attaining the `lower_block_min` bound. -/
def lowerBlockSharpForm (δ C : ℝ) (m : ℕ) (t x a : ℝ) : ℝ :=
  -δ * x ^ 2 + 2 * C * |t| ^ m * x * a - C ^ 2 / δ * |t| ^ (2 * m) * a ^ 2

/-- Sharp diagonal coefficient `-(C^2 / δ) * |t|^(2 * m)` attained by `lowerBlockSharpForm`. -/
def lowerBlockSharpDiag (δ C : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -(C ^ 2 / δ) * |t| ^ (2 * m)

/-- Factorization of `lowerBlockSharpForm` as a single nonpositive square when `δ ≠ 0`. -/
theorem lowerBlockSharpForm_eq {δ : ℝ} (hδ : δ ≠ 0) (C : ℝ) (m : ℕ) (t x a : ℝ) :
    lowerBlockSharpForm δ C m t x a = -δ * (x - C / δ * |t| ^ m * a) ^ 2 := by
  unfold lowerBlockSharpForm
  have hpow : |t| ^ (2 * m) = (|t| ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  rw [hpow]
  field_simp [hδ]
  ring

/-- On real coefficients `E = ℝ` with `0 ≤ C`, `lowerBlockSharpForm` satisfies the upper-bound
hypothesis of `lower_block_min` with `diag = lowerBlockSharpDiag δ C m`. -/
theorem lowerBlockSharpForm_bound (δ : ℝ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) (t x a : ℝ) :
    lowerBlockSharpForm δ C m t x a ≤
      -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + lowerBlockSharpDiag δ C m t * a ^ 2 := by
  unfold lowerBlockSharpForm lowerBlockSharpDiag
  simp only [Real.norm_eq_abs, sq_abs]
  have hxa : x * a ≤ |x| * |a| := (le_abs_self (x * a)).trans_eq (abs_mul x a)
  have hcoef : 0 ≤ 2 * C * |t| ^ m := by positivity
  have hmul : 2 * C * |t| ^ m * (x * a) ≤ 2 * C * |t| ^ m * (|x| * |a|) :=
    mul_le_mul_of_nonneg_left hxa hcoef
  linarith

/-- For every `t : ℝ`, `lowerBlockSharpForm` vanishes at the nonzero vector
`(x, a) = ((C / δ) * |t|^m, 1)`, witnessing the min-max nonnegativity hypothesis. -/
theorem lowerBlockSharpForm_witness {δ : ℝ} (hδ : δ ≠ 0) (C : ℝ) (m : ℕ) (t : ℝ) :
    ∃ (x a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ lowerBlockSharpForm δ C m t x a := by
  refine ⟨C / δ * |t| ^ m, 1, Or.inr one_ne_zero, ?_⟩
  rw [lowerBlockSharpForm_eq hδ]
  simp

/-- Complete attainment and optimality statement on real coefficients `E = ℝ`:
`lowerBlockSharpForm` satisfies the hypotheses of `lower_block_min` with exact equality
`diag t = -(C^2 / δ) * |t|^(2 * m)`, whereas any strictly smaller diagonal coefficient `d` makes
the quadratic form strictly negative at every `(x, a) ≠ (0, 0)`. -/
theorem lower_block_min_attained_real {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (m : ℕ) :
    (∀ t x a : ℝ,
      lowerBlockSharpForm δ C m t x a ≤
        -δ * ‖x‖ ^ 2 + 2 * C * |t| ^ m * ‖x‖ * |a| + lowerBlockSharpDiag δ C m t * a ^ 2) ∧
    (∀ t : ℝ, ∃ (x a : ℝ), (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ lowerBlockSharpForm δ C m t x a) ∧
    (∀ t : ℝ, lowerBlockSharpDiag δ C m t = -(C ^ 2 / δ) * |t| ^ (2 * m)) ∧
    (∀ t d x a : ℝ, d < -(C ^ 2 / δ) * |t| ^ (2 * m) → (x ≠ 0 ∨ a ≠ 0) →
      -δ * x ^ 2 + 2 * C * |t| ^ m * x * a + d * a ^ 2 < 0) := by
  refine ⟨lowerBlockSharpForm_bound δ hC m, lowerBlockSharpForm_witness hδ.ne' C m,
    fun _ => rfl, ?_⟩
  intro t d x a hd hxa
  have hid :
      -δ * x ^ 2 + 2 * C * |t| ^ m * x * a + d * a ^ 2 =
        lowerBlockSharpForm δ C m t x a + (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 := by
    unfold lowerBlockSharpForm
    ring
  rw [hid, lowerBlockSharpForm_eq hδ.ne']
  have hsq : -δ * (x - C / δ * |t| ^ m * a) ^ 2 ≤ 0 := by
    have := mul_nonneg hδ.le (sq_nonneg (x - C / δ * |t| ^ m * a))
    linarith
  by_cases ha : a = 0
  · have hx : x ≠ 0 := hxa.resolve_right (not_not.mpr ha)
    subst ha
    have hpos : 0 < δ * x ^ 2 := mul_pos hδ (sq_pos_of_ne_zero hx)
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    linarith
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hneg : (d + C ^ 2 / δ * |t| ^ (2 * m)) * a ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) ha2
    linarith

end Multiplicity
