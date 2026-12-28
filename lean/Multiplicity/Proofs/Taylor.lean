-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Bound Taylor remainders in a normed space, including operator norm for bilinear trial matrices.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic coefficient in ordinary power series convention. -/
def second (f : ℝ → E) := (1/2:ℝ) • iteratedDeriv 2 f 0

theorem taylor_two (f : ℝ → E) (t : ℝ) :
    taylorWithinEval f 2 univ 0 t = f 0 + t • deriv f 0 + (t^2) • second f := by
  rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
  simp only [iteratedDerivWithin_univ, second, ← mul_smul]
  norm_num [Nat.factorial, mul_comm]

theorem second_remainder {f : ℝ → E} (hf : ContDiff ℝ 3 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ‖f t - (f 0 + t • deriv f 0 + (t^2) • second f)‖ ≤ C * |t|^3 := by
  let v := iteratedDeriv 3 f (0:ℝ)
  refine ⟨1 + 6⁻¹ * ‖v‖, by positivity, ?_⟩
  filter_upwards [(taylor_isLittleO_univ (x₀ := 0) (n := 3) hf).def one_pos] with t ht
  let p := taylorWithinEval f 2 univ 0 t
  let q := taylorWithinEval f 3 univ 0 t
  have hq : q = p + ((6:ℝ)⁻¹ * t^3) • v := by
    unfold q p v
    rw [taylorWithinEval_succ f 2]
    norm_num [Nat.factorial]
  have hrem : ‖f t - q‖ ≤ |t|^3 := by simpa [q, Real.norm_eq_abs] using ht
  rw [← taylor_two]
  change ‖f t - p‖ ≤ _
  rw [← sub_add_sub_cancel (f t) q p]
  refine (norm_add_le _ _).trans ?_
  rw [hq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<6⁻¹)]
  rw [hq] at hrem
  linarith only [hrem]

theorem first_remainder {f : ℝ → E} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ‖f t - (f 0 + t • deriv f 0)‖ ≤ C * |t|^2 := by
  refine ⟨1 + ‖second f‖, by positivity, ?_⟩
  filter_upwards [(taylor_isLittleO_univ (x₀ := 0) (n := 2) hf).def one_pos] with t ht
  let q := taylorWithinEval f 2 univ 0 t
  have hrem : ‖f t - q‖ ≤ |t|^2 := by simpa [q, Real.norm_eq_abs] using ht
  rw [← sub_add_sub_cancel (f t) q (f 0 + t • deriv f 0)]
  refine (norm_add_le _ _).trans ?_
  have hq : q - (f 0 + t • deriv f 0) = (t^2) • second f := by
    unfold q
    rw [taylor_two, add_sub_cancel_left]
  rw [hq, norm_smul, Real.norm_eq_abs, abs_pow]
  linarith only [hrem]

end Multiplicity
