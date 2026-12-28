-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Extend the Helmholtz test identity from the smooth core to arbitrary Dirichlet data by approximation.
module
public import Multiplicity.Proofs.TestSelf
public import Multiplicity.Defs.Transport

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u v : Scalar d}

theorem integrated_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g h : Space d → E} {μ : Measure (Space d)}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) (s : ℝ) :
    2*s*((∫ x, ⟪f x, g x⟫_ℝ ∂μ) - (∫ x, ⟪f x, h x⟫_ℝ ∂μ)) ≤
    s^2*(∫ x, ⟪f x, f x⟫_ℝ ∂μ) + (∫ x, ‖g x-h x‖^2 ∂μ) := by
  have hii := integrable_ip hf hf
  have hij := integrable_ip hf hg
  have hik := integrable_ip hf hh
  have hsub : Integrable (fun x => ‖g x-h x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (hg.sub hh).aestronglyMeasurable).mp (hg.sub hh)
  rw [← integral_sub hij hik, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hii.const_mul (s^2)) hsub]
  apply integral_mono ((hij.sub hik).const_mul _) ((hii.const_mul _).add hsub)
  intro x
  have hq := sq_nonneg ‖s • f x - (g x - h x)‖
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, inner_sub_right] at hq
  dsimp
  rw [real_inner_self_eq_norm_sq]
  linarith only [hq]

theorem weak_test (ho : Domain O) (hu : Solves O u 1) (hv : Dirichlet O v) :
    bulk O u v = 0 := by
  let A := stiffness O u u + l2 O u u
  let B := bulk O u v
  have hn : 0 ≤ A := add_nonneg
    (integral_nonneg fun _ => real_inner_self_nonneg)
    (integral_nonneg fun _ => mul_self_nonneg _)
  have hb (s : ℝ) : 2*s*B ≤ s^2*A := by
    by_contra! h
    obtain ⟨w,hw,hd⟩ := hv.2 _ (sub_pos.mpr h)
    have hs : ContDiff ℝ ∞ w := hw.1
    have h₁ := integrated_difference hu.1.2.2 hv.1.2.2
      (continuous_L2 ho (grad_smooth hs).continuous) s
    have h₂ := integrated_difference hu.1.2.1 hv.1.2.1 (continuous_L2 ho hs.continuous) (-s)
    have hq := hu.2 w hw
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h₂
    simp_rw [show ∀ x, v x * u x = u x * v x from fun _ => mul_comm _ _,
      show ∀ x, w x * u x = u x * w x from fun _ => mul_comm _ _] at h₂
    unfold B A bulk stiffness l2 at *
    linarith only [h₁, h₂, hd, congrArg (s * ·) hq]
  change B = 0
  have hp : 0 < A+1 := by linarith
  have hh := hb (B/(A+1))
  field_simp at hh
  nlinarith [mul_nonneg hn (sq_nonneg B), sq_nonneg B]

end Multiplicity
