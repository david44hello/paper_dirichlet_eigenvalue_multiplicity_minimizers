-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Pass from the smooth core to testing the weak eigenvalue equation against its own solution.
module
public import Multiplicity.Proofs.Calculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)}

theorem continuous_L2 {E : Type*} [NormedAddCommGroup E] (ho : Domain O)
    {f : Space d → E} (hf : Continuous f) : MemLp f 2 (volume.restrict O) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (volume_integrable ho (hf.norm.pow 2))

theorem integrable_ip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Space d → E} {μ : Measure (Space d)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫_ℝ) μ := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact Eventually.of_forall fun x => norm_inner_le_norm _ _

theorem integral_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Space d → E} {μ : Measure (Space d)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (s : ℝ) :
    2*s*((∫ x, ⟪f x, f x⟫_ℝ ∂μ) - (∫ x, ⟪f x, g x⟫_ℝ ∂μ)) ≤
    s^2*(∫ x, ⟪f x, f x⟫_ℝ ∂μ) + (∫ x, ‖f x-g x‖^2 ∂μ) := by
  have hii := integrable_ip hf hf
  have hij := integrable_ip hf hg
  have hsub : Integrable (fun x => ‖f x-g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (hf.sub hg).aestronglyMeasurable).mp (hf.sub hg)
  rw [← integral_sub hii hij, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_ip hf hf).const_mul (s^2)) hsub]
  apply integral_mono ((hii.sub hij).const_mul _) (((integrable_ip hf hf).const_mul _).add hsub)
  intro x
  have h := sq_nonneg ‖s • f x - (f x - g x)‖
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  dsimp
  rw [real_inner_self_eq_norm_sq]
  linarith only [h]

theorem unit_energy (O : Set (Space d)) (u : Scalar d) (ho : Domain O)
    (hu : UnitMode O 1 u) : stiffness O u u = l2 O u u := by
  have hgrad := hu.1.1.2.2
  have hl2 := hu.1.1.2.1
  have hnorm := hu.2.2
  let A := stiffness O u u
  have hnon : 0 ≤ A := integral_nonneg fun _ => real_inner_self_nonneg
  have hb (s : ℝ) : 2*s*(A-1) ≤ s^2*(A+1) := by
    by_contra! h
    obtain ⟨v,hv,hd⟩ := hu.1.2 _ (sub_pos.mpr h)
    have hs : ContDiff ℝ ∞ v := hv.1
    have hv₁ := continuous_L2 ho hs.continuous
    have hv₂ := continuous_L2 ho (grad_smooth hs).continuous
    have h₁ := integral_young hgrad hv₂ s
    have h₂ := integral_young hl2 hv₁ (-s)
    have hq := hu.2.1.2 v hv
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h₂
    simp_rw [show ∀ x, v x * u x = u x * v x from fun _ => mul_comm _ _] at h₂
    unfold A stiffness l2 at *
    linarith only [h₁, h₂, hd, hq, hnorm, congrArg (s * ·) hq, congrArg (s * ·) hnorm,
      congrArg (s^2 * ·) hnorm]
  rw [hnorm]
  change A = 1
  have hp : 0 < A+1 := by linarith
  have hh := hb ((A-1)/(A+1))
  field_simp at hh
  nlinarith [sq_nonneg (A-1)]

end Multiplicity
