-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Estimate the stress in terms of uniform derivative error and integrable squared norms.
module
public import Multiplicity.Proofs.First
public import Multiplicity.Proofs.TestSelf
public import Multiplicity.Proofs.Jet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {f : Scalar d} {v Y : Field d}

def paired (f : Scalar d) (v : Field d) (c : ℝ) (x : Space d) :
    (Space d →L[ℝ] Space d) →ₗ[ℝ] ℝ where
  toFun A := (⟪v x,v x⟫_ℝ - f x*f x + c) * traceMap d A - 2 * ⟪v x,A (v x)⟫_ℝ
  map_add' A B := by simp [inner_add_right]; ring
  map_smul' a A := by simp [real_inner_smul_right]; ring

def weightBound (f : Scalar d) (v : Field d) (c : ℝ) (x : Space d) : ℝ :=
  |⟪v x,v x⟫_ℝ - f x*f x + c| * ‖traceMap d‖ + 2 * ‖v x‖^2

theorem weight_integrable (ho : Domain O) (hf : MemLp f 2 (volume.restrict O))
    (hv : MemLp v 2 (volume.restrict O)) (c : ℝ) :
    IntegrableOn (weightBound f v c) O volume := by
  have h1 := integrable_ip hv hv
  have h2 := hf.integrable_mul hf
  have h3 : IntegrableOn (fun _ => c) O volume := integrableOn_const (C := c) ho.2.1.measure_lt_top.ne
  exact ((((h1.sub h2).add h3).abs).mul_const _).add
    (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul 2)

theorem pair_estimate (f : Scalar d) (v : Field d) (c : ℝ) (x : Space d)
    (A : Space d →L[ℝ] Space d) :
    ‖paired f v c x A‖ ≤ weightBound f v c x * ‖A‖ := by
  refine (norm_sub_le _ _).trans ?_
  unfold weightBound
  conv_rhs => rw [add_mul]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply add_le_add
  · rw [mul_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((traceMap d).le_opNorm A) (abs_nonneg _)
  · have h := (norm_inner_le_norm (𝕜 := ℝ) (v x) (A (v x))).trans
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    linarith only [h]

theorem mul_div_integrable {g : Scalar d} (ho : Domain O) (hg : IntegrableOn g O volume)
    (hY : ContDiff ℝ ∞ Y) : IntegrableOn (fun x => g x * divField Y x) O volume :=
  hg.mul_continuousOn_of_subset (div_continuous hY).continuousOn ho.1.measurableSet
    ho.2.1.isCompact_closure subset_closure

theorem matrix_integrable (ho : Domain O) (hv : MemLp v 2 (volume.restrict O))
    (hY : ContDiff ℝ ∞ Y) :
    IntegrableOn (fun x => ⟪v x,fderiv ℝ Y x (v x)⟫_ℝ) O volume := by
  have hA := (hY.fderiv_right (m := ∞) (by simp)).continuous
  obtain ⟨C,hC⟩ := ho.2.1.isCompact_closure.exists_bound_of_continuousOn hA.continuousOn
  have h2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hm := hv.aestronglyMeasurable
  apply (h2.mul_const C).mono'
  · have hcont : Continuous (fun z : (Space d →L[ℝ] Space d) × Space d => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hm.inner (hcont.comp_aestronglyMeasurable (hA.aestronglyMeasurable.prodMk hm))
  filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
  have h := (norm_inner_le_norm (𝕜 := ℝ) (v x) (fderiv ℝ Y x (v x))).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ Y x).le_opNorm _) (norm_nonneg _))
  linarith only [h, mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (sq_nonneg ‖v x‖)]

theorem pairing_formula (ho : Domain O) (hf : MemLp f 2 (volume.restrict O))
    (hv : MemLp v 2 (volume.restrict O)) (c : ℝ) (hY : ContDiff ℝ ∞ Y) :
    IntegrableOn (fun x => paired f v c x (fderiv ℝ Y x)) O volume ∧
    (∫ x in O, paired f v c x (fderiv ℝ Y x)) = pairing O f v c Y := by
  have h1 := mul_div_integrable ho (integrable_ip hv hv) hY
  have h2 := mul_div_integrable (g := fun x => f x * f x) ho (hf.integrable_mul hf) hY
  have h3 : IntegrableOn (fun x => c * divField Y x) O volume :=
    (volume_integrable ho (div_continuous hY)).const_mul _
  have h4 : IntegrableOn (fun x => 2 * ⟪v x, fderiv ℝ Y x (v x)⟫_ℝ) O volume :=
    (matrix_integrable ho hv hY).const_mul _
  have hfun : (fun x => paired f v c x (fderiv ℝ Y x)) = fun x =>
      ⟪v x,v x⟫_ℝ * divField Y x - (f x*f x) * divField Y x + c * divField Y x -
      2 * ⟪v x, fderiv ℝ Y x (v x)⟫_ℝ := by
    ext x
    change (_ - _ + _) * divField Y x - _ = _
    ring
  rw [hfun]
  have h12 : IntegrableOn (fun x => ⟪v x,v x⟫_ℝ * divField Y x -
    f x*f x * divField Y x) O volume := h1.sub h2
  have h123 : IntegrableOn (fun x => ⟪v x,v x⟫_ℝ * divField Y x -
    f x*f x * divField Y x + c * divField Y x) O volume := h12.add h3
  refine ⟨h123.sub h4, ?_⟩
  rw [integral_sub h123 h4, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul]
  rfl

end Multiplicity
