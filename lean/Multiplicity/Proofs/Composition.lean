-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Specify the interior-smooth representatives in the statement of the fixed-map estimate.
module
public import Multiplicity.Proofs.Calculus

@[expose] public noncomputable section
namespace Multiplicity
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace Composition
variable {d : ℕ} {O : Set (Space d)} {e : Space d ≃ₜ Space d} {u v : Scalar d}

theorem transport {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    (ho : Domain O) (he : ContDiff ℝ ∞ e) {f g : Space d → E}
    (hf : MemLp f 2 (volume.restrict O)) (hg : ContinuousOn g (e '' O))
    (C : ℝ) (hC : ∀ x ∈ O, |(fderiv ℝ e x).det| * ‖g (e x)‖ ^ 2 ≤ C * ‖f x‖ ^ 2) :
    MemLp g 2 (volume.restrict (e '' O)) ∧
    (∫ y in e '' O, ‖g y‖ ^ 2) ≤ C * (∫ x in O, ‖f x‖ ^ 2) := by
  have hd (x) (_ : x ∈ O) := (he.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    (s := O)
  have hdet : Continuous (fun x => |(fderiv ℝ e x).det|) :=
    (ContinuousLinearMap.continuous_det.comp (he.continuous_fderiv (by simp))).abs
  have hc : ContinuousOn (fun x => |(fderiv ℝ e x).det| • ‖g (e x)‖ ^ 2) O :=
    hdet.continuousOn.smul ((hg.comp e.continuous.continuousOn (mapsTo_image e O)).norm.pow 2)
  have hint := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).const_mul C
  have hi : IntegrableOn (fun x => |(fderiv ℝ e x).det| • ‖g (e x)‖ ^ 2) O := by
    refine hint.mono' (hc.aestronglyMeasurable ho.1.measurableSet) ?_
    filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    rw [Real.norm_eq_abs,smul_eq_mul,abs_of_nonneg (by positivity)]
    exact hC x hx
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      (hg.aestronglyMeasurable (e.isOpenMap O ho.1).measurableSet)).mpr
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ho.1.measurableSet
      hd e.injective.injOn (fun y => ‖g y‖ ^ 2)).mpr hi
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.1.measurableSet hd e.injective.injOn,
      ← integral_const_mul]
  refine integral_mono_ae hi hint ?_
  filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
  exact hC x hx

theorem grad_comp (ho : Domain O) (he' : ContDiff ℝ ∞ e.symm)
    (hu : ContDiffOn ℝ ∞ u O) {x : Space d} (hx : x ∈ O) :
    grad (u ∘ e.symm) (e x) =
      ContinuousLinearMap.adjoint (fderiv ℝ e.symm (e x)) (grad u x) := by
  have hs : DifferentiableAt ℝ u (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact (hu.contDiffAt (ho.1.mem_nhds hx)).differentiableAt (by simp)
  have hh := (hs.hasFDerivAt.comp _ (he'.differentiable (by simp) (e x)).hasFDerivAt).fderiv
  rw [e.symm_apply_apply] at hh
  apply ext_inner_right ℝ
  intro z
  rw [← grad_apply,hh,ContinuousLinearMap.comp_apply,grad_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem grad_cont (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) :
    ContinuousOn (grad u) O :=
  (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp_continuousOn
    (hu.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn

theorem comp_smooth (he' : ContDiff ℝ ∞ e.symm) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (u ∘ e.symm) (e '' O) :=
  hu.comp he'.contDiffOn (by rintro _ ⟨x,hx,rfl⟩; simpa using hx)

theorem trial_map (he' : ContDiff ℝ ∞ e.symm) (hv : v ∈ trials O) :
    v ∘ e.symm ∈ trials (e '' O) := by
  refine ⟨hv.1.comp he', hv.2.1.comp_homeomorph e.symm, ?_⟩
  intro y hy
  exact ⟨e.symm y, hv.2.2 (e.symm.continuous.closure_preimage_subset (Function.support v) hy),
    e.apply_symm_apply y⟩

theorem control (ho : Domain O) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (M : ℝ) (hM : 1 ≤ M) (hj : ∀ x ∈ O, |(fderiv ℝ e x).det| ≤ M)
    (hl : ∀ x ∈ O, ‖fderiv ℝ e.symm (e x)‖ ≤ M)
    (hu : InteriorH1 O u) (hv : InteriorH1 O v) :
    MemLp (u ∘ e.symm - v ∘ e.symm) 2 (volume.restrict (e '' O)) ∧
    MemLp (grad (u ∘ e.symm) - grad (v ∘ e.symm)) 2 (volume.restrict (e '' O)) ∧
    appError (e '' O) (u ∘ e.symm) (v ∘ e.symm) ≤ M^3 * appError O u v := by
  have h0 : 0 < M := lt_of_lt_of_le one_pos hM
  have hb (x) (hx : x ∈ O) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ M * b) :
      |(fderiv ℝ e x).det| * a^2 ≤ M^3 * b^2 := by
    calc
      _ ≤ M * (M*b)^2 := mul_le_mul (hj x hx) (pow_le_pow_left₀ ha hab 2)
          (sq_nonneg _) h0.le
      _ = _ := by ring
  have us := comp_smooth he' hu.1
  have vs := comp_smooth he' hv.1
  obtain ⟨ha,ha'⟩ := transport ho he (hu.2.1.sub hv.2.1)
    (us.continuousOn.sub vs.continuousOn) (M^3) (fun x hx => by
      apply hb x hx _ _ (norm_nonneg _)
      simp only [Pi.sub_apply,Function.comp_apply,e.symm_apply_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) hM)
  have op := e.isOpenMap O ho.1
  obtain ⟨hb,hb'⟩ := transport ho he (hu.2.2.sub hv.2.2)
    ((grad_cont op us).sub (grad_cont op vs)) (M^3) (fun x hx => by
      apply hb x hx _ _ (norm_nonneg _)
      simp only [Pi.sub_apply, grad_comp ho he' hu.1 hx, grad_comp ho he' hv.1 hx, ← map_sub]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hl x hx) (norm_nonneg _)))
  refine ⟨ha,hb,?_⟩
  unfold appError
  rw [mul_add]
  simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using add_le_add ha' hb'

theorem interior_trial (ho : Domain O) (hv : v ∈ trials O) : InteriorH1 O v := by
  refine ⟨hv.1.contDiffOn, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq
      hv.1.continuous.aestronglyMeasurable).mpr (volume_integrable ho (hv.1.continuous.pow 2))
  · have hc := (grad_smooth hv.1).continuous
    exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      (volume_integrable ho (hc.norm.pow 2))

end Composition

/-- A smooth ambient diffeomorphism transports interior-smooth members of the
H¹ closure of the test functions on each bounded nonempty open set. -/
theorem dirichletComposition (d : ℕ) : DirichletComposition d := by
  intro O e ho he he' u hu
  have hc := ho.2.1.isCompact_closure
  have hjc : Continuous (fun x => (fderiv ℝ e x).det) :=
    ContinuousLinearMap.continuous_det.comp (he.continuous_fderiv (by simp))
  obtain ⟨J,hJ⟩ := hc.exists_bound_of_continuousOn hjc.continuousOn
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn
    (((he'.continuous_fderiv (by simp)).comp e.continuous).continuousOn)
  let M := max 1 (max J L)
  have hM : 1 ≤ M := le_max_left _ _
  have hj (x) (hx : x ∈ O) : |(fderiv ℝ e x).det| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hJ x (subset_closure hx)).trans ((le_max_left J L).trans (le_max_right 1 _))
  have hl (x) (hx : x ∈ O) : ‖fderiv ℝ e.symm (e x)‖ ≤ M :=
    (hL x (subset_closure hx)).trans ((le_max_right J L).trans (le_max_right 1 _))
  have hz := Composition.control ho he he' M hM hj hl hu.1
    (Composition.interior_trial ho (trials O).zero_mem)
  have zero : (0 : Scalar d) ∘ e.symm = 0 := rfl
  have gradzero : grad (0 : Scalar d) = 0 := by
    ext x
    simp [grad,gradient]
  rw [zero,gradzero,sub_zero,sub_zero] at hz
  refine ⟨⟨Composition.comp_smooth he' hu.1.1,hz.1,hz.2.1⟩,?_⟩
  intro ε hε
  have hm : 0 < M^3 := pow_pos (lt_of_lt_of_le one_pos hM) _
  obtain ⟨v,hv,herr⟩ := hu.2 (ε / M^3) (div_pos hε hm)
  refine ⟨_,Composition.trial_map he' hv,?_⟩
  apply lt_of_le_of_lt (Composition.control ho he he' M hM hj hl hu.1
    (Composition.interior_trial ho hv)).2.2
  rw [mul_comm]
  exact (lt_div_iff₀ hm).mp herr

end Multiplicity
