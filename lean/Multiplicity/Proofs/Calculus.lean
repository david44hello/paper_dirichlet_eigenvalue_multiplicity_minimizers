-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute divergence of products and Green's identity for smooth functions on a bounded domain.
module
public import Multiplicity.Defs.Geometry
public import Multiplicity.Proofs.Boundary

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {S : Surface O}

/-- Smooth ambient representatives permit all boundary integrals below. -/
theorem smooth_field (v : SmoothField d) : ContDiff ℝ ∞ v.val := v.property

theorem grad_smooth {u : Scalar d} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grad u) := by
  let L := (InnerProductSpace.toDual ℝ (Space d)).symm
  exact L.toContinuousLinearEquiv.contDiff.comp (hu.fderiv_right (by simp))

theorem grad_apply (u : Scalar d) (x a : Space d) :
    fderiv ℝ u x a = ⟪grad u x,a⟫_ℝ := by simp [grad]

theorem volume_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ho : Domain O) {f : Space d → E} (hf : Continuous f) :
    IntegrableOn f O volume :=
  (hf.continuousOn.integrableOn_compact ho.2.1.isCompact_closure).mono_set subset_closure

theorem div_product {f : Scalar d} {Y : Field d} (hf : ContDiff ℝ ∞ f)
    (hY : ContDiff ℝ ∞ Y) (x : Space d) :
    divField (fun y => f y • Y y) x = f x * divField Y x + ⟪grad f x,Y x⟫_ℝ := by
  have hh := ((hf.differentiable (by simp) x).hasFDerivAt.smul
     (hY.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold divField
  change LinearMap.trace ℝ (Space d) (fderiv ℝ (f • Y) x).toLinearMap = _
  rw [hh]
  change LinearMap.trace ℝ (Space d) (f x • (fderiv ℝ Y x).toLinearMap +
    (fderiv ℝ f x).toLinearMap.smulRight (Y x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, ← grad_apply]
  rfl

theorem grad_product {f g : Scalar d} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Space d) : grad (fun y => f y * g y) x = f x • grad g x + g x • grad f x := by
  apply ext_inner_right ℝ
  intro v
  rw [← grad_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← grad_apply,
    ← grad_apply]
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.mul
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  change (fderiv ℝ (f*g) x) v = _
  rw [h]
  simp

theorem div_continuous {Y : Field d} (hY : ContDiff ℝ ∞ Y) : Continuous (divField Y) := by
  let L : (Space d →L[ℝ] Space d) →ₗ[ℝ] ℝ :=
    { toFun := fun f => LinearMap.trace ℝ (Space d) f.toLinearMap
      map_add' := by intros; exact map_add (LinearMap.trace ℝ (Space d)) _ _
      map_smul' := by intros; exact map_smul (LinearMap.trace ℝ (Space d)) _ _ }
  exact L.continuous_of_finiteDimensional.comp (hY.fderiv_right (m := ∞) (by simp)).continuous

theorem Surface.H_continuous (S : Surface O) : Continuous S.H := by
  exact (div_continuous S.smooth).sub (S.smooth.continuous.inner
    ((S.smooth.fderiv_right (m := ∞) (by simp)).continuous.clm_apply S.smooth.continuous))

theorem green_base (ho : Domain O) (S : Surface O) {u v : Scalar d}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    stiffness O u v + (∫ x in O, v x * divField (grad u) x) =
      ∫ x, v x * S.normal u x ∂S.area := by
  have h := S.gauss _ (hv.smul (grad_smooth hu))
  have h₁ : IntegrableOn (fun x => v x * divField (grad u) x) O volume :=
    volume_integrable ho (hv.continuous.mul (div_continuous (grad_smooth hu)))
  have h₂ : IntegrableOn (fun x => ⟪grad v x,grad u x⟫_ℝ) O volume :=
    volume_integrable ho (f := fun x => ⟪grad v x,grad u x⟫_ℝ)
      ((grad_smooth hv).continuous.inner (grad_smooth hu).continuous)
  change (∫ x in O, divField (fun y => v y • grad u y) x) =
    ∫ x, ⟪S.N x, v x • grad u x⟫_ℝ ∂S.area at h
  simp only [div_product hv (grad_smooth hu), real_inner_smul_right] at h
  rw [integral_add h₁ h₂, add_comm] at h
  unfold stiffness Surface.normal
  simpa only [real_inner_comm (grad v _) (grad u _)] using h

theorem Geometry.green (G : Geometry S) (ho : Domain O) (u v : SmoothField d) :
    G.F.R u v = (∫ x in O, (-divField (grad u.val) x - u.val x) * v.val x) +
      ∫ x, (S.normal u.val x + S.H x * u.val x) * v.val x ∂S.area := by
  have hu := smooth_field u
  have hv := smooth_field v
  have h₁ : IntegrableOn (fun x => -divField (grad u.val) x * v.val x) O volume :=
    volume_integrable ho ((div_continuous (grad_smooth hu)).neg.mul hv.continuous)
  have h₂ : IntegrableOn (fun x => u.val x * v.val x) O volume :=
    volume_integrable ho (hu.continuous.mul hv.continuous)
  have h₃ : Integrable (fun x => S.normal u.val x * v.val x) S.area :=
    S.integrable ho ((S.normal_smooth hu).continuous.mul hv.continuous)
  have h₄ : Integrable (fun x => S.H x * u.val x * v.val x) S.area :=
    S.integrable ho ((S.H_continuous.mul hu.continuous).mul hv.continuous)
  simp only [sub_mul, add_mul]
  rw [integral_sub h₁ h₂, integral_add h₃ h₄, G.form]
  have h := green_base ho S hu hv
  simp only [neg_mul, integral_neg, mul_comm (divField (grad u.val) _) (v.val _),
    mul_comm (S.normal u.val _) (v.val _)]
  unfold l2 Surface.boundaryTerm
  linarith only [h]

end Multiplicity
