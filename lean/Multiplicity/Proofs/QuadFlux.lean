-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the conformal flux and convert the sum of the two test fields into one radial field.
module
public import Multiplicity.Proofs.Quadratic

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem quadDeriv_smooth (p e : Space d) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (quadDeriv p e u) := (quad_smooth p e).inner ℝ (grad_smooth hu)

theorem quadDeriv_flux (p e : Space d) (hu : ContDiff ℝ ∞ u)
    (hc : ClassicalData S u 1) (hp : S.PressureLaw u) (x : Space d) (hx : x ∈ frontier O) :
    S.normal (quadDeriv p e u) x + S.H x * quadDeriv p e u x = S.normal u x * axis p e x := by
  have h := ((quad_smooth p e).differentiable (by simp) x).hasFDerivAt.inner ℝ
    ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  rw [S.normal_eq (quadDeriv p e u)]
  unfold quadDeriv
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [hessian_normal hu hc hp x hx, hc.normal _ hx]
  simp only [real_inner_smul_right]
  rw [real_inner_comm (S.N x) (fderiv ℝ (quad p e) x (S.N x)), quad_diagonal,
    real_inner_self_eq_norm_sq, S.unit x hx]
  ring

/-- The pointwise vector identity used in both the bulk and the boundary integral. -/
theorem sum_quad (E : OrthonormalBasis (Fin d) ℝ (Space d)) (p x v : Space d) :
    ∑ i, axis p (E i) x * ⟪quad p (E i) x,v⟫_ℝ = radiusHalf p x * ⟪x-p,v⟫_ℝ := by
  have hq (e : Space d) : ⟪quad p e x,v⟫_ℝ =
      axis p e x * ⟪x-p,v⟫_ℝ - radiusHalf p x * ⟪e,v⟫_ℝ := by
    rw [quad, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  simp only [hq, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, axis p (E i) x * (axis p (E i) x * ⟪x-p,v⟫_ℝ) =
      ⟪x-p,x-p⟫_ℝ * ⟪x-p,v⟫_ℝ := by
    rw [← basis_squares E, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold axis
    ring
  have h2 : ∑ i, axis p (E i) x * (radiusHalf p x * ⟪E i,v⟫_ℝ) =
      radiusHalf p x * ⟪x-p,v⟫_ℝ := by
    conv_rhs => rw [← sum_pair E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold axis
    ring
  rw [h1,h2,real_inner_self_eq_norm_sq]
  unfold radiusHalf
  ring

def radialField (p : Space d) (x : Space d) := ‖x-p‖^2 • (x-p)

theorem radialField_smooth (p : Space d) : ContDiff ℝ ∞ (radialField p) := by
  have hh : ContDiff ℝ ∞ (fun x : Space d => x-p) := contDiff_id.sub contDiff_const
  exact ((contDiff_norm_sq ℝ).comp hh).smul hh

theorem radius_sq_grad (p : Space d) (x : Space d) :
    grad (fun y => ‖y-p‖^2) x = (2:ℝ) • (x-p) := by
  have h : (fun y => ‖y-p‖^2) = (2:ℝ) • radiusHalf p := by
    ext y
    simp [radiusHalf]
    ring
  apply ext_inner_right ℝ
  intro v
  rw [h, ← grad_apply,
    (((radiusHalf_smooth p).differentiable (by simp) x).hasFDerivAt.const_smul (2:ℝ)).fderiv]
  change (2:ℝ) * fderiv ℝ (radiusHalf p) x v = _
  rw [grad_apply, radiusHalf_grad, real_inner_smul_left]

theorem radius_sq_smooth (p : Space d) :
    ContDiff ℝ ∞ (fun y => ‖y-p‖^2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

theorem radialField_div (hd : d = 2) (p x : Space d) : divField (radialField p) x = 4*‖x-p‖^2 := by
  unfold radialField
  rw [div_product (Y := fun y => y-p) (radius_sq_smooth p) (contDiff_id.sub contDiff_const),
    div_position, radius_sq_grad, real_inner_smul_left, real_inner_self_eq_norm_sq,
    show (d:ℝ) = 2 by exact_mod_cast hd]
  ring

theorem radialField_diagonal (p x v : Space d) :
    ⟪v, fderiv ℝ (radialField p) x v⟫_ℝ =
      ‖x-p‖^2 * ‖v‖^2 + 2 * ⟪x-p,v⟫_ℝ^2 := by
  have h := (((radius_sq_smooth p).differentiable (by simp) x).hasFDerivAt.smul
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p))
  have hd : fderiv ℝ (radialField p) x = _ := h.fderiv
  rw [hd]
  change ⟪v, ‖x-p‖^2 • v + fderiv ℝ (fun y => ‖y-p‖^2) x v • (x-p)⟫_ℝ = _
  rw [grad_apply, radius_sq_grad, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v (x-p)]
  ring

end Multiplicity
