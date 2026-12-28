-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Differentiate the stress flux pointwise and compute its normal component on a smooth boundary.
module
public import Multiplicity.Proofs.BoundaryCalculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d} {Y Z : Field d}

def sigma (c : ℝ) (u : Scalar d) (x : Space d) :=
  ⟪grad u x,grad u x⟫_ℝ - u x * u x + c

def workTerm (u : Scalar d) (Y : Field d) (x : Space d) :=
  (-2:ℝ) * ⟪Y x,grad u x⟫_ℝ

def tensorField (c : ℝ) (u : Scalar d) (Y : Field d) (x : Space d) :=
  sigma c u x • Y x + workTerm u Y x • grad u x

theorem sigma_smooth (c : ℝ) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (sigma c u) :=
  (((grad_smooth hu).inner ℝ (grad_smooth hu)).sub (hu.mul hu)).add contDiff_const

theorem work_smooth (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (workTerm u Y) := contDiff_const.mul (hY.inner ℝ (grad_smooth hu))

theorem tensor_smooth (c : ℝ) (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (tensorField c u Y) :=
  ((sigma_smooth c hu).smul hY).add ((work_smooth hu hY).smul (grad_smooth hu))

theorem sigma_deriv (c : ℝ) (hu : ContDiff ℝ ∞ u) (x v : Space d) :
    ⟪grad (sigma c u) x, v⟫_ℝ =
    2*⟪grad u x, fderiv ℝ (grad u) x v⟫_ℝ - 2*u x*⟪grad u x,v⟫_ℝ := by
  have h₁ := ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  have h₂ := (hu.differentiable (by simp) x).hasFDerivAt
  have h : fderiv ℝ (sigma c u) x = _ :=
    (((h₁.inner ℝ h₁).sub (h₂.mul h₂)).add_const c).fderiv
  rw [← grad_apply, h]
  simp [fderivInnerCLM_apply, real_inner_comm (grad u x) _, grad_apply]
  ring

theorem work_deriv (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y) (x v : Space d) :
    ⟪grad (workTerm u Y) x, v⟫_ℝ =
    -2 * (⟪grad u x, fderiv ℝ Y x v⟫_ℝ + ⟪Y x, fderiv ℝ (grad u) x v⟫_ℝ) := by
  have hg := ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  have h : fderiv ℝ (workTerm u Y) x = _ :=
    ((((hY.differentiable (by simp) x).hasFDerivAt.inner ℝ hg).const_smul (-2:ℝ))).fderiv
  rw [← grad_apply, h]
  simp [fderivInnerCLM_apply, real_inner_comm (grad u x) _]
  ring

theorem tensor_div (c : ℝ) (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y)
    (he : ClassicalEquation O u 1) (x : Space d) (hx : x ∈ O) :
    divField (tensorField c u Y) x = sigma c u x * divField Y x -
      2 * ⟪grad u x, fderiv ℝ Y x (grad u x)⟫_ℝ := by
  have hsym : ⟪grad u x, fderiv ℝ (grad u) x (Y x)⟫_ℝ =
      ⟪Y x, fderiv ℝ (grad u) x (grad u x)⟫_ℝ := by
    rw [hessian_eq hu, hessian_eq hu]
    exact hu.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hl : divField (grad u) x = -1 * u x := he x hx
  unfold tensorField
  rw [div_sum (Y := fun z => sigma c u z • Y z) (Z := fun z => workTerm u Y z • grad u z)
      ((sigma_smooth c hu).smul hY) ((work_smooth hu hY).smul (grad_smooth hu)),
    div_product (sigma_smooth c hu) hY, div_product (work_smooth hu hY) (grad_smooth hu),
    sigma_deriv c hu, work_deriv hu hY, hsym, hl, workTerm, real_inner_comm (grad u x) (Y x)]
  ring

theorem tensor_flux (hu : Surface.smoothEigen O 1 u) (hc : ClassicalData S u 1)
    (c : ℝ) (Y : Field d) (x : Space d) (hx : x ∈ frontier O) :
    ⟪S.N x, tensorField c u Y x⟫_ℝ = (c - (S.normal u x)^2) * ⟪S.N x,Y x⟫_ℝ := by
  unfold tensorField sigma workTerm
  rw [hc.normal x hx, hu.2.2 x hx]
  simp only [inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, S.unit x hx, mul_one, sq_abs,
    real_inner_comm (S.N x) (Y x)]
  ring

end Multiplicity
