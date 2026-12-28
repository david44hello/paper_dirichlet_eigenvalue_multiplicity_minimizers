-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Differentiate the quadratic planar fields in arbitrary dimension and evaluate their conformal derivatives.
module
public import Multiplicity.Proofs.DilationFlux
public import Multiplicity.Defs.Tests

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

def radiusHalf (p x : Space d) : ℝ := ‖x-p‖^2 / 2

def quad (p e x : Space d) := axis p e x • (x-p) - radiusHalf p x • e

def quadDeriv (p e : Space d) (u : Scalar d) (x : Space d) :=
  ⟪quad p e x, grad u x⟫_ℝ

theorem radiusHalf_smooth (p : Space d) : ContDiff ℝ ∞ (radiusHalf p) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const 2

theorem radiusHalf_grad (p : Space d) : grad (radiusHalf p) = fun x => x-p := by
  let f := fun x : Space d => x-p
  have he : radiusHalf p = fun x => (1/2:ℝ) * ⟪f x,f x⟫_ℝ := by
    ext x
    rw [real_inner_self_eq_norm_sq]
    unfold radiusHalf f
    ring
  rw [he]
  ext x : 1
  apply ext_inner_right ℝ
  intro v
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have hh := ((hd.inner ℝ hd).const_smul (1/2:ℝ)).fderiv
  rw [← grad_apply]
  change fderiv ℝ ((1/2:ℝ) • (fun y => ⟪f y,f y⟫_ℝ)) x v = _
  rw [hh]
  simp [fderivInnerCLM_apply, f, real_inner_comm (x-p) v]
  ring

theorem div_position (p x : Space d) : divField (fun y => y-p) x = d := by
  have hd : HasFDerivAt (fun y => y-p) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  rw [divField, hd.fderiv]
  change LinearMap.trace ℝ (Space d) (LinearMap.id) = _
  simp [Space]

theorem radiusHalf_lap (p x : Space d) : Lap (radiusHalf p) x = d := by
  rw [Lap, radiusHalf_grad, div_position]

theorem quad_smooth (p e : Space d) : ContDiff ℝ ∞ (quad p e) :=
  ((axis_smooth p e).smul (contDiff_id.sub contDiff_const)).sub
    ((radiusHalf_smooth p).smul contDiff_const)

theorem quad_differential (p e x v : Space d) :
    fderiv ℝ (quad p e) x v = axis p e x • v + ⟪e,v⟫_ℝ • (x-p) - ⟪x-p,v⟫_ℝ • e := by
  have hd : HasFDerivAt (fun y => y-p) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have h := ((((axis_smooth p e).differentiable (by simp) x).hasFDerivAt.smul hd).sub
    (((radiusHalf_smooth p).differentiable (by simp) x).hasFDerivAt.smul_const e))
  have hq : fderiv ℝ (quad p e) x = _ := h.fderiv
  rw [hq]
  change axis p e x • v + fderiv ℝ (axis p e) x v • (x-p) -
    fderiv ℝ (radiusHalf p) x v • e = _
  rw [grad_apply, grad_apply, axis_grad, radiusHalf_grad]

theorem quad_diagonal (p e x v : Space d) :
    ⟪v,fderiv ℝ (quad p e) x v⟫_ℝ = axis p e x * ⟪v,v⟫_ℝ := by
  rw [quad_differential, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm v e, real_inner_comm v (x-p)]
  ring

theorem quad_div (p e x : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    divField (quad p e) x = d * axis p e x := by
  rw [divField, LinearMap.trace_eq_sum_inner _ E]
  simp [quad_diagonal, E.orthonormal.norm_eq_one]

theorem quad_repr (p e : Space d) (u : Scalar d) :
    quadDeriv p e u =
      fun x => axis p e x * radialD p u x - radiusHalf p x * partialD e u x := by
  ext x
  unfold quadDeriv quad radialD partialD
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]

theorem quad_lap (hd : d = 2) (p e : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d))
    (ho : Domain O) (hu : ContDiff ℝ ∞ u) (he : ClassicalEquation O u 1)
    (x : Space d) (hx : x ∈ O) :
    -Lap (quadDeriv p e u) x - quadDeriv p e u x = 2 * (axis p e x * u x) := by
  rw [quad_repr, Lap_sub (u := fun y => axis p e y * radialD p u y)
      (v := fun y => radiusHalf p y * partialD e u y)
      ((axis_smooth p e).mul (radial_smooth p hu))
      ((radiusHalf_smooth p).mul (partial_smooth e hu)),
    Lap_mul (axis_smooth p e) (radial_smooth p hu),
    Lap_mul (radiusHalf_smooth p) (partial_smooth e hu),
    Lap_axis, axis_grad, radiusHalf_lap, radiusHalf_grad, radial_forcing p E ho hu he x hx,
    derivative_eq ho hu he e x hx, partial_grad e hu, real_inner_comm (grad (radialD p u) x) e,
    ← grad_apply, radial_derivative p hu, show (d:ℝ) = 2 by exact_mod_cast hd]
  unfold partialD
  ring

end Multiplicity
