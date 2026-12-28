-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Calculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u : Scalar d} {Y : Field d}

def partialD (e : Space d) (u : Scalar d) (x : Space d) := ⟪e,grad u x⟫_ℝ

def axis (p e : Space d) (x : Space d) := ⟪e,x-p⟫_ℝ

theorem axis_smooth (p e : Space d) : ContDiff ℝ ∞ (axis p e) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

theorem axis_grad (p e : Space d) : grad (axis p e) = fun _ => e := by
  ext x : 1
  apply ext_inner_right ℝ
  intro a
  have h := (innerSL ℝ e).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
  rw [← grad_apply]
  exact congrArg (fun f : Space d →L[ℝ] ℝ => f a) h.fderiv

theorem partial_smooth (e : Space d) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (partialD e u) := contDiff_const.inner ℝ (grad_smooth hu)

theorem partial_eq (e : Space d) (u : Scalar d) :
    partialD e u = fun x => fderiv ℝ u x e := by
  ext x
  simp [partialD, grad]

theorem hessian_eq (hu : ContDiff ℝ ∞ u) (x e a : Space d) :
    ⟪e, fderiv ℝ (grad u) x a⟫_ℝ = fderiv ℝ (fderiv ℝ u) x a e := by
  have h₁ := (innerSL ℝ e).hasFDerivAt.comp x
    (((grad_smooth hu).differentiable (by simp) x).hasFDerivAt)
  have h₂ := (((hu.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const e x))
  have hlin : fderiv ℝ (partialD e u) x = _ := h₁.fderiv
  rw [partial_eq, h₂.fderiv] at hlin
  have h := congrArg (fun f : Space d →L[ℝ] ℝ => f a) hlin.symm
  simpa using h

theorem partial_grad (e : Space d) (hu : ContDiff ℝ ∞ u) :
    grad (partialD e u) = fun x => fderiv ℝ (grad u) x e := by
  ext x : 1
  apply ext_inner_right ℝ
  intro a
  rw [← grad_apply, real_inner_comm a _, hessian_eq hu x a e]
  have h := (innerSL ℝ e).hasFDerivAt.comp x
    (((grad_smooth hu).differentiable (by simp) x).hasFDerivAt)
  have hlin : fderiv ℝ (partialD e u) x = _ := h.fderiv
  rw [hlin]
  change ⟪e, fderiv ℝ (grad u) x a⟫_ℝ = _
  rw [hessian_eq hu]
  exact (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a e

def traceMap (d : ℕ) : (Space d →L[ℝ] Space d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => LinearMap.trace ℝ (Space d) f.toLinearMap
      map_add' := by intros; exact map_add (LinearMap.trace ℝ (Space d)) _ _
      map_smul' := by intros; exact map_smul (LinearMap.trace ℝ (Space d)) _ _ }

theorem div_deriv (e : Space d) (hY : ContDiff ℝ ∞ Y) (x : Space d) :
    divField (fun z => fderiv ℝ Y z e) x = fderiv ℝ (divField Y) x e := by
  have hd := ((hY.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hlin : fderiv ℝ (divField Y) x = _ := ((traceMap d).hasFDerivAt.comp x hd).fderiv
  rw [hlin]
  change traceMap d _ = traceMap d _
  apply congrArg (traceMap d)
  ext a : 1
  rw [(hd.clm_apply (hasFDerivAt_const e x)).fderiv]
  simpa using (hY.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) a e

theorem Lap_partial (e : Space d) (hu : ContDiff ℝ ∞ u) (x : Space d) :
    Lap (partialD e u) x = fderiv ℝ (Lap u) x e := by
  unfold Lap
  rw [partial_grad e hu, div_deriv e (grad_smooth hu)]

theorem div_sum {Z : Field d} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x : Space d) :
    divField (fun y => Y y + Z y) x = divField Y x + divField Z x := by
  have h := ((hY.differentiable (by simp) x).hasFDerivAt.add
    (hZ.differentiable (by simp) x).hasFDerivAt).fderiv
  change traceMap d (fderiv ℝ (Y+Z) x) = _
  rw [h, map_add]
  rfl

theorem Lap_mul {v : Scalar d} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Space d) :
    Lap (fun y => u y * v y) x =
      u x * Lap v x + v x * Lap u x + 2 * ⟪grad u x,grad v x⟫_ℝ := by
  unfold Lap
  rw [funext (grad_product hu hv), div_sum (Y := fun y => u y • grad v y) (Z := fun y => v y • grad u y)
      (hu.smul (grad_smooth hv)) (hv.smul (grad_smooth hu)),
    div_product hu (grad_smooth hv), div_product hv (grad_smooth hu),
    real_inner_comm (grad v x) (grad u x)]
  ring

theorem Lap_axis (p e x : Space d) : Lap (axis p e) x = 0 := by
  simp [Lap, divField, axis_grad]

end Multiplicity
