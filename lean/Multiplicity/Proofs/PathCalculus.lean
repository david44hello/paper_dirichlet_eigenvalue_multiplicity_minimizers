-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Differentiate a physical path along material rays, commuting time and space differentiation.
module
public import Multiplicity.Defs.Path

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d : ℕ} {F H : Path d}

theorem smooth_slice (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContDiff ℝ ∞ (slice F t) := hF.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_initial (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (atZero F) :=
  smooth_slice hF 0

theorem smooth_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Cylinder d → E} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (timeD A) :=
  (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem slice_differential (hF : ContDiff ℝ ∞ F) (t : ℝ) (x v : Space d) :
    fderiv ℝ (slice F t) x v = fderiv ℝ F (t,x) (0,v) := by
  have h := ((hF.differentiable (by simp) (t,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have hh : fderiv ℝ (slice F t) x = _ := h.fderiv
  rw [hh]
  rfl

theorem time_commute (hF : ContDiff ℝ ∞ F) (p v : Cylinder d) :
    fderiv ℝ (timeD F) p v = fderiv ℝ (fderiv ℝ F) p (timeUnit d) v := by
  have hh := (((hF.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) p).hasFDerivAt.clm_apply (hasFDerivAt_const (timeUnit d) p))
  unfold timeD
  rw [hh.fderiv]
  simpa using (hF.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) v (timeUnit d)

theorem spatial_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (spaceGrad F) := by
  let D := fun p : Cylinder d =>
    (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))
  have he : spaceGrad F = fun p =>
      (InnerProductSpace.toDual ℝ (Space d)).symm (D p) := by
    ext p : 1
    apply ext_inner_right ℝ
    intro v
    rw [spaceGrad, ← grad_apply, slice_differential hF]
    simp [D, ← InnerProductSpace.toDual_apply_apply]
  rw [he]
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.contDiff.comp
    ((hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem time_space (hF : ContDiff ℝ ∞ F) : timeD (spaceGrad F) = spaceGrad (timeD F) := by
  ext p : 1
  apply ext_inner_right ℝ
  intro v
  let L := innerSL ℝ v
  have h₁ := L.hasFDerivAt.comp p
    (((spatial_smooth hF).differentiable (by simp) p).hasFDerivAt)
  have h₂ := ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0,v) : Cylinder d) p)
  have he : L ∘ spaceGrad F = (fun q => fderiv ℝ F q (0,v)) := by
    ext q
    change ⟪v,grad (slice F q.1) q.2⟫_ℝ = _
    rw [real_inner_comm, ← grad_apply, slice_differential hF]
  have hd := h₁.fderiv
  rw [he, h₂.fderiv] at hd
  rw [spaceGrad, ← grad_apply, slice_differential (smooth_time hF), time_commute hF]
  rw [real_inner_comm]
  have h := congrArg (fun f : Cylinder d →L[ℝ] ℝ => f (timeUnit d)) hd.symm
  change L (fderiv ℝ (spaceGrad F) p (timeUnit d)) = _
  simpa using h

theorem diff_inner {A B : Cylinder d → Space d} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (p : Cylinder d) :
    timeD (fun q => ⟪A q,B q⟫_ℝ) p = ⟪timeD A p, B p⟫_ℝ + ⟪A p,timeD B p⟫_ℝ := by
  unfold timeD
  rw [(((hA.differentiable (by simp) p).hasFDerivAt).inner ℝ
    ((hB.differentiable (by simp) p).hasFDerivAt)).fderiv]
  simp [fderivInnerCLM_apply, add_comm]

theorem density_smooth (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (jetDensity F H) :=
  ((spatial_smooth hF).inner ℝ (spatial_smooth hH)).sub (hF.mul hH)

theorem density_deriv (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) :
    timeD (jetDensity F H) = jetDensity (timeD F) H + jetDensity F (timeD H) := by
  ext p
  have h := ((spatial_smooth hF).inner ℝ (spatial_smooth hH)).differentiable (by simp) p
  have h' := (hF.mul hH).differentiable (by simp) p
  have hd : timeD (jetDensity F H) p = timeD (jetEnergy F H) p - timeD (F*H) p :=
    congrArg (fun D : Cylinder d →L[ℝ] ℝ => D (timeUnit d)) (h.hasFDerivAt.sub h'.hasFDerivAt).fderiv
  rw [hd]
  unfold jetEnergy
  rw [diff_inner (spatial_smooth hF) (spatial_smooth hH), time_space hF, time_space hH]
  simp only [Pi.add_apply, jetDensity, jetEnergy, timeD,
    ((hF.differentiable (by simp) p).hasFDerivAt.mul
     (hH.differentiable (by simp) p).hasFDerivAt).fderiv]
  simp
  ring

end Multiplicity
