-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.ConvexMotion
public import Multiplicity.Proofs.BoundaryCalculus
public import Multiplicity.Proofs.DirichletSpan
public import Multiplicity.Proofs.Jet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace

open Set
open scoped ContDiff
variable {d : ℕ}

theorem signed_patch_hessian {f : Scalar d} (hf : ContDiff ℝ ∞ f)
    (x v : Space d) (hz : f x = 0) :
    quadraticHessian (f + f*f) x v =
      ⟪v, fderiv ℝ (grad f) x v⟫_ℝ + 2 * ⟪grad f x,v⟫_ℝ ^ 2 := by
  have hs : ContDiff ℝ ∞ (f*f) := hf.mul hf
  have hq : ContDiff ℝ ∞ (f + f*f) := hf.add hs
  have he : grad (f + f*f) = grad f + (f • grad f + f • grad f) := by
    funext y
    rw [grad_plus hf hs]
    exact congrArg (grad f y + ·) (grad_product hf hf y)
  have hd := ((grad_smooth hf).differentiable (by simp) x).hasFDerivAt
  have hp := (hf.differentiable (by simp) x).hasFDerivAt.smul hd
  unfold quadraticHessian
  rw [← hessian_eq hq, he, (hd.add (hp.add hp)).fderiv]
  let w := f x • fderiv ℝ (grad f) x v + fderiv ℝ f x v • grad f x
  change ⟪v, fderiv ℝ (grad f) x v + (w + w)⟫_ℝ = _
  simp only [w, hz, zero_smul, zero_add, inner_add_right,
    real_inner_smul_right, grad_apply]
  rw [real_inner_comm v (grad f x)]
  ring

theorem positive_chart (H : SignedDistance d) : PositiveChart d := by
  intro O S ho hs x hx hc
  obtain ⟨ht,f,hf,hb⟩ := H O S ho hs
  obtain ⟨hz,hn,hd,hl⟩ := hb x hx
  refine ⟨f + f*f,hf.add (hf.mul hf),?_,?_⟩
  · have hp : ∀ᶠ y in 𝓝 x, 0 < 1 + f y :=
      (isOpen_lt continuous_const (continuous_const.add hf.continuous)).mem_nhds
        (show (0:ℝ) < 1 + f x by simp [hz])
    filter_upwards [hl,hp] with y hy hy'
    rw [hy]
    change f y ≤ 0 ↔ f y + f y * f y ≤ 0
    rw [show f y + f y * f y = f y * (1 + f y) by ring]
    exact ⟨fun h => mul_nonpos_of_nonpos_of_nonneg h hy'.le,
      fun h => le_of_not_gt fun h' => (mul_pos h' hy').not_ge h⟩
  intro v hv
  rw [signed_patch_hessian hf x v hz, hn]
  let a := ⟪S.N x,v⟫_ℝ
  let w := v - a • S.N x
  have hw : ⟪S.N x,w⟫_ℝ = 0 := by
    unfold w a
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      S.unit _ hx]
    ring
  have hp : ⟪S.N x, fderiv ℝ (grad f) x v⟫_ℝ = 0 := by
    rw [hessian_eq hf, (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _,
      ← hessian_eq hf, hd, inner_zero_right]
  have he : ⟪v, fderiv ℝ (grad f) x v⟫_ℝ =
      ⟪w, fderiv ℝ (grad f) x w⟫_ℝ := by
    unfold w
    rw [map_sub, map_smul, hd, smul_zero, sub_zero, inner_sub_left,
      real_inner_smul_left, hp, mul_zero, sub_zero]
  rw [he]
  by_cases hw0 : w = 0
  · have ha : a ≠ 0 := by
      intro ha
      exact hv (by simpa [w,ha] using hw0)
    rw [hw0, inner_zero_left, zero_add]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero ha)
  have h := Surface.surface_null_derivative ht (W := grad f - S.N)
    ((grad_smooth hf).sub S.smooth) x hx (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_eq_zero.mpr (hb y hy).2.1) w hw
  rw [(((grad_smooth hf).differentiable (by simp) x).hasFDerivAt.sub
    (S.smooth.differentiable (by simp) x).hasFDerivAt).fderiv] at h
  have hw' := sub_eq_zero.mp (show fderiv ℝ (grad f) x w -
    fderiv ℝ S.N x w = 0 from h)
  rw [hw']
  exact add_pos_of_pos_of_nonneg
    (hc w hw0 (by rw [real_inner_comm, hw])) (by positivity)

end Multiplicity
