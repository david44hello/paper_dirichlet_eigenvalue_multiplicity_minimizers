-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Deduce local convexity from a spatial Hessian and control it uniformly along a smooth family.
module
public import Multiplicity.Proofs.Material

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Metric Set
open scoped ContDiff
variable {d : ℕ} {q : Path d} {f : Scalar d} {B : Set (Space d)}

def quadraticHessian (f : Scalar d) (x v : Space d) := fderiv ℝ (fderiv ℝ f) x v v

theorem hessian_convex (hf : ContDiff ℝ ∞ f) (hc : Convex ℝ B)
    (hh : ∀ x ∈ B, ∀ v, 0 ≤ quadraticHessian f x v) : ConvexOn ℝ B f := by
  refine ⟨hc,?_⟩
  intro x hx y hy a b ha hb hab
  let v := y-x
  let γ : ℝ → Space d := fun t => x + t • v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have hd (t) : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) v) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hγ t)
  have h₂ (t) : HasDerivAt (deriv (f ∘ γ)) (quadraticHessian f (γ t) v) t := by
    rw [show deriv (f ∘ γ) = _ from funext fun s => (hd s).deriv]
    have he := (((hf.fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ t)
    simpa [quadraticHessian] using he.clm_apply (hasDerivAt_const _ v)
  have hcv : ConvexOn ℝ (Icc 0 1) (f ∘ γ) := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc (0:ℝ) 1)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => (h₂ t).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0 ≤ deriv (deriv (f ∘ γ)) t
    rw [(h₂ t).deriv]
    apply hh
    rw [show γ t = (1-t) • x + t • y by unfold γ v; module]
    exact hc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have H := hcv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have he : γ b = a • x + b • y := by
    rw [show a = 1-b from eq_sub_of_add_eq hab]
    unfold γ v
    module
  simpa only [Function.comp_apply,smul_eq_mul,mul_zero,mul_one,zero_add,he,
    show γ 0 = x by simp [γ],show γ 1 = y by simp [γ,v]] using H

theorem spatial_hessian (hq : ContDiff ℝ ∞ q) (t : ℝ) (x v : Space d) :
    quadraticHessian (slice q t) x v =
      fderiv ℝ (fderiv ℝ q) (t,x) (0,v) (0,v) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Space d)
  have hsub : HasFDerivAt (fun y : Space d => (t,y)) L x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have he : fderiv ℝ (slice q t) = fun y => (fderiv ℝ q (t,y)).comp L := by
    funext y
    exact ContinuousLinearMap.ext (slice_differential hq t y)
  have hd := (((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t,x)).hasFDerivAt.comp
    x hsub).clm_comp (hasFDerivAt_const L x)
  unfold quadraticHessian
  rw [he]
  have h' : fderiv ℝ (fun y => (fderiv ℝ q (t,y)).comp L) x = _ := hd.fderiv
  rw [h']
  simp [L]

theorem hessian_persists (hq : ContDiff ℝ ∞ q) {p : Space d}
    (hh : ∀ v : Space d, v ≠ 0 → 0 < quadraticHessian (slice q 0) p v) :
    ∀ᶠ z : Cylinder d in 𝓝 (0,p), ∀ v : Space d, 0 ≤ quadraticHessian (slice q z.1) z.2 v := by
  have hc : Continuous (fun z : Cylinder d × Space d =>
      quadraticHessian (slice q z.1.1) z.1.2 z.2) := by
    simp_rw [spatial_hessian hq]
    have h := ((hq.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    have hv : Continuous (fun z : Cylinder d × Space d => ((0:ℝ),z.2)) :=
      continuous_const.prodMk continuous_snd
    exact ((h.comp continuous_fst).clm_apply hv).clm_apply hv
  have hn : ∀ᶠ z : Cylinder d in 𝓝 (0,p), ∀ v ∈ sphere (0:Space d) 1,
      0 < quadraticHessian (slice q z.1) z.2 v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun v hv => ?_
    have he : ‖v‖ = 1 := by simpa using hv
    exact (isOpen_lt continuous_const hc).mem_nhds (hh v (norm_pos_iff.mp (by rw [he]; exact one_pos)))
  filter_upwards [hn] with z hz
  intro v
  by_cases hv : v = 0
  · simp [hv,quadraticHessian]
  have h := hz (‖v‖⁻¹ • v) (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv)
  simp only [quadraticHessian,map_smul] at h
  change 0 < ‖v‖⁻¹ * (‖v‖⁻¹ * quadraticHessian (slice q z.1) z.2 v) at h
  by_contra! he
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) he.le))) h

end Multiplicity
