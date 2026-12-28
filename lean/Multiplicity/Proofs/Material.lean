-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Recover the first and second physical coefficients directly from the fixed-domain material identity.
module
public import Multiplicity.Proofs.PathCalculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d : ℕ} {F : Path d} {u h : Scalar d} {Y : Field d}

theorem ray_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cylinder d → E} (hf : ContDiff ℝ ∞ f) (p v : Cylinder d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f (p+t • v) v) t := by
  have hh : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add p)
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hh

theorem ray_second (hf : ContDiff ℝ ∞ F) (p v : Cylinder d) :
    deriv (deriv (fun t : ℝ => F (p + t • v))) 0 = fderiv ℝ (fderiv ℝ F) p v v := by
  rw [show deriv (fun t : ℝ => F (p + t • v)) =
      (fun t => fderiv ℝ F (p+t • v) v) from funext fun t => (ray_derivative hf p v t).deriv]
  have hd := ray_derivative (hf.fderiv_right (m := ∞) (by simp)) p v 0
  simpa using (hd.clm_apply (hasDerivAt_const _ v)).deriv

theorem space_hessian (hf : ContDiff ℝ ∞ F) (x v : Space d) :
    ⟪v, fderiv ℝ (grad (atZero F)) x v⟫_ℝ =
      fderiv ℝ (fderiv ℝ F) (0,x) (0,v) (0,v) := by
  have hs := smooth_initial hf
  rw [hessian_eq hs]
  let L := ContinuousLinearMap.inr ℝ ℝ (Space d)
  have hsub : HasFDerivAt (fun y : Space d => ((0:ℝ),y)) L x :=
    (hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hrep : fderiv ℝ (atZero F) = fun y => (fderiv ℝ F (0,y)).comp L := by
    funext y
    apply ContinuousLinearMap.ext
    intro b
    exact slice_differential hf 0 y b
  have hder := (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,x)).hasFDerivAt.comp
    x hsub).clm_comp (hasFDerivAt_const L x)
  have hlin : fderiv ℝ (fun y => (fderiv ℝ F (0,y)).comp L) x = _ := hder.fderiv
  rw [hrep, hlin]
  simp [L]

namespace Material
variable (P : Material Y u h F)
include P

theorem initial : atZero F = u := by
  ext x
  simpa [atZero,variation] using P.identity.self_of_nhds x

theorem ray (x : Space d) :
    (fun t : ℝ => F (((0:ℝ),x) + t • ((1:ℝ),Y x))) =ᶠ[𝓝 0]
      (fun t => u x + t*h x) := by
  filter_upwards [P.identity] with t ht
  simpa [Prod.smul_mk, Prod.mk_add_mk, variation] using ht x

theorem first : atZero (timeD F) = eulerOne Y u h := by
  ext x
  have hd := (ray_derivative P.smooth (0,x) (1,Y x) 0).deriv
  rw [(P.ray x).deriv_eq, zero_smul, add_zero] at hd
  have hlin : deriv (fun t : ℝ => u x + t*h x) 0 = h x := by
    simp
  rw [hlin, show ((1:ℝ),Y x) = timeUnit d + ((0:ℝ),Y x) by simp [timeUnit], map_add] at hd
  have hy : along Y u x = fderiv ℝ F (0,x) (0,Y x) := by
    rw [along, real_inner_comm, ← grad_apply, ← P.initial]
    exact slice_differential P.smooth 0 x _
  change fderiv ℝ F (0,x) (timeUnit d) = h x - along Y u x
  rw [hy]
  linarith

theorem second_time : atZero (timeD (timeD F)) =
    (2:ℝ) • eulerTwo Y u (eulerOne Y u h) := by
  ext x
  have hr := ray_second P.smooth (0,x) (1,Y x)
  have hc : deriv (fun t : ℝ => u x + t*h x) = (fun _ => h x) := by
    ext t
    simp
  rw [(P.ray x).deriv.deriv_eq, hc, deriv_const'] at hr
  let a := timeUnit d
  let b : Cylinder d := (0,Y x)
  rw [show ((1:ℝ),Y x) = a+b by simp [a,b,timeUnit], map_add, map_add] at hr
  have sym := (P.smooth.contDiffAt (x := (0,x))).isSymmSndFDerivAt (by simp) b a
  have ha : timeD (timeD F) (0,x) = fderiv ℝ (fderiv ℝ F) (0,x) a a :=
    time_commute P.smooth _ _
  have hab : along Y (eulerOne Y u h) x = fderiv ℝ (fderiv ℝ F) (0,x) a b := by
    rw [along, real_inner_comm, ← grad_apply, ← P.first]
    exact (slice_differential (smooth_time P.smooth) 0 x (Y x)).trans
      (time_commute P.smooth _ _)
  have hbb := space_hessian P.smooth x (Y x)
  rw [P.initial] at hbb
  change 0 = (fderiv ℝ (fderiv ℝ F) (0,x) a a + fderiv ℝ (fderiv ℝ F) (0,x) b a) +
    (fderiv ℝ (fderiv ℝ F) (0,x) a b + fderiv ℝ (fderiv ℝ F) (0,x) b b) at hr
  change timeD (timeD F) (0,x) = 2 * eulerTwo Y u (eulerOne Y u h) x
  rw [ha, eulerTwo, hab, hbb]
  unfold b at *
  linarith

end Material
end Multiplicity
