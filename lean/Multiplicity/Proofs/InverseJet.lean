-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the inverse derivative and the energy tensor for weakly differentiable transported trials.
module
public import Multiplicity.Proofs.ScalarMotion

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set
open scoped ContDiff
variable {d : ℕ} {Y : Field d} {G : Cylinder d → Space d}

/-- The spatial derivative of the inverse, evaluated along the moving points. -/
def inverseSlope (Y : Field d) (G : Cylinder d → Space d) (p : Cylinder d) : Operator d :=
  (fderiv ℝ G (liftField Y p)).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))

theorem inverseSlope_smooth (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (inverseSlope Y G) :=
  ((hg.fderiv_right (m := ∞) (by simp)).comp (lift_smooth hy)).clm_comp contDiff_const

theorem inverseSlope_spatial (Y : Field d) (hg : ContDiff ℝ ∞ G) (t : ℝ) (x : Space d) :
    HasFDerivAt (frozen G t) (inverseSlope Y G (t,x)) (variation Y t x) := by
  let y := variation Y t x
  have h : HasFDerivAt (fun z => (t,z)) (ContinuousLinearMap.inr ℝ ℝ (Space d)) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  exact (hg.differentiable (by simp) (t,y)).hasFDerivAt.comp y h

theorem inverseSlope_comp (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    {t : ℝ} (hi : ∀ x, G (t,variation Y t x) = x) (x : Space d) :
    (inverseSlope Y G (t,x)).comp (slope Y t x) = ContinuousLinearMap.id ℝ (Space d) := by
  have h := (inverseSlope_spatial Y hg t x).comp x (slope_deriv hy t x)
  rw [show frozen G t ∘ variation Y t = id from funext hi] at h
  exact h.unique (hasFDerivAt_id _)

theorem inverseSlope_jet (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) (x : Space d) :
    inverseSlope Y G (0,x) = ContinuousLinearMap.id ℝ (Space d) ∧
    HasDerivAt (fun t => inverseSlope Y G (t,x)) (-fderiv ℝ Y x) 0 := by
  let I := ContinuousLinearMap.id ℝ (Space d)
  have hs : slope Y 0 x = I := by ext v : 1; simp [slope,I]
  have hh := inverseSlope_comp hy hg hi.self_of_nhds x
  rw [hs] at hh
  have h0 : inverseSlope Y G (0,x) = I := by simpa [I] using hh
  have hf : HasDerivAt (fun t => slope Y t x) (fderiv ℝ Y x) 0 := by
    have hr := (((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ Y x)).const_add I)
    rw [one_smul] at hr
    exact hr
  have hd := at_time_deriv (inverseSlope_smooth hy hg) 0 x
  have he : (fun t => (inverseSlope Y G (t,x)).comp (slope Y t x)) =ᶠ[𝓝 (0:ℝ)] (fun _ => I) :=
    hi.mono fun _ h => inverseSlope_comp hy hg h x
  have h := (hd.clm_comp hf).unique ((hasDerivAt_const _ I).congr_of_eventuallyEq he)
  rw [hs,h0] at h
  have hz : timeD (inverseSlope Y G) (0,x) + fderiv ℝ Y x = 0 := by simpa [I] using h
  exact ⟨h0,(eq_neg_of_add_eq_zero_left hz) ▸ hd⟩

def transpose (d : ℕ) : Operator d →L[ℝ] Operator d :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

def tensor (Y : Field d) (G : Cylinder d → Space d) (p : Cylinder d) : Operator d :=
  jac Y p • (inverseSlope Y G p).comp (transpose d (inverseSlope Y G p))

theorem energy_tensor_smooth (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (tensor Y G) :=
  let h := inverseSlope_smooth hy hg
  (jac_smooth hy).smul (h.clm_comp ((transpose d).contDiff.comp h))

theorem tensor_jet (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) (x : Space d) :
    tensor Y G (0,x) = ContinuousLinearMap.id ℝ (Space d) ∧
      timeD (tensor Y G) (0,x) =
        divField Y x • ContinuousLinearMap.id ℝ (Space d) +
          (-fderiv ℝ Y x - transpose d (fderiv ℝ Y x)) := by
  obtain ⟨h₀,hd⟩ := inverseSlope_jet hy hg hi x
  have ht : transpose d (ContinuousLinearMap.id ℝ (Space d)) =
      ContinuousLinearMap.id ℝ (Space d) := by
    change ContinuousLinearMap.adjoint _ = _
    simp
  have he := (transpose d).hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨?_,?_⟩
  · rw [tensor,jac_zero,h₀,ht,one_smul]; rfl
  have hh := (at_time_deriv (energy_tensor_smooth hy hg) 0 x).unique
    ((jac_rate Y x).smul (hd.clm_comp he))
  simp only [Function.comp_apply,h₀,ht,jac_zero,one_smul,map_neg,
    ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at hh
  rw [hh,sub_eq_add_neg,add_comm]

end Multiplicity
