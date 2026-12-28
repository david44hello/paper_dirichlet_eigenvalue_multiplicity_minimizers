-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Commute the time derivative and spatial divergence and compute the velocity of an affine motion.
module
public import Multiplicity.Proofs.DensityJet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d : ℕ} {V : Cylinder d → Space d} {Y : Field d} {q : Path d}

def spaceDiv (V : Cylinder d → Space d) (p : Cylinder d) :=
  divField (fun x => V (p.1,x)) p.2

def transportRate (V : Cylinder d → Space d) (q : Path d) : Path d :=
  timeD q + spaceDiv (q • V)

theorem spaceDiv_repr (hv : ContDiff ℝ ∞ V) :
    spaceDiv V = fun p => traceMap d ((fderiv ℝ V p).comp
      (ContinuousLinearMap.inr ℝ ℝ (Space d))) := by
  ext p
  have h : HasFDerivAt (fun x => (p.1,x)) (ContinuousLinearMap.inr ℝ ℝ (Space d)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have he : fderiv ℝ (fun x => V (p.1,x)) p.2 = _ :=
    ((hv.differentiable (by simp) p).hasFDerivAt.comp p.2 h).fderiv
  rw [spaceDiv, divField, he]
  rfl

theorem smooth_spaceDiv (hv : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (spaceDiv V) := by
  rw [spaceDiv_repr hv]
  exact (traceMap d).contDiff.comp
    ((hv.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem smooth_rate (hv : ContDiff ℝ ∞ V) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (transportRate V q) :=
  (smooth_time hq).add (smooth_spaceDiv (hq.smul hv))

theorem commute_div (hv : ContDiff ℝ ∞ V) :
    timeD (spaceDiv V) = spaceDiv (timeD V) := by
  rw [spaceDiv_repr hv, spaceDiv_repr (smooth_time hv)]
  ext p
  let L := ContinuousLinearMap.inr ℝ ℝ (Space d)
  have hd := ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt
  have h := (traceMap d).hasFDerivAt.comp p (hd.clm_comp (hasFDerivAt_const L p))
  have he : fderiv ℝ (fun z => traceMap d ((fderiv ℝ V z).comp L)) p = _ := h.fderiv
  unfold timeD
  rw [he, (hd.clm_apply (hasFDerivAt_const (timeUnit d) p)).fderiv]
  change traceMap d _ = traceMap d _
  apply congrArg (traceMap d)
  ext v : 1
  simpa [L] using (hv.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) (timeUnit d) (L v)

theorem frozen_velocity (hv : ContDiff ℝ ∞ V)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, V (t,variation Y t x) = Y x) :
    atZero V = Y ∧ atZero (timeD V) = fun x => -fderiv ℝ Y x (Y x) := by
  have h0 : atZero V = Y := by
    ext x : 1
    simpa [atZero,variation] using hm.self_of_nhds x
  refine ⟨h0, ?_⟩
  ext x : 1
  have h : (fun t : ℝ => V (((0:ℝ),x) + t • ((1:ℝ),Y x))) =ᶠ[𝓝 0] (fun _ => Y x) := by
    filter_upwards [hm] with t ht
    simpa [Prod.smul_mk,Prod.mk_add_mk,variation] using ht x
  have hd := (ray_derivative hv (0,x) (1,Y x) 0).deriv
  rw [h.deriv_eq, deriv_const', zero_smul, add_zero,
    show ((1:ℝ),Y x) = timeUnit d + ((0:ℝ),Y x) by simp [timeUnit], map_add] at hd
  have he : fderiv ℝ (atZero V) x = _ :=
    (hv.differentiable (by simp) (0,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)) |>.fderiv
  rw [h0] at he
  rw [he]
  exact eq_neg_of_add_eq_zero_left hd.symm

theorem rate_time (hv : ContDiff ℝ ∞ V) (hq : ContDiff ℝ ∞ q) :
    timeD (transportRate V q) =
      timeD (timeD q) + spaceDiv (q • timeD V + timeD q • V) := by
  have hp : timeD (q • V) = q • timeD V + timeD q • V := by
    ext z : 1
    unfold timeD
    rw [((hq.differentiable (by simp) z).hasFDerivAt.smul
      (hv.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  rw [transportRate, time_sum (smooth_time hq) (smooth_spaceDiv (hq.smul hv)),
    commute_div (hq.smul hv), hp]

end Multiplicity
