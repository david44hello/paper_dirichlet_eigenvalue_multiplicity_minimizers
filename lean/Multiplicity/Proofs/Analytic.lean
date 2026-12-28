-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.HarmonicLift
public import Multiplicity.Proofs.SmoothFrame

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)}

theorem smooth_to_analytic (hd : 2 ≤ d) (ho : Domain O) (hs : Smooth O)
    (hk : Gap O k) (B : SmoothTheory d) (K : AnalyticUpgrade d)
    (hw : ∀ v, UnitMode O 1 v → Stationary O v) : AnalyticBoundary O := by
  obtain ⟨S,G,ht,_,he,_⟩ := B O ho hs
  have hu := G.modes k
  rw [hk.2] at hu
  have hc := Surface.classical_data ht hu (he _ _ hu)
  have hp := S.pressure_law ho _ hu.2.1 (hw _ hu.1) (stress_boundary ho hu hc)
  refine K O _ (pressure O) ho hs hu.2.1 hc.equation (pressure_pos hd ho)
    (fun x hx => ⟨hu.2.2 x hx,?_⟩)
  rw [hc.normal x hx, norm_smul, S.unit x hx, mul_one, Real.norm_eq_abs, sq_abs]
  exact hp x hx

theorem stationary_analytic (hd : 2 ≤ d) (ho : Domain O) (hv : Convex ℝ O) (hk : Gap O k)
    (B : SmoothTheory d) (R : BoundaryTheory d) (W : WeakIdentification d)
    (hw : ∀ v, UnitMode O 1 v → Stationary O v) : AnalyticBoundary O := by
  obtain ⟨M⟩ := bounded_modes hd ho
  have h := W O _ M k
  rw [hk.2] at h
  have hs := smooth_stationary hd R.elliptic R.rigidity R.harmonic ho hv h (M.bounded k) (hw _ h)
  exact smooth_to_analytic hd ho hs hk B R.analytic hw

end Multiplicity
