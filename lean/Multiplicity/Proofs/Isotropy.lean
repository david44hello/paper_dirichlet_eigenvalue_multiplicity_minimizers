-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Test the stress with an orthogonal projection to recover every directional energy.
module
public import Multiplicity.Defs.Variation

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {u : Scalar d}

theorem volume_pos (ho : Domain O) : 0 < volume.real O :=
  ENNReal.toReal_pos (ho.1.measure_pos volume ho.2.2).ne' ho.2.1.measure_lt_top.ne

theorem pressure_pos (hd : 2 ≤ d) (ho : Domain O) : 0 < pressure O := by
  have hd' : 0 < d := by omega
  have hv := volume_pos ho
  unfold pressure
  positivity

theorem analytic_smooth (ha : AnalyticBoundary O) : Smooth O := by
  intro x hx
  obtain ⟨f, hf, h0, hreg, hloc⟩ := ha x hx
  exact ⟨f, hf.contDiffAt, h0, hreg, hloc⟩

def axisMap (e : Space d) : Space d →L[ℝ] Space d := (innerSL ℝ e).smulRight e

theorem axis_div (e : Space d) (he : ‖e‖ = 1) (x : Space d) :
    divField (axisMap e) x = 1 := by
  unfold divField
  rw [ContinuousLinearMap.fderiv]
  change LinearMap.trace ℝ (Space d) ((innerSL ℝ e).toLinearMap.smulRight e) = 1
  rw [LinearMap.trace_smulRight]
  change ⟪e,e⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, he, one_pow]

theorem axis_energy (e v : Space d) : ⟪v, axisMap e v⟫_ℝ = ⟪e, v⟫_ℝ ^ 2 := by
  change ⟪v, ⟪e,v⟫_ℝ • e⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_comm v e, sq]

theorem isotropy_of_stationary (hd : 2 ≤ d) (ho : Domain O)
    (he : stiffness O u u = l2 O u u) (hst : Stationary O u) : Isotropic O u := by
  intro e hu
  have h := hst (axisMap e) (axisMap e).contDiff
  simp only [stress, axis_div e hu, mul_one, ContinuousLinearMap.fderiv, axis_energy,
    setIntegral_const, smul_eq_mul] at h
  have hpress : pressure O * volume.real O = 2 / d := by
    have hv := volume_pos ho
    have hd' : 0 < d := by omega
    unfold pressure
    field_simp
  unfold stiffness l2 at he
  rw [he, hpress, show (2:ℝ)/d = 2 * (1/d) by ring] at h
  linarith

end Multiplicity
