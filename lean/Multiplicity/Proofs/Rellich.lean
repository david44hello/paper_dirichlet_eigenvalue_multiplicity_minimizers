-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the radial integration by parts term in the planar Robin trace.
module
public import Multiplicity.Proofs.QuadFlux

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

/-- Integrate the divergence of u²Y. The boundary term vanishes because u is Dirichlet. -/
theorem square_parts (ho : Domain O) (S : Surface O) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0) (Y : Field d) (hY : ContDiff ℝ ∞ Y) :
    2 * (∫ x in O, u x * ⟪Y x,grad u x⟫_ℝ) = -(∫ x in O, (u x)^2 * divField Y x) := by
  have h := S.gauss (fun y => (u y * u y) • Y y) ((hu.mul hu).smul hY)
  have h0 : (∫ x, ⟪S.N x,(u x * u x) • Y x⟫_ℝ ∂S.area) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [hz x hx]
  have hi : IntegrableOn (fun x => (u x)^2 * divField Y x) O volume :=
    volume_integrable ho ((hu.continuous.pow 2).mul (div_continuous hY))
  have hj : IntegrableOn (fun x => 2 * (u x * ⟪Y x,grad u x⟫_ℝ)) O volume :=
    volume_integrable ho (f := fun x => 2 * (u x * ⟪Y x,grad u x⟫_ℝ))
      (continuous_const.mul (hu.continuous.mul (hY.continuous.inner (grad_smooth hu).continuous)))
  rw [← integral_const_mul, eq_neg_iff_add_eq_zero, add_comm, ← integral_add hi hj, ← h0, ← h]
  apply integral_congr_ae
  filter_upwards with x
  rw [div_product (f := fun y => u y*u y) (hu.mul hu) hY, grad_product hu hu, inner_add_left,
    real_inner_smul_left, real_inner_comm (Y x) (grad u x)]
  ring

theorem integrated_radial (hd : d = 2) (ho : Domain O) (S : Surface O)
    (hu : ContDiff ℝ ∞ u) (hz : ∀ x ∈ frontier O, u x = 0) (p : Space d) :
    (∫ x in O, u x * ⟪radialField p x,grad u x⟫_ℝ) =
    -2 * (∫ x in O, ‖x-p‖^2 * u x^2) := by
  have h := square_parts ho S hu hz _ (radialField_smooth p)
  have hh (x) : u x^2 * divField (radialField p) x = 4 * (‖x-p‖^2 * u x^2) := by
    rw [radialField_div hd]
    ring
  simp only [hh, integral_const_mul] at h
  linarith

theorem integrated_area (hd : d = 2) (S : Surface O) (p : Space d) :
    (∫ x, (pressure O / 2) * ⟪S.N x,radialField p x⟫_ℝ ∂S.area) =
    2 * ((∫ x in O, ‖x-p‖^2) / volume.real O) := by
  rw [integral_const_mul, ← S.gauss (radialField p) (radialField_smooth p)]
  simp only [radialField_div hd, integral_const_mul, pressure,
    show (d:ℝ) = 2 by exact_mod_cast hd]
  ring

end Multiplicity
