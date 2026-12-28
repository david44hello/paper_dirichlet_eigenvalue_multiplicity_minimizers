-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Test the eigenfunction equation with squared radius times the mode and bound the radial component.
module
public import Multiplicity.Proofs.Rellich
public import Multiplicity.Proofs.StressFields

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem radial_bound_integral (ho : Domain O) (p : Space d) (hu : ContDiff ℝ ∞ u) :
    (∫ x in O, (radialD p u x)^2) ≤ weightedEnergy O u p := by
  apply integral_mono_ae
    (volume_integrable ho ((radial_smooth p hu).continuous.pow 2))
    (volume_integrable ho ((radius_sq_smooth p).continuous.mul
      ((grad_smooth hu).continuous.norm.pow 2)))
  filter_upwards with x
  change ⟪x-p, grad u x⟫_ℝ^2 ≤ ‖x-p‖^2 * ‖grad u x‖^2
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem weighted_stiffness (ho : Domain O) (p : Space d) (hu : ContDiff ℝ ∞ u) :
    stiffness O u (fun x => ‖x-p‖^2 * u x) =
      weightedEnergy O u p + 2 * (∫ x in O, u x * radialD p u x) := by
  have hi : IntegrableOn (fun x => ‖x-p‖^2 * ‖grad u x‖^2) O volume :=
    volume_integrable ho ((radius_sq_smooth p).continuous.mul ((grad_smooth hu).continuous.norm.pow 2))
  have hj : IntegrableOn (fun x => 2 * (u x * radialD p u x)) O volume :=
    volume_integrable ho (continuous_const.mul (hu.continuous.mul (radial_smooth p hu).continuous))
  unfold weightedEnergy stiffness
  rw [← integral_const_mul, ← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with x
  rw [grad_product (radius_sq_smooth p) hu, radius_sq_grad, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (x-p) (grad u x)]
  unfold radialD
  ring

namespace Geometry
variable (G : Geometry S)

theorem weighted_test (ho : Domain O) (k : ℕ) (hk : eig O k = 1)
    (p : Space d) :
    weightedEnergy O (G.F.mode k).val p = variance O (G.F.mode k).val p + d := by
  let u := (G.F.mode k).val
  have hu : ContDiff ℝ ∞ u := (G.modes k).2.1
  have hz : ∀ x ∈ frontier O, u x = 0 := (G.modes k).2.2
  let v : SmoothField d := ⟨fun x => ‖x-p‖^2 * u x, (radius_sq_smooth p).mul hu⟩
  have hd : v ∈ G.F.dir := (G.zero v).mpr fun x hx => by
    change ‖x-p‖^2 * u x = 0
    rw [hz x hx, mul_zero]
  have hb : S.boundaryTerm u v.val = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [hz x hx]
  have hm : l2 O u v.val = variance O u p := by
    apply integral_congr_ae
    filter_upwards with x
    change u x * (‖x-p‖^2 * u x) = ‖x-p‖^2 * u x^2
    ring
  have he := G.F.eigen k v hd
  rw [G.form, shift, hk, sub_self, zero_mul] at he
  change stiffness O u (fun x => ‖x-p‖^2 * u x) - l2 O u v.val + S.boundaryTerm u v.val = 0 at he
  rw [hb, hm, weighted_stiffness ho p hu] at he
  have h := square_parts ho S hu hz (fun x => x-p) (contDiff_id.sub contDiff_const)
  simp only [div_position, integral_mul_const] at h
  have hnorm : (∫ x in O, u x ^ 2) = 1 := by
    simp only [sq]
    exact (G.modes k).1.2.2
  rw [hnorm] at h
  change weightedEnergy O u p = variance O u p + d
  unfold radialD at he
  linarith only [h,he]

end Geometry
end Multiplicity
