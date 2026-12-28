-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the two polynomial stress tests and identify the summed coordinate moments with the radial moment.
module
public import Multiplicity.Proofs.QuadFlux

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem quad_stress (hd : d = 2) (p e : Space d)
    (E : OrthonormalBasis (Fin d) ℝ (Space d)) (he : (∫ x in O, axis p e x) = 0) :
    stress O u (quad p e) = -2 * l2 O u (fun x => axis p e x * u x) := by
  have hh (x) : divField (quad p e) x = 2 * axis p e x := by
    rw [quad_div _ _ _ E, show (d:ℝ) = 2 by exact_mod_cast hd]
  have h1 (x) : ⟪grad u x, grad u x⟫_ℝ * (2 * axis p e x) =
      2 * (axis p e x * ⟪grad u x,grad u x⟫_ℝ) := by ring
  have h2 (x) : u x * u x * (2 * axis p e x) = 2 * (u x * (axis p e x * u x)) := by ring
  unfold stress l2
  simp only [hh, quad_diagonal, h1, h2, integral_const_mul, he]
  ring

def variance (O : Set (Space d)) (u : Scalar d) (p : Space d) : ℝ :=
  ∫ x in O, ‖x-p‖^2 * u x^2

def weightedEnergy (O : Set (Space d)) (u : Scalar d) (p : Space d) : ℝ :=
  ∫ x in O, ‖x-p‖^2 * ‖grad u x‖^2

theorem stress_radial (hd : d = 2) (ho : Domain O) (hu : ContDiff ℝ ∞ u) (p : Space d)
    (hen : weightedEnergy O u p = variance O u p + 2) :
    stress O u (radialField p) = 4*(2+(∫ x in O, ‖x-p‖^2)/volume.real O) -
      2*(variance O u p + 2) - 4*(∫ x in O, radialD p u x ^ 2) := by
  have he : IntegrableOn (fun x => ‖x-p‖^2 * ‖grad u x‖^2) O volume :=
    volume_integrable ho ((radius_sq_smooth p).continuous.mul
      ((grad_smooth hu).continuous.norm.pow 2))
  have hr : IntegrableOn (fun x => 2 * radialD p u x^2) O volume :=
    volume_integrable ho (continuous_const.mul ((radial_smooth p hu).continuous.pow 2))
  have h1 (x) : ‖grad u x‖^2 * (4 * ‖x-p‖^2) = 4 * (‖x-p‖^2 * ‖grad u x‖^2) := by ring
  have h2 (x) : u x * u x * (4 * ‖x-p‖^2) = 4 * (‖x-p‖^2 * u x^2) := by ring
  have hp : pressure O = 1 / volume.real O := by
    unfold pressure
    rw [show (d:ℝ) = 2 by exact_mod_cast hd]
    ring
  unfold stress
  simp only [radialField_div hd, radialField_diagonal, real_inner_self_eq_norm_sq, h1, h2,
    integral_const_mul, hp]
  unfold weightedEnergy variance at *
  unfold radialD at hr ⊢
  rw [integral_add he hr, integral_const_mul, hen]
  ring

namespace Geometry
variable {G : Geometry S}

theorem summed_variance (ho : Domain O) (A : Frame G k)
    (m : Coordinates G A k 0) :
    ∑ i, m.m.X i = variance O (G.F.mode k).val A.o := by
  simp_rw [m.norm_x]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    simp only [m.val_x, mul_pow, ← Finset.sum_mul, basis_squares, real_inner_self_eq_norm_sq]
  intro i _
  exact volume_integrable ho ((smooth_field (m.m.x i)).continuous.pow 2)

theorem evaluate_quad (hd : d = 2) (T : DerivativeTests G k) (i : Fin d) :
    stress O (G.F.mode k).val (T.A.quadratic i) =
      -2 * G.F.coeff k (T.high.m.x i) := by
  rw [G.coeff, show (T.high.m.x i).val = _ from funext (T.high.val_x i)]
  exact quad_stress hd _ _ T.A.e (T.A.center i)

end Geometry
end Multiplicity
