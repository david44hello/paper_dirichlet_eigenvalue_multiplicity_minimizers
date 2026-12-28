-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Cancel first mixed derivatives and calculate the pressure and curvature contributions at second order.
module
public import Multiplicity.Proofs.NormalTrial

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}
  {u w f v h : Scalar d} {Y : Field d}

theorem mixed_cancellation (ho : Domain O) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hv : ContDiff ℝ ∞ v)
    (hh : ContDiff ℝ ∞ h) (hz : ∀ x ∈ frontier O, h x = 0)
    (hY : ContDiff ℝ ∞ Y) (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x) :
    bulk O (eulerOne Y v h) u + flux S f (density v u) = 0 := by
  have hs : ContDiff ℝ ∞ (eulerOne Y v h) := hh.sub (smooth_along hY hv)
  rw [bulk_symm, bulk_boundary ho S hu.2.1 hc.equation hs, flux,
    ← eq_neg_iff_add_eq_zero, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  rw [density_symm, density_boundary hc hu.2.2 v x hx]
  simp only [eulerOne, Pi.sub_apply, hz x hx, along, hvel x hx, real_inner_smul_left]
  unfold Surface.normal
  ring

theorem first_flux_zero (hc : ClassicalData S u 1)
    (hz : ∀ x ∈ frontier O, u x = 0) (hp : S.PressureLaw u)
    (hmean : (∫ x, f x ∂S.area) = 0) :
    flux S f (density u u) = 0 := by
  calc
    _ = ∫ x, f x * pressure O ∂S.area := by
      apply integral_congr_ae
      filter_upwards [S.support] with x hx
      rw [density_boundary hc hz u x hx, ← sq, hp x hx]
    _ = 0 := by rw [integral_mul_const,hmean,zero_mul]

theorem bulk_cancel (ho : Domain O) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hw : ContDiff ℝ ∞ w)
    (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y) (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x) :
    2 * bulk O u (eulerTwo Y u w) + 2 * flux S f (density u w) =
      S.boundaryTerm (S.speedTrace u f) (S.speedTrace u f) := by
  have hv := smooth_two hY hu.2.1 hw
  have hd : ContDiff ℝ ∞ (density u w) :=
    ((grad_smooth hu.2.1).inner ℝ (grad_smooth hw)).sub (hu.2.1.mul hw)
  have hi : Integrable (fun x => eulerTwo Y u w x * S.normal u x) S.area :=
    S.integrable ho (hv.continuous.mul (S.normal_smooth hu.2.1).continuous)
  have hj : Integrable (fun x => f x * density u w x) S.area :=
    S.integrable ho (hf.continuous.mul hd.continuous)
  rw [bulk_boundary ho S hu.2.1 hc.equation hv, flux, ← mul_add, ← integral_add hi hj,
    ← integral_const_mul, Surface.boundaryTerm]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  rw [euler_two_boundary hc hvel w x hx, density_boundary hc hu.2.2 w x hx]
  unfold Surface.speedTrace
  ring

theorem motion_flux_cancel (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hp : S.PressureLaw u) (f : Scalar d) :
    fluxRate S f (density u u) = -(pressure O * fluxRate S f (fun _ => 1)) := by
  rw [fluxRate, fluxRate, ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  rw [density_normal hu.2.1 hu.2.2 hc x hx, density_boundary hc hu.2.2 u x hx, ← sq,
    hp x hx, S.normal_eq (fun _ => 1)]
  simp
  ring

end Multiplicity
