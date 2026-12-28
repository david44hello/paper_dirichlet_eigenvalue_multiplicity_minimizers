-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the two physical density derivatives of an affine material test on the reference domain.
module
public import Multiplicity.Proofs.Material
public import Multiplicity.Proofs.NormalTrial

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff
variable {d : ℕ} {Y : Field d} {u h v g : Scalar d} {F G : Path d}

theorem time_sum (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    timeD (F+G) = timeD F + timeD G := by
  ext x
  unfold timeD
  rw [((hf.differentiable (by simp) x).hasFDerivAt.add
    (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem density_twice {u : Scalar d} (hu : ContDiff ℝ ∞ u) (v : Scalar d) (x : Space d) :
    density ((2:ℝ) • u) v x = 2 * density u v x := by
  have hh : grad ((2:ℝ) • u) x = (2:ℝ) • grad u x := by
    apply ext_inner_right ℝ
    intro e
    rw [← grad_apply, ((hu.differentiable (by simp) x).hasFDerivAt.const_smul (2:ℝ)).fderiv,
      real_inner_smul_left, ← grad_apply]
    rfl
  unfold density
  rw [hh, real_inner_smul_left, Pi.smul_apply, smul_eq_mul]
  ring

theorem jet_initial (F G : Path d) (x : Space d) :
    jetDensity F G (0,x) = density (atZero F) (atZero G) x := rfl

theorem jet_first (hf : Material Y u h F) (hg : Material Y v g G) (x : Space d) :
    timeD (jetDensity F G) (0,x) =
      density (eulerOne Y u h) v x + density u (eulerOne Y v g) x := by
  rw [density_deriv hf.smooth hg.smooth, Pi.add_apply, jet_initial, jet_initial,
    hf.initial, hg.initial, hf.first, hg.first]

theorem jet_acceleration (hf : Material Y u h F)
    (hY : ContDiff ℝ ∞ Y) (x : Space d) :
    timeD (timeD (jetDensity F F)) (0,x) =
      2 * density (eulerOne Y u h) (eulerOne Y u h) x +
      4 * density u (eulerTwo Y u (eulerOne Y u h)) x := by
  have hs := hf.smooth
  have hw : ContDiff ℝ ∞ (eulerOne Y u h) := hf.first ▸ smooth_initial (smooth_time hs)
  have hu : ContDiff ℝ ∞ u := hf.initial ▸ smooth_initial hs
  have hz := smooth_two hY hu hw
  rw [density_deriv hs hs, time_sum (density_smooth (smooth_time hs) hs)
    (density_smooth hs (smooth_time hs)), density_deriv (smooth_time hs) hs,
    density_deriv hs (smooth_time hs)]
  simp only [Pi.add_apply, jet_initial, hf.initial, hf.first, hf.second_time]
  rw [density_symm u ((2:ℝ) • _), density_twice hz, density_symm _ u]
  ring

theorem integral_density {O : Set (Space d)} (ho : Domain O)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ x in O, density u v x) = bulk O u v := by
  have hi : IntegrableOn (fun x => ⟪grad u x, grad v x⟫_ℝ) O volume :=
    volume_integrable ho (f := fun x => ⟪grad u x, grad v x⟫_ℝ)
      ((grad_smooth hu).continuous.inner (grad_smooth hv).continuous)
  have hj : IntegrableOn (fun x => u x * v x) O volume := volume_integrable ho (hu.continuous.mul hv.continuous)
  exact integral_sub hi hj

theorem continuous_density (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Continuous (density u v) :=
  ((grad_smooth hu).continuous.inner (grad_smooth hv).continuous).sub
    (hu.continuous.mul hv.continuous)

end Multiplicity
