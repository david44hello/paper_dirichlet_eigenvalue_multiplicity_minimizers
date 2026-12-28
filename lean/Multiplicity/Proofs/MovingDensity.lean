-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Apply the scalar moving-integral formula to the energy density of a transported pencil.
module
public import Multiplicity.Proofs.DensityJet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O}
  {u h v g f : Scalar d} {Y : Field d} {F G : Path d}

theorem moving_zero (O : Set (Space d)) (Y : Field d) (q : Path d) :
    moving O Y q 0 = ∫ x in O, q (0,x) := by
  rw [moving, show variation Y 0 = id from funext fun x => by simp [variation], image_id]

theorem Material.zero_density (hf : Material Y u h F) (hg : Material Y v g G)
    (ho : Domain O) :
    moving O Y (jetDensity F G) 0 = bulk O u v := by
  rw [moving_zero]
  simp only [jet_initial, hf.initial, hg.initial]
  exact integral_density ho (hf.initial ▸ smooth_initial hf.smooth)
    (hg.initial ▸ smooth_initial hg.smooth)

theorem Material.zero_energy (hf : Material Y u h F) (hg : Material Y v g G)
    (O : Set (Space d)) :
    moving O Y (jetEnergy F G) 0 = stiffness O u v := by
  rw [moving_zero]
  change stiffness O (atZero F) (atZero G) = _
  rw [hf.initial, hg.initial]

theorem first_move (ho : Domain O) (H : ScalarTransport S Y f)
    (hf : Material Y u h F) (hg : Material Y v g G) :
    deriv (moving O Y (jetDensity F G)) 0 =
      bulk O (eulerOne Y u h) v + bulk O u (eulerOne Y v g) + flux S f (density u v) := by
  have hu : ContDiff ℝ ∞ u := hf.initial ▸ smooth_initial hf.smooth
  have hw : ContDiff ℝ ∞ (eulerOne Y u h) := hf.first ▸ smooth_initial (smooth_time hf.smooth)
  have hv : ContDiff ℝ ∞ v := hg.initial ▸ smooth_initial hg.smooth
  have hz : ContDiff ℝ ∞ (eulerOne Y v g) := hg.first ▸ smooth_initial (smooth_time hg.smooth)
  rw [H.first _ (density_smooth hf.smooth hg.smooth)]
  simp_rw [jet_first hf hg]
  rw [integral_add (volume_integrable ho (continuous_density hw hv))
      (volume_integrable ho (continuous_density hu hz)), integral_density ho hw hv,
    integral_density ho hu hz]
  have ht : atZero (jetDensity F G) = density u v := by
    ext x
    rw [atZero, jet_initial, hf.initial, hg.initial]
  rw [ht]

theorem second_move (ho : Domain O) (H : ScalarTransport S Y f) (hY : ContDiff ℝ ∞ Y)
    (hf : Material Y u h F) :
    deriv (deriv (moving O Y (jetDensity F F))) 0 =
      let w := eulerOne Y u h
      let v := eulerTwo Y u w
      2 * bulk O w w + 4 * bulk O u v +
        4 * flux S f (density u w) + fluxRate S f (density u u) := by
  let w := eulerOne Y u h
  let v := eulerTwo Y u w
  have hu : ContDiff ℝ ∞ u := hf.initial ▸ smooth_initial hf.smooth
  have hw : ContDiff ℝ ∞ w := by
    unfold w
    rw [← hf.first]
    exact smooth_initial (smooth_time hf.smooth)
  have hv : ContDiff ℝ ∞ v := smooth_two hY hu hw
  have hx : atZero (jetDensity F F) = density u u := by
    ext x
    rw [atZero, jet_initial, hf.initial]
  have ht : flux S f (atZero (timeD (jetDensity F F))) = 2 * flux S f (density u w) := by
    rw [flux, flux, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [atZero, jet_first hf hf, density_symm (eulerOne Y u h) u]
    unfold w
    ring
  have hi : IntegrableOn (fun x => 2 * density w w x) O volume :=
    (volume_integrable ho (continuous_density hw hw)).const_mul _
  have hj : IntegrableOn (fun x => 4 * density u v x) O volume :=
    (volume_integrable ho (continuous_density hu hv)).const_mul _
  rw [H.accel _ (density_smooth hf.smooth hf.smooth), hx, ht]
  simp_rw [jet_acceleration hf hY]
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, integral_density ho hw hw,
    integral_density ho hu hv]
  unfold v w
  ring

end Multiplicity
