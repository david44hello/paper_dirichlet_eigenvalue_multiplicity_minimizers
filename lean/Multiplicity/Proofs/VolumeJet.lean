-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Differentiate the relative volume power and calculate the two restored trial coefficients.
module
public import Multiplicity.Proofs.MovingDensity
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {f : Scalar d} {Y : Field d}

def areaPath (O : Set (Space d)) (Y : Field d) := moving O Y (fun _ => 1)
def multiplier (O : Set (Space d)) (Y : Field d) (t : ℝ) :=
  restore O (variation Y t '' O)

theorem areaPath_real (O : Set (Space d)) (Y : Field d) (t : ℝ) :
    areaPath O Y t = volume.real (variation Y t '' O) := by
  simp [areaPath, moving]

theorem area_zero (O : Set (Space d)) (Y : Field d) : areaPath O Y 0 = volume.real O := by
  rw [areaPath_real, show variation Y 0 = id from funext fun x => by simp [variation], Set.image_id]

theorem area_first (H : ScalarTransport S Y f) :
    deriv (areaPath O Y) 0 = flux S f (fun _ => 1) := by
  rw [areaPath, H.first _ contDiff_const]
  simp [timeD]
  rfl

theorem area_second (H : ScalarTransport S Y f) :
    deriv (deriv (areaPath O Y)) 0 = fluxRate S f (fun _ => 1) := by
  rw [areaPath, H.accel _ contDiff_const]
  have hz : timeD (fun _ : Cylinder d => (1:ℝ)) = (fun _ => 0) := by
    ext; simp [timeD]
  rw [hz]
  simp [timeD, atZero, flux]
  rfl

theorem multiplier_eq (O : Set (Space d)) (Y : Field d) :
    multiplier O Y = fun t => (areaPath O Y t)^((2:ℝ)/d) / (volume.real O)^((2:ℝ)/d) := by
  ext t
  rw [areaPath_real]; rfl

theorem multiplier_zero (ho : Domain O) (Y : Field d) : multiplier O Y 0 = 1 := by
  rw [multiplier_eq]
  dsimp only
  rw [area_zero, div_self (Real.rpow_pos_of_pos (volume_pos ho) _).ne']

theorem twice_diff {g : ℝ → ℝ} (h : ContDiffAt ℝ 2 g 0) :
    DifferentiableAt ℝ (deriv g) 0 :=
  (h.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)

theorem multiplier_smooth (ho : Domain O) (H : ScalarTransport S Y f) :
    ContDiffAt ℝ 2 (multiplier O Y) 0 := by
  have h : ContDiffAt ℝ 2 (areaPath O Y) 0 := H.smooth _ contDiff_const
  have hh : areaPath O Y 0 ≠ 0 := by rw [area_zero]; exact (volume_pos ho).ne'
  rw [multiplier_eq]
  exact (h.rpow_const_of_ne hh).div_const _

theorem multiplier_rate (ho : Domain O) (H : ScalarTransport S Y f) :
    deriv (multiplier O Y) =ᶠ[𝓝 0] (fun t => deriv (areaPath O Y) t * ((2:ℝ)/d) *
      (areaPath O Y t)^((2:ℝ)/d-1) / (volume.real O)^((2:ℝ)/d)) := by
  have h : ContDiffAt ℝ 2 (areaPath O Y) 0 := H.smooth _ contDiff_const
  have hp : 0 < areaPath O Y 0 := by rw [area_zero]; exact volume_pos ho
  rw [multiplier_eq]
  filter_upwards [h.eventually (by simp), h.continuousAt.eventually (lt_mem_nhds hp)] with t ht hp'
  exact (((ht.differentiableAt (by norm_num)).hasDerivAt.rpow_const
    (p := (2:ℝ)/d) (Or.inl (ne_of_gt hp'))).div_const _).deriv

theorem simplify_volume_power (ho : Domain O) (a : ℝ) :
    a * ((2:ℝ)/d) * (volume.real O)^((2:ℝ)/d-1) / (volume.real O)^((2:ℝ)/d) =
      pressure O * a := by
  have hp := volume_pos ho
  rw [Real.rpow_sub_one hp.ne', div_eq_mul_inv]
  have hv := (Real.rpow_pos_of_pos hp ((2:ℝ)/d)).ne'
  unfold pressure
  by_cases h : (d:ℝ) = 0
  · simp [h]
  field_simp

theorem multiplier_first (ho : Domain O) (H : ScalarTransport S Y f) :
    deriv (multiplier O Y) 0 = pressure O * flux S f (fun _ => 1) := by
  rw [(multiplier_rate ho H).eq_of_nhds, area_zero, area_first H, simplify_volume_power ho]

theorem multiplier_second (ho : Domain O) (H : ScalarTransport S Y f)
    (hmean : flux S f (fun _ => 1) = 0) :
    deriv (deriv (multiplier O Y)) 0 = pressure O * fluxRate S f (fun _ => 1) := by
  have h : ContDiffAt ℝ 2 (areaPath O Y) 0 := H.smooth _ contDiff_const
  have hh : areaPath O Y 0 ≠ 0 := by rw [area_zero]; exact (volume_pos ho).ne'
  have hd := ((twice_diff h).hasDerivAt.mul_const ((2:ℝ)/d)).mul
    ((h.differentiableAt (by norm_num)).hasDerivAt.rpow_const
      (p := (2:ℝ)/d-1) (Or.inl hh))
  rw [(multiplier_rate ho H).deriv_eq]
  refine ((hd.div_const ((volume.real O)^((2:ℝ)/d))).deriv).trans ?_
  simp only [area_second H, area_first H, hmean, area_zero, zero_mul, add_zero]
  exact simplify_volume_power ho _

end Multiplicity
