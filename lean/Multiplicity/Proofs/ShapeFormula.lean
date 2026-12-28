-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Obtain every fixed-domain coefficient by differentiating scalar integrals and a volume power.
module
public import Multiplicity.Defs.Realization
public import Multiplicity.Proofs.Reynolds
public import Multiplicity.Proofs.RestoreJet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {f : Scalar d} {Y : Field d}
    {P : Pencil O k}

theorem jetEnergy_smooth {F G : Path d} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (jetEnergy F G) := (spatial_smooth hF).inner ℝ (spatial_smooth hG)

theorem Realization.coefficients (R : Realization O Y P) (ho : Domain O)
    (hY : ContDiff ℝ ∞ Y) (H : ScalarTransport S Y f) :
    ShapeCoefficients S Y f P R.M.A := by
  have comb z w : (fun t => R.M.A t z w) =ᶠ[𝓝 (0:ℝ)] (fun t =>
      moving O Y (jetDensity (R.F z) (R.F w)) t +
      (multiplier O Y t - 1) * moving O Y (jetEnergy (R.F z) (R.F w)) t) :=
    R.integral.mono fun t h => h z w
  have hQ z w := H.smooth _ (density_smooth (R.material z).smooth (R.material w).smooth)
  have hK z w := H.smooth _ (jetEnergy_smooth (R.material z).smooth (R.material w).smooth)
  have hρ := multiplier_smooth ho H
  have hr := multiplier_zero ho Y
  constructor
  · intro z w
    have h := (comb z w).eq_of_nhds
    rwa [(R.material z).zero_density (R.material w) ho, hr, sub_self,
      zero_mul, add_zero] at h
  · intro z w
    rw [← (operator_entry_deriv R.M.smooth z w).deriv, (comb z w).deriv_eq,
      restore_first (hQ z w) (hK z w) hρ hr, multiplier_first ho H,
      first_move ho H (R.material z) (R.material w), (R.material z).zero_energy (R.material w)]
    rfl
  · intro hmean z
    have hr1 : deriv (multiplier O Y) 0 = 0 := by rw [multiplier_first ho H, hmean, mul_zero]
    rw [matrix_second_entry R.M.smooth, (comb z z).deriv.deriv_eq,
      restore_second (hQ z z) (hK z z) hρ hr hr1, multiplier_second ho H hmean,
      second_move ho H hY (R.material z), (R.material z).zero_energy (R.material z)]
    dsimp only [Pencil.w, Pencil.v]
    ring

theorem shape_law (d : ℕ) (realize : SmoothRealization d) (move : ReynoldsFirst d) :
    ShapeLaw d := by
  intro O S Y f ho hs htan hy hf hdef hvel k P
  obtain ⟨R⟩ := realize O Y ho hs hy hdef k P
  exact ⟨R.M, R.coefficients ho hy (scalar_transport move ho hs htan hy hf hdef hvel)⟩

end Multiplicity
