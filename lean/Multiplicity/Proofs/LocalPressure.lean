-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Obtain pressure directly from arbitrary normal speeds without using any ridge approximation on smooth domains.
module
public import Multiplicity.Proofs.LocalStability
public import Multiplicity.Proofs.StressParts

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u f : Scalar d}

/-- For a normal field the integrated stress is a difference of two scalar fluxes. -/
theorem normal_stress (ho : Domain O) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hf : ContDiff ℝ ∞ f)
    (Y : Field d) (hs : ContDiff ℝ ∞ Y) (hy : ∀ x ∈ frontier O, Y x = f x • S.N x) :
    stress O u Y = pressure O * flux S f (fun _ => 1) - flux S f (density u u) := by
  have hi : Integrable (fun x => pressure O * (f x * 1)) S.area :=
    S.integrable ho (continuous_const.mul (hf.continuous.mul continuous_const))
  have hdu : ContDiff ℝ ∞ (density u u) :=
    ((grad_smooth hu.2.1).inner ℝ (grad_smooth hu.2.1)).sub (hu.2.1.mul hu.2.1)
  have hj : Integrable (fun x => f x * density u u x) S.area :=
    S.integrable ho (hf.continuous.mul hdu.continuous)
  rw [stress_boundary ho hu hc Y hs, flux, flux, ← integral_const_mul, ← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  rw [hy x hx, density_boundary hc hu.2.2 u x hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, S.unit _ hx]
  ring

theorem normal_stationarity (hd : 2 ≤ d) (ho : Domain O) (hsm : Smooth O) (hl : LocalMin O k)
    (hk : Gap O k) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hf : ContDiff ℝ ∞ f) (P : S.Motion k f)
    (htan : S.Tangent) (hext : SmoothExtension d) (hshape : ShapeLaw d) : stress O u P.Y = 0 := by
  obtain ⟨B,hreg,hzero⟩ := hext O k ho hsm hk u hu
  let T : Pencil O k :=
    { T := B.T, J := 0, Treg := hreg, Tzero := hzero
      Jreg := fun _ => by change ContDiff ℝ ∞ (fun _ : Space d => (0:ℝ)); exact contDiff_const
      Jzero := fun _ _ _ => rfl }
  obtain ⟨M,hM⟩ := hshape O S P.Y f ho hsm htan P.regular hf P.smooth P.graph k T
  have h0 := spectral_initial hd ho B (A := M.A) hM.initial
  have hen := (unit_energy O u ho hu.1).trans hu.1.2.2
  have ht : T.T (lastVec k) = u := B.last
  have hcross := mixed_cancellation ho hu hc hu.2.1 (T.Jreg (lastVec k))
    (T.Jzero (lastVec k)) P.regular P.graph
  have hw : T.w P.Y (lastVec k) = eulerOne P.Y u (T.J (lastVec k)) := by
    rw [Pencil.w, ht]
  have hfirst := hM.first (lastVec k) (lastVec k)
  rw [ht, hw, bulk_symm O u, hen, mul_one] at hfirst
  have hrate : deriv M.A 0 (lastVec k) (lastVec k) =
      energyRate O u P.Y + volumeRate O P.Y - massRate O u P.Y := by
    have h := normal_stress ho hu hc hf P.Y P.regular P.graph
    unfold energyRate volumeRate massRate
    unfold stress at h
    linarith only [hfirst,hcross,h]
  obtain ⟨L⟩ := matrix_first M h0 hrate
  exact stress_of_transport (trial_bound k) ho hk.2 u P.Y (hl _ P.smooth)
    (transport_of_pullback hk L)

theorem local_pressure (hd : 2 ≤ d) (ho : Domain O) (hsm : Smooth O) (hl : LocalMin O k)
    (hk : Gap O k) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (htan : S.Tangent) (hext : SmoothExtension d) (hshape : ShapeLaw d) :
    S.PressureLaw u := by
  let f := fun x => pressure O - (S.normal u x)^2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub ((S.normal_smooth hu.2.1).pow 2)
  obtain ⟨P⟩ := local_motion S ho hl f hf
  have h := normal_stationarity hd ho hsm hl hk hu hc hf P htan hext hshape
  have hz : (∫ x, f x^2 ∂S.area) = 0 := by
    rw [← h, stress_boundary ho hu hc P.Y P.regular]
    apply integral_congr_ae
    filter_upwards [S.support] with x hx
    rw [P.graph x hx, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx]
    unfold f
    ring
  exact fun x hx => (sub_eq_zero.mp (S.boundary_zero ho hf.continuous hz x hx)).symm

theorem stress_of_pressure (ho : Domain O) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (hp : S.PressureLaw u) : Stationary O u := by
  intro Y hY
  rw [stress_boundary ho hu hc Y hY]
  apply integral_eq_zero_of_ae
  filter_upwards [S.support] with x hx
  simp [hp x hx]

end Multiplicity
