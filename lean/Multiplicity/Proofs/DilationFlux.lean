-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Prove both dilation identities by a directional derivative calculation and a boundary flux cancellation.
module
public import Multiplicity.Proofs.Dilation

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem radial_derivative (p : Space d) (hu : ContDiff ℝ ∞ u) (x v : Space d) :
    fderiv ℝ (radialD p u) x v = ⟪v,grad u x⟫_ℝ + ⟪x-p,fderiv ℝ (grad u) x v⟫_ℝ := by
  have hh := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).inner ℝ
    (((grad_smooth hu).differentiable (by simp) x).hasFDerivAt)
  simp only [id_eq] at hh
  unfold radialD
  rw [hh.fderiv]
  simp [fderivInnerCLM_apply, add_comm]

theorem dilation_boundary (p : Space d) (hu : ContDiff ℝ ∞ u) (hz : ∀ x ∈ frontier O, u x = 0)
    (hc : ClassicalData S u 1) (hp : S.PressureLaw u)
    (x : Space d) (hx : x ∈ frontier O) :
    S.normal (dilationD p u) x + S.H x * dilationD p u x = 0 := by
  have hh := (((radial_smooth p hu).differentiable (by simp) x).hasFDerivAt.sub
    (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [S.normal_eq]
  change fderiv ℝ (radialD p u-u) x (S.N x) + S.H x * (radialD p u x-u x) = 0
  rw [hh]
  change fderiv ℝ (radialD p u) x (S.N x) - fderiv ℝ u x (S.N x) + _ = 0
  rw [radial_derivative p hu,
    hessian_normal hu hc hp x hx, ← S.normal_eq u x, hz x hx]
  change S.normal u x + _ - S.normal u x + _ = 0
  unfold radialD
  rw [hc.normal x hx, real_inner_smul_right, real_inner_smul_right]
  ring

namespace Geometry
variable (G : Geometry S)

def dilation (p : Space d) (k : ℕ) : SmoothField d :=
  ⟨dilationD p (G.F.mode k).val, (radial_smooth p (smooth_field _)).sub (smooth_field _)⟩

theorem dilation_pairing (ho : Domain O) (k : ℕ) (p : Space d)
    (E : OrthonormalBasis (Fin d) ℝ (Space d))
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (z : SmoothField d) :
    G.F.R (G.dilation p k) z = 2 * G.F.coeff k z := by
  have hu := (G.modes k).2.1
  rw [G.green ho, G.coeff, l2, ← integral_const_mul]
  have hb : (∫ x, (S.normal (G.dilation p k).val x + S.H x * (G.dilation p k).val x) *
      z.val x ∂S.area) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    change (S.normal (dilationD p _) x + S.H x * dilationD p _ x) * _ = 0
    rw [dilation_boundary p hu (G.modes k).2.2 hc hp x hx, zero_mul]
  rw [hb, add_zero]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  let u := (G.F.mode k).val
  change (-Lap (fun y => radialD p u y - u y) x - (radialD p u x-u x)) * z.val x =
    2 * (u x * z.val x)
  rw [Lap_sub (radial_smooth p hu) hu, radial_forcing p E ho hu hc.equation x hx, hc.equation x hx]
  unfold u
  ring

end Geometry
end Multiplicity
