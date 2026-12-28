-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Correct a transported test function, compute its Eulerian coefficients and its boundary energy density.
module
public import Multiplicity.Defs.Reynolds
public import Multiplicity.Proofs.StressTensor

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u w f : Scalar d} {Y : Field d}

theorem smooth_along (hY : ContDiff ℝ ∞ Y) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (along Y u) := hY.inner ℝ (grad_smooth hu)

theorem smooth_two (hY : ContDiff ℝ ∞ Y) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (eulerTwo Y u w) :=
  (smooth_along hY hw).neg.sub ((hY.inner ℝ
    (((grad_smooth hu).fderiv_right (m := ∞) (by simp)).clm_apply hY)).div_const _)

def normal_pencil (S : Surface O) (P : SpectralFrame O k u)
    (hr : ∀ z, ContDiff ℝ ∞ (P.T z)) (hz : ∀ z x, x ∈ frontier O → P.T z x = 0)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) (hY : ContDiff ℝ ∞ Y)
    (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (hb : ∀ x ∈ frontier O, w x = S.speedTrace u f x) : Pencil O k where
  T := P.T
  J := (LinearMap.snd ℝ (Space k) ℝ).smulRight (w + along Y u)
  Treg := hr
  Tzero := hz
  Jreg z := by
    change ContDiff ℝ ∞ (fun x => z.2 • (w x + along Y u x))
    exact (contDiff_const (c := z.2)).mul (hw.add (smooth_along hY hu))
  Jzero z x hx := by
    change z.2 • (w x + along Y u x) = 0
    rw [hb x hx, along, hvel x hx, real_inner_smul_left]
    unfold Surface.speedTrace Surface.normal
    ring_nf

theorem density_boundary (hc : ClassicalData S u 1) (hz : ∀ x ∈ frontier O, u x = 0)
    (v : Scalar d) (x : Space d) (hx : x ∈ frontier O) :
    density u v x = S.normal u x * S.normal v x := by
  rw [density, hc.normal x hx, real_inner_smul_left, hz x hx, zero_mul, sub_zero]
  rfl

theorem density_symm (u v : Scalar d) (x : Space d) :
    density u v x = density v u x := by
  rw [density, density, real_inner_comm, mul_comm]

theorem density_normal (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0) (hc : ClassicalData S u 1)
    (x : Space d) (hx : x ∈ frontier O) :
    S.normal (density u u) x = -2 * S.H x * (S.normal u x)^2 := by
  have h₁ := ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  have h₂ := (hu.differentiable (by simp) x).hasFDerivAt
  have hh : fderiv ℝ (density u u) x = _ := ((h₁.inner ℝ h₁).sub (h₂.mul h₂)).fderiv
  rw [S.normal_eq, hh]
  simp [fderivInnerCLM_apply, hz x hx, hc.normal x hx, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (S.N x) _, hc.nn x hx]
  ring

theorem euler_two_boundary (hc : ClassicalData S u 1)
    (hvel : ∀ x ∈ frontier O, Y x = f x • S.N x) (w : Scalar d)
    (x : Space d) (hx : x ∈ frontier O) :
    eulerTwo Y u w x = -f x * S.normal w x + S.H x * f x^2 * S.normal u x / 2 := by
  unfold eulerTwo along
  rw [hvel x hx, map_smul, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, hc.nn x hx]
  change - (f x * S.normal w x) - _ = _
  ring

theorem bulk_symm (O : Set (Space d)) (u w : Scalar d) : bulk O u w = bulk O w u := by
  unfold bulk stiffness l2
  simp_rw [show ∀ x, ⟪grad u x,grad w x⟫_ℝ = ⟪grad w x,grad u x⟫_ℝ from fun _ => real_inner_comm _ _,
    show ∀ x, u x * w x = w x * u x from fun _ => mul_comm _ _]

theorem bulk_boundary (ho : Domain O) (S : Surface O)
    (hu : ContDiff ℝ ∞ u) (he : ClassicalEquation O u 1) (hw : ContDiff ℝ ∞ w) :
    bulk O u w = ∫ x, w x * S.normal u x ∂S.area := by
  have h := green_base ho S hu hw
  have hv : (∫ x in O, w x * divField (grad u) x) = -l2 O u w := by
    rw [l2, ← integral_neg]
    apply setIntegral_congr_fun ho.1.measurableSet
    intro x hx
    change w x * Lap u x = -(u x * w x)
    rw [he x hx]
    ring
  rw [hv, ← sub_eq_add_neg] at h
  exact h

end Multiplicity
