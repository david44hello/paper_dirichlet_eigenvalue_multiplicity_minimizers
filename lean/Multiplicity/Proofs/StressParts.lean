-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Use the divergence theorem on the stress tensor and separate the four volume terms.
module
public import Multiplicity.Proofs.StressTensor

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem tensor_integral (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (Y : Field d) (hY : ContDiff ℝ ∞ Y) (he : ClassicalEquation O u 1) :
    (∫ x in O, divField (tensorField (pressure O) u Y) x) = stress O u Y := by
  let g := grad u
  let W := fun x => ⟪g x, fderiv ℝ Y x (g x)⟫_ℝ
  have hg : Continuous g := (grad_smooth hu).continuous
  have hW : Continuous W := hg.inner
    ((hY.fderiv_right (m := ∞) (by simp)).continuous.clm_apply hg)
  have hd := div_continuous hY
  have hgg : Continuous (fun x => ⟪g x,g x⟫_ℝ) := hg.inner hg
  have h₁ : IntegrableOn (fun x => ⟪g x,g x⟫_ℝ * divField Y x) O volume :=
    volume_integrable ho (hgg.mul hd)
  have h₂ : IntegrableOn (fun x => u x * u x * divField Y x) O volume :=
    volume_integrable ho ((hu.continuous.mul hu.continuous).mul hd)
  have h₃ : IntegrableOn (fun x => pressure O * divField Y x) O volume :=
    volume_integrable ho (continuous_const.mul hd)
  have h₄ : IntegrableOn (fun x => 2 * W x) O volume := volume_integrable ho (continuous_const.mul hW)
  have hsum : IntegrableOn (fun x => ⟪g x,g x⟫_ℝ * divField Y x -
      u x * u x * divField Y x) O volume := h₁.sub h₂
  have ht : IntegrableOn (fun x => ⟪g x,g x⟫_ℝ * divField Y x -
      u x * u x * divField Y x + pressure O * divField Y x) O volume := hsum.add h₃
  unfold stress
  rw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_const_mul, ← integral_add hsum h₃,
    ← integral_sub ht h₄]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  dsimp only
  rw [tensor_div (pressure O) hu hY he x hx]
  unfold sigma
  ring

theorem stress_boundary (ho : Domain O) (hu : Surface.smoothEigen O 1 u)
    (hc : ClassicalData S u 1) (Y : Field d) (hY : ContDiff ℝ ∞ Y) :
    stress O u Y = ∫ x, (pressure O - (S.normal u x)^2) * ⟪S.N x,Y x⟫_ℝ ∂S.area := by
  rw [← tensor_integral ho hu.2.1 Y hY hc.equation,
    S.gauss _ (tensor_smooth (pressure O) hu.2.1 hY)]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  exact tensor_flux hu hc _ Y x hx

end Multiplicity
