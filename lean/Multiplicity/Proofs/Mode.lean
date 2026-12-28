-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Jet

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u v : Scalar d}

theorem derivative_eq {a : ℝ} (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (he : ClassicalEquation O u a) (e : Space d) :
    ClassicalEquation O (partialD e u) a := by
  intro x hx
  have h : Lap u =ᶠ[𝓝 x] fun y => -a * u y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ O from ho.1.mem_nhds hx).mono fun y hy => he y hy
  have hd := ((hu.differentiable (by simp) x).hasFDerivAt.const_smul (-a)).fderiv
  rw [Lap_partial e hu, h.fderiv_eq, partial_eq]
  change fderiv ℝ ((-a) • u) x e = _
  rw [hd]
  rfl

theorem product_eq {a : ℝ} (hu : ContDiff ℝ ∞ u) (he : ClassicalEquation O u a)
    (e p : Space d) (x : Space d) (hx : x ∈ O) :
    -Lap (fun y => axis p e y * u y) x - axis p e x * u x =
      (a-1) * (axis p e x * u x) - 2 * partialD e u x := by
  rw [Lap_mul (axis_smooth _ _) hu, Lap_axis, he _ hx, axis_grad]
  unfold partialD
  ring

/-- Integrate a directional derivative of a product vanishing on the frontier. -/
theorem field_parts (ho : Domain O) (S : Surface O) (e : Space d)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hz : ∀ x ∈ frontier O, u x = 0) :
    l2 O u (partialD e v) = -l2 O v (partialD e u) := by
  have h0 : divField (fun _ => e) = 0 := by ext; simp [divField]
  have hh := S.gauss (fun y => (u y * v y) • e) ((hu.mul hv).smul contDiff_const)
  have hb : (∫ x, ⟪S.N x,(u x * v x) • e⟫_ℝ ∂S.area) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [hz x hx]
  rw [hb] at hh
  have hi : (∫ x in O, u x * partialD e v x + v x * partialD e u x) = 0 := by
    rw [← hh]
    apply integral_congr_ae
    filter_upwards with x
    rw [div_product (Y := fun _ => e) (f := fun z => u z * v z) (hu.mul hv) contDiff_const,
      h0, Pi.zero_apply, mul_zero, zero_add, grad_product hu hv,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [partialD, real_inner_comm e _]
  have i1 : IntegrableOn (fun x => u x * partialD e v x) O volume :=
    volume_integrable ho (hu.continuous.mul (partial_smooth e hv).continuous)
  have i2 : IntegrableOn (fun x => v x * partialD e u x) O volume :=
    volume_integrable ho (hv.continuous.mul (partial_smooth e hu).continuous)
  rw [integral_add i1 i2] at hi
  exact eq_neg_of_add_eq_zero_left hi

theorem coord_mixed (ho : Domain O) (S : Surface O) (e p : Space d)
    (he : ‖e‖ = 1) (hu : ContDiff ℝ ∞ u) (hz : ∀ x ∈ frontier O, u x = 0)
    (hm : l2 O u u = 1) :
    l2 O (fun x => axis p e x * u x) (partialD e u) = -1/2 := by
  have ht := field_parts ho S e hu (v := fun x => axis p e x * u x)
    ((axis_smooth p e).mul hu) hz
  have hp (x : Space d) :
      u x * partialD e (fun y => axis p e y * u y) x =
        axis p e x * u x * partialD e u x + u x * u x := by
    unfold partialD
    rw [grad_product (axis_smooth p e) hu, axis_grad, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have h1 : IntegrableOn (fun x => axis p e x * u x * partialD e u x) O volume :=
    volume_integrable ho (((axis_smooth p e).mul hu).continuous.mul (partial_smooth e hu).continuous)
  have h2 : IntegrableOn (fun x => u x * u x) O volume :=
    volume_integrable ho (hu.continuous.mul hu.continuous)
  unfold l2 at *
  simp_rw [hp] at ht
  rw [integral_add h1 h2, hm] at ht
  linarith

namespace Geometry
variable (G : Geometry S)

theorem project (ho : Domain O) (w : SmoothField d) (l : ℕ) :
    G.F.R w (G.F.mode l) = ∫ x in O, (-Lap w.val x - w.val x) * (G.F.mode l).val x := by
  have h := G.green ho w (G.F.mode l)
  have hb : (∫ x, (S.normal w.val x + S.H x * w.val x) * (G.F.mode l).val x ∂S.area) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp only [(G.modes l).2.2 x hx, mul_zero, Pi.zero_apply]
  rw [hb, add_zero] at h
  exact h

theorem project_eigen (ho : Domain O) (w : SmoothField d) (l : ℕ) {a : ℝ}
    (he : ClassicalEquation O w.val a) :
    G.F.R w (G.F.mode l) = (a-1) * G.F.coeff l w := by
  rw [G.project ho, G.coeff, l2, ← integral_const_mul]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  dsimp only
  rw [he x hx]
  ring

end Geometry
end Multiplicity
