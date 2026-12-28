-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.TestSelf

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)}

theorem grad_plus {u v : Scalar d} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (x : Space d) : grad (u+v) x = grad u x + grad v x := by
  apply ext_inner_right ℝ
  intro e
  rw [inner_add_left, ← grad_apply, ← grad_apply, ← grad_apply,
    ((hu.differentiable (by simp) x).hasFDerivAt.add (hv.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem grad_scale {u : Scalar d} (hu : ContDiff ℝ ∞ u) (r : ℝ) (x : Space d) :
    grad (r • u) x = r • grad u x := by
  apply ext_inner_right ℝ
  intro e
  rw [real_inner_smul_left, ← grad_apply, ← grad_apply,
    ((hu.differentiable (by simp) x).hasFDerivAt.const_smul r).fderiv]
  rfl

theorem appError_scale {u w : Scalar d} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (O : Set (Space d)) (r : ℝ) :
    appError O (r • u) (r • w) = r^2 * appError O u w := by
  unfold appError
  simp only [Pi.smul_apply, smul_eq_mul, grad_scale hu, grad_scale hw, ← mul_sub, ← smul_sub,
    mul_pow, norm_smul, Real.norm_eq_abs, sq_abs, integral_const_mul, mul_add]

theorem integral_sum_sq {E : Type*} [NormedAddCommGroup E]
    (ho : Domain O) {a b : Space d → E} (ha : Continuous a) (hb : Continuous b) :
    (∫ x in O, ‖a x + b x‖ ^ 2) ≤
      2 * (∫ x in O, ‖a x‖^2) + 2 * (∫ x in O, ‖b x‖^2) := by
  have h₁ : IntegrableOn (fun x => 2*‖a x‖^2) O volume :=
    volume_integrable ho (continuous_const.mul (ha.norm.pow 2))
  have h₂ : IntegrableOn (fun x => 2*‖b x‖^2) O volume :=
    volume_integrable ho (continuous_const.mul (hb.norm.pow 2))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂]
  apply integral_mono (volume_integrable ho ((ha.add hb).norm.pow 2)) (h₁.add h₂)
  intro x
  change ‖a x + b x‖^2 ≤ 2 * ‖a x‖^2 + 2 * ‖b x‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖a x‖-‖b x‖)])

theorem appError_add (ho : Domain O) {u v w z : Scalar d} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    appError O (u+v) (w+z) ≤ 2*appError O u w + 2*appError O v z := by
  have h1 := integral_sum_sq ho (hu.continuous.sub hw.continuous) (hv.continuous.sub hz.continuous)
  have h2 := integral_sum_sq ho ((grad_smooth hu).continuous.sub (grad_smooth hw).continuous)
    ((grad_smooth hv).continuous.sub (grad_smooth hz).continuous)
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h1 h2
  have hc {E : Type} [AddCommGroup E] (a b c d : E) : a+b-(c+d) = (a-c)+(b-d) := by abel
  unfold appError
  simp only [Pi.add_apply, grad_plus hu hv, grad_plus hw hz, hc]
  linarith only [h1,h2]

namespace Geometry
variable {S : Surface O}

def dirSpace (G : Geometry S) (ho : Domain O) : Submodule ℝ (SmoothField d) where
  carrier := {v | Dirichlet O v.val}
  zero_mem' := by
    refine ⟨G.h1 0, fun ε hε => ⟨0,(trials O).zero_mem, ?_⟩⟩
    change appError O 0 0 < ε
    simpa [appError]
  add_mem' := by
    rintro u v ⟨_,hu⟩ ⟨_,hv⟩
    refine ⟨G.h1 _, fun ε hε => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hu (ε/4) (by positivity)
    obtain ⟨z,hz,hz'⟩ := hv (ε/4) (by positivity)
    refine ⟨w+z, (trials O).add_mem hw hz, ?_⟩
    change appError O u.val w < ε/4 at hw'
    change appError O v.val z < ε/4 at hz'
    exact (appError_add ho (smooth_field u) (smooth_field v) hw.1 hz.1).trans_lt
      (by linarith)
  smul_mem' := by
    rintro r u ⟨_,hu⟩
    refine ⟨G.h1 _, fun ε hε => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hu (ε/(r^2+1)) (by positivity)
    refine ⟨r • w,(trials O).smul_mem r hw, ?_⟩
    change appError O (r • u.val) (r • w) < ε
    change appError O u.val w < ε/(r^2+1) at hw'
    rw [appError_scale (smooth_field u) hw.1]
    have hn : 0 ≤ appError O u.val w := add_nonneg
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    rw [lt_div_iff₀ (by positivity : 0 < r^2+1)] at hw'
    linarith

end Geometry
end Multiplicity
