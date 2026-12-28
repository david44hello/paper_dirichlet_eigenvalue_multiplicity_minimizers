-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Close the smooth-core Dirichlet space under linear combinations using estimates on the open set.
module
public import Multiplicity.Proofs.DirichletSpan

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u v : Scalar d}

theorem InteriorH1.diff (hu : InteriorH1 O u) (ho : Domain O) {x} (hx : x ∈ O) :
    DifferentiableAt ℝ u x :=
  (hu.1.contDiffAt (ho.1.mem_nhds hx)).differentiableAt (by simp)

theorem InteriorH1.grad_add (hu : InteriorH1 O u) (hv : InteriorH1 O v) (ho : Domain O) :
    grad (u+v) =ᵐ[volume.restrict O] (grad u + grad v) := by
  filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
  apply ext_inner_right ℝ
  intro e
  rw [Pi.add_apply,inner_add_left,← grad_apply,← grad_apply,← grad_apply,
    ((hu.diff ho hx).hasFDerivAt.add (hv.diff ho hx).hasFDerivAt).fderiv]
  rfl

theorem InteriorH1.grad_smul (hu : InteriorH1 O u) (ho : Domain O) (a : ℝ) :
    grad (a • u) =ᵐ[volume.restrict O] a • grad u := by
  filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
  apply ext_inner_right ℝ
  intro e
  rw [Pi.smul_apply,real_inner_smul_left,← grad_apply,← grad_apply,
    ((hu.diff ho hx).hasFDerivAt.const_smul a).fderiv]
  rfl

theorem InteriorH1.add (hu : InteriorH1 O u) (hv : InteriorH1 O v) (ho : Domain O) :
    InteriorH1 O (u+v) :=
  ⟨hu.1.add hv.1,hu.2.1.add hv.2.1,(hu.2.2.add hv.2.2).ae_eq (hu.grad_add hv ho).symm⟩

theorem InteriorH1.scale (hu : InteriorH1 O u) (ho : Domain O) (a : ℝ) :
    InteriorH1 O (a • u) :=
  ⟨contDiffOn_const.smul hu.1,hu.2.1.const_smul a,(hu.2.2.const_smul a).ae_eq
    (hu.grad_smul ho a).symm⟩

theorem smooth_h1 (ho : Domain O) (hu : ContDiff ℝ ∞ u) : InteriorH1 O u :=
  ⟨hu.contDiffOn,continuous_L2 ho hu.continuous, continuous_L2 ho (grad_smooth hu).continuous⟩

theorem error_add_bound {E : Type*} [NormedAddCommGroup E] {a b : Space d → E}
    {μ : Measure (Space d)} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    (∫ x, ‖a x+b x‖^2 ∂μ) ≤ 2*(∫ x, ‖a x‖^2 ∂μ) + 2*(∫ x, ‖b x‖^2 ∂μ) := by
  have h₁ := ((memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha).const_mul (2:ℝ)
  have h₂ := ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb).const_mul (2:ℝ)
  have h₃ := (memLp_two_iff_integrable_sq_norm (ha.add hb).aestronglyMeasurable).mp (ha.add hb)
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  apply integral_mono h₃ (h₁.add h₂)
  intro x
  change ‖a x+b x‖^2 ≤ 2*‖a x‖^2 + 2*‖b x‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖a x‖-‖b x‖)])

theorem error_sum (ho : Domain O) {w z : Scalar d} (hu : InteriorH1 O u)
    (hv : InteriorH1 O v) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z) :
    appError O (u+v) (w+z) ≤ 2*appError O u w + 2*appError O v z := by
  have h₁ := error_add_bound (hu.2.1.sub (smooth_h1 ho hw).2.1)
    (hv.2.1.sub (smooth_h1 ho hz).2.1)
  have h₂ := error_add_bound (hu.2.2.sub (smooth_h1 ho hw).2.2)
    (hv.2.2.sub (smooth_h1 ho hz).2.2)
  have he : (∫ x in O, ‖grad (u+v) x - grad (w+z) x‖^2) =
      ∫ x in O, ‖grad u x - grad w x + (grad v x - grad z x)‖^2 := by
    apply integral_congr_ae
    filter_upwards [hu.grad_add hv ho] with x hx
    rw [hx,Pi.add_apply,grad_plus hw hz,add_sub_add_comm]
  simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] at h₁ h₂
  unfold appError
  rw [he]
  simp only [Pi.add_apply,add_sub_add_comm]
  linarith only [h₁,h₂]

theorem error_scale (ho : Domain O) {w : Scalar d} (hu : InteriorH1 O u)
    (hw : ContDiff ℝ ∞ w) (a : ℝ) :
    appError O (a • u) (a • w) = a^2 * appError O u w := by
  unfold appError
  rw [mul_add,← integral_const_mul,← integral_const_mul]
  apply congrArg₂ (· + ·)
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow]
  apply integral_congr_ae
  filter_upwards [hu.grad_smul ho a] with x hx
  rw [hx,Pi.smul_apply,grad_scale hw,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

def energySpace (ho : Domain O) : Submodule ℝ (Scalar d) where
  carrier := {v | Dirichlet O v}
  zero_mem' := by
    refine ⟨smooth_h1 ho (trials O).zero_mem.1,fun ε hε => ⟨0,(trials O).zero_mem,?_⟩⟩
    change appError O 0 0 < ε
    simpa [appError]
  add_mem' := by
    rintro u v ⟨h₁,hu⟩ ⟨h₂,hv⟩
    refine ⟨h₁.add h₂ ho,fun ε hε => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hu (ε/4) (by positivity)
    obtain ⟨z,hz,hz'⟩ := hv (ε/4) (by positivity)
    refine ⟨w+z,(trials O).add_mem hw hz,?_⟩
    exact (error_sum ho h₁ h₂ hw.1 hz.1).trans_lt
      (by unfold appError; linarith only [hw',hz'])
  smul_mem' := by
    rintro r u ⟨h₁,hu⟩
    refine ⟨h₁.scale ho r,fun ε hε => ?_⟩
    obtain ⟨w,hw,hw'⟩ := hu (ε/(r^2+1)) (by positivity)
    refine ⟨r • w,(trials O).smul_mem r hw,?_⟩
    change appError O (r • u) (r • w) < ε
    change appError O u w < ε/(r^2+1) at hw'
    rw [error_scale ho h₁ hw.1]
    have hn : 0 ≤ appError O u w := add_nonneg
      (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    rw [lt_div_iff₀ (by positivity : 0 < r^2+1)] at hw'
    linarith only [hn,hw']

end Multiplicity
