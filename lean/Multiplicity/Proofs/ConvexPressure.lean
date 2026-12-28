-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.InteriorJet
public import Multiplicity.Defs.Path

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}

theorem weak_tensor_integral (ho : Domain O) (hu : InteriorH1 O u)
    (Y : Field d) (hY : ContDiff ℝ ∞ Y) (he : ClassicalEquation O u 1) :
    (∫ x in O, divField (tensorField (pressure O) u Y) x) = stress O u Y := by
  let g := grad u
  let W := fun x => ⟪g x, fderiv ℝ Y x (g x)⟫_ℝ
  have h₁ := mul_div_integrable ho (integrable_ip hu.2.2 hu.2.2) hY
  have h₂ := mul_div_integrable (g := fun x => u x * u x) ho (hu.2.1.integrable_mul hu.2.1) hY
  have h₃ : IntegrableOn (fun x => pressure O * divField Y x) O volume :=
    volume_integrable ho (continuous_const.mul (div_continuous hY))
  have h₄ := (matrix_integrable ho hu.2.2 hY).const_mul (2:ℝ)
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
  rw [interior_div ho hu he hY (pressure O) hx]
  unfold sigma
  ring


def jetFlux (c : ℝ) (Y : Field d) (p : Space d × Cylinder d) : Space d :=
  (⟪p.2.2,p.2.2⟫_ℝ - p.2.1 * p.2.1 + c) • Y p.1 +
    ((-2:ℝ) * ⟪Y p.1,p.2.2⟫_ℝ) • p.2.2

theorem jetFlux_scale (c : ℝ) (Y : Field d) (x : Space d) (z : Cylinder d) (t : ℝ) :
    jetFlux c Y (x,t • z) =
      jetFlux c Y (x,0) + t^2 • (jetFlux c Y (x,z) - jetFlux c Y (x,0)) := by
  simp only [jetFlux,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,Prod.snd_zero,Prod.fst_zero,
    inner_zero_right,real_inner_smul_left,real_inner_smul_right]
  module

theorem weak_flux (ho : Domain O) (hu : InteriorH1 O u) (ha : ConvexData S u a)
    {Y : Field d} (hY : ContDiff ℝ ∞ Y) :
    stress O u Y = ∫ x, (pressure O - a x ^ 2) * ⟪S.N x,Y x⟫_ℝ ∂S.area := by
  have hf : ContDiff ℝ ∞ (jetFlux (pressure O) Y) := by
    have h₁ : ContDiff ℝ ∞ (fun p : Space d × Cylinder d => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h₂ : ContDiff ℝ ∞ (fun p : Space d × Cylinder d => p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have h₃ : ContDiff ℝ ∞ (fun p : Space d × Cylinder d => Y p.1) := hY.comp contDiff_fst
    exact ((((h₁.inner ℝ h₁).sub (h₂.mul h₂)).add contDiff_const).smul h₃).add
      ((contDiff_const.mul (h₃.inner ℝ h₁)).smul h₁)
  refine (weak_tensor_integral ho hu Y hY ha.pde).symm.trans
    ((ha.gauss _ hf (jetFlux_scale _ _)).trans ?_)
  apply integral_congr_ae
  filter_upwards [S.unit] with x hx
  simp only [jetFlux,inner_add_right,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    real_inner_self_eq_norm_sq,hx,mul_one,sq_abs,real_inner_comm (S.N x) (Y x)]
  ring

theorem deep_point (ho : Domain O) :
    ∃ q : Space d, ∃ r : ℝ, 0 < r ∧ closedBall q r ⊆ O := by
  obtain ⟨q,hq⟩ := ho.2.2
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.1.mem_nhds hq)
  exact ⟨q,r,hr,hs⟩

theorem plane_gap {q x n : Space d} {r : ℝ} (hr : 0 < r) (hs : closedBall q r ⊆ O)
    (hn : ‖n‖ = 1) (hp : ∀ y ∈ O, ⟪n,y-x⟫_ℝ ≤ 0) : ⟪n,q-x⟫_ℝ ≤ -r := by
  have hy : q + r • n ∈ closedBall q r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,
      Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have h := hp _ (hs hy)
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at h
  linarith

theorem convex_pressure (ho : Domain O) (hu : InteriorH1 O u) (ha : ConvexData S u a)
    (hst : Stationary O u) : ∀ᵐ x ∂S.area, a x ^ 2 = pressure O := by
  obtain ⟨q,r,hr,hs⟩ := deep_point ho
  let _ := S.finite
  let W := fun x => q-x
  let f := fun x => (pressure O - a x ^ 2) * ⟪S.N x,W x⟫_ℝ
  have hw : ContDiff ℝ ∞ W := contDiff_const.sub contDiff_id
  have hsq : Integrable (fun x => a x ^ 2) S.area := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm ha.square.aestronglyMeasurable).mp ha.square
  obtain ⟨C,hC⟩ := ho.2.1.isCompact_closure.exists_bound_of_continuousOn hw.continuous.continuousOn
  have h1 := (integrable_const (μ := S.area) (pressure O)).sub hsq
  have hf : Integrable f S.area := by
    refine (h1.norm.mul_const C).mono' ?_ ?_
    · exact h1.aestronglyMeasurable.mul (S.normal.aestronglyMeasurable.inner
        hw.continuous.aestronglyMeasurable)
    filter_upwards [S.support,S.unit] with x hx hu'
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (by rw [hu',one_mul]; exact hC x hx.1)) (norm_nonneg _)
  have hz : ∀ᵐ x ∂S.area, f x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    intro g hg _
    rw [← hst _ (hg.smul hw),weak_flux ho hu ha (hg.smul hw)]
    apply integral_congr_ae
    filter_upwards with x
    change g x * ((pressure O - a x ^ 2) * ⟪S.N x,W x⟫_ℝ) =
      (pressure O - a x ^ 2) * ⟪S.N x,g x • W x⟫_ℝ
    rw [real_inner_smul_right]
    ring
  filter_upwards [hz,S.unit,S.planes] with x hx hn hp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right
    ((plane_gap hr hs hn hp).trans_lt (neg_neg_of_pos hr)).ne)).symm

end Multiplicity
