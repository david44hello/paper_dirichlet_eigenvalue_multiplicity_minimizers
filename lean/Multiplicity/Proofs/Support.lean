-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Use supporting planes and the translated interior ball to control the normal trace on a small patch.
module
public import Multiplicity.Proofs.Critical
public import Multiplicity.Proofs.ConvexPressure

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}
    {q p e n : Space d} {r : ℝ}

theorem support_normal (ho : Domain O) (hv : Convex ℝ O) (hp : p ∈ frontier O) :
    ∃ n : Space d, ‖n‖ = 1 ∧ ∀ y ∈ O, ⟪n,y-p⟫_ℝ ≤ 0 := by
  have hn : p ∉ O := by rw [← ho.1.interior_eq]; exact hp.2
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hv ho.1 hn
  let b := (InnerProductSpace.toDual ℝ (Space d)).symm L
  have hb (y) : ⟪b,y⟫_ℝ = L y := by simp [b, ← InnerProductSpace.toDual_apply_apply]
  have hne : b ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := ho.2.2
    have ht := hL y hy
    rw [← hb,← hb,h] at ht
    simp at ht
  refine ⟨‖b‖⁻¹ • b,norm_smul_inv_norm (𝕜 := ℝ) hne,fun y hy => ?_⟩
  rw [real_inner_smul_left,inner_sub_right,hb,hb]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hL y hy).le)

theorem plane_near (hr : 0 < r) (hs : closedBall q r ⊆ O)
    {V : Set (Space d)} (hV : IsOpen V) (h : V ⊆ ball p (r/2)) :
    ∀ᵐ x ∂(S.area.restrict V), ⟪q-p,S.N x⟫_ℝ ≤ -r/2 := by
  filter_upwards [ae_restrict_mem hV.measurableSet,ae_restrict_of_ae S.unit,
    ae_restrict_of_ae S.planes] with x hx hn hp
  have h₁ := plane_gap hr hs hn hp
  have h₂ := real_inner_le_norm (S.N x) (x-p)
  rw [hn,one_mul] at h₂
  have h₃ : ‖x-p‖ < r/2 := by simpa [dist_eq_norm] using mem_ball.mp (h hx)
  rw [real_inner_comm,show q-p = q-x+(x-p) by abel,inner_add_right]
  linarith only [h₁,h₂,h₃]

theorem choose_sign {c b : ℝ} (_hc : 0 < c) (hb : b^2 = c) :
    ∃ s : ℝ, |s| = 1 ∧ s*b = -Real.sqrt c := by
  have he : |b| = Real.sqrt c := by rw [← hb,Real.sqrt_sq_eq_abs]
  rcases le_total 0 b with h|h
  · exact ⟨-1,by simp,by rw [← he,abs_of_nonneg h]; ring⟩
  exact ⟨1,by simp,by rw [← he,abs_of_nonpos h]; ring⟩

theorem patch_sign (hd : 2 ≤ d) (H : CriticalRigidity d) (ho : Domain O)
    (ha : ConvexData S u a) (hp : p ∈ frontier O)
    (hr : 0 < r) (hs : closedBall q r ⊆ O) (hsq : ∀ᵐ x ∂S.area, a x ^ 2 = pressure O) :
    ∃ (s ρ : ℝ), 0 < ρ ∧ |s| = 1 ∧
      ∀ᵐ x ∂S.area, x ∈ ball p ρ → s*a x = -Real.sqrt (pressure O) ∧
        ⟪q-p,S.N x⟫_ℝ ≤ -r/2 := by
  obtain ⟨P⟩ := ha.chart p hp (r/2) (half_pos hr)
  have hn := plane_near (S := S) hr hs P.openV P.small
  obtain ⟨b,hb,h⟩ := trace_constant H ha hr (pressure_pos hd ho) P hsq hn
  obtain ⟨s,h₁,h₂⟩ := choose_sign (pressure_pos hd ho) hb
  obtain ⟨ρ,hρ,hV⟩ := Metric.mem_nhds_iff.mp P.neigh
  refine ⟨s,ρ,hρ,h₁,?_⟩
  filter_upwards [(ae_restrict_iff' P.openV.measurableSet).mp (h.and hn)] with x hx
  intro he
  obtain ⟨heq,h'⟩ := hx (hV he)
  exact ⟨by rw [heq,h₂],h'⟩

end Multiplicity
