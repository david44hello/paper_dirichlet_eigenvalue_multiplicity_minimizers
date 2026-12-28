-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Pass from the boundary stress pairing to pointwise pressure and exclude a second cutoff mode.
module
public import Multiplicity.Defs.Boundary
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)}
namespace Surface
variable (S : Surface O)

theorem normal_eq (u : Scalar d) (x : Space d) :
    S.normal u x = fderiv ℝ u x (S.N x) := by
  simp [normal, grad]

theorem normal_smooth {u : Scalar d} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (S.normal u) := by
  rw [show S.normal u = fun x => fderiv ℝ u x (S.N x) from funext (S.normal_eq u)]
  exact (hu.fderiv_right (by simp)).clm_apply S.smooth

/-- Continuous boundary functions are integrable even if the chosen smooth extension
is unbounded far away. -/
theorem integrable (ho : Domain O) {f : Scalar d} (hf : Continuous f) :
    Integrable f S.area := by
  let : IsFiniteMeasure S.area := S.finite
  have h := hf.continuousOn.integrableOn_compact (μ := S.area) ho.2.1.isCompact_closure
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem (S.support.mono fun _ hx => frontier_subset_closure hx)] at h

theorem boundary_zero (ho : Domain O) {f : Scalar d} (hf : Continuous f)
    (hz : (∫ x, f x ^ 2 ∂S.area) = 0) :
    ∀ x ∈ frontier O, f x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
    (S.integrable ho (hf.pow 2))).mp hz
  intro x hx
  by_contra hne
  have hp := S.positive {y | f y ≠ 0} (isOpen_ne_fun hf continuous_const)
    ⟨x,hne,hx⟩
  have hnull : S.area {y | f y ≠ 0} = 0 := by
    apply ae_iff.mp
    filter_upwards [hae] with y h
    change f y ^ 2 = 0 at h
    simpa using h
  exact hp.ne' hnull

/-- Integration by parts is used here only through the boundary pairing, for every
smooth test field. The choice of the field and passage to each point are explicit. -/
theorem pressure_law (ho : Domain O) (u : Scalar d) (hu : ContDiff ℝ ∞ u)
    (hst : Stationary O u)
    (hparts : ∀ Y, ContDiff ℝ ∞ Y → stress O u Y =
      ∫ x, (pressure O - (S.normal u x)^2) * ⟪S.N x,Y x⟫_ℝ ∂S.area) :
    S.PressureLaw u := by
  let f := fun x => pressure O - (S.normal u x)^2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub ((S.normal_smooth hu).pow 2)
  let Y := fun x => f x • S.N x
  have hY : ContDiff ℝ ∞ Y := hf.smul S.smooth
  have hz : (∫ x, f x^2 ∂S.area) = 0 := by
    rw [← hst Y hY, hparts Y hY]
    apply integral_congr_ae
    filter_upwards [S.support] with x hx
    change f x^2 = f x * ⟪S.N x, f x • S.N x⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx, one_pow, mul_one, sq]
  exact fun x hx => (sub_eq_zero.mp (S.boundary_zero ho hf.continuous hz x hx)).symm

/-- Two orthonormal modes and their normalized sum cannot all have the same positive
squared normal trace even at a single point. -/
theorem no_pair (hd : 2 ≤ d) (ho : Domain O) (x : Space d) (hx : x ∈ frontier O)
    (u v : Scalar d) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h1 : S.PressureLaw u) (h2 : S.PressureLaw v)
    (h3 : S.PressureLaw (fun y => (u y + v y) / Real.sqrt 2)) : False := by
  have h := h3 x hx
  have hn : S.normal (fun y => (u y + v y)/Real.sqrt 2) x =
      (S.normal u x + S.normal v x) / Real.sqrt 2 := by
    simp only [S.normal_eq]
    have hd' := (((hu.differentiable (by simp) x).hasFDerivAt.add
      (hv.differentiable (by simp) x).hasFDerivAt).const_smul (Real.sqrt 2)⁻¹).fderiv
    have heq : (fun y => (u y + v y) / Real.sqrt 2) = (Real.sqrt 2)⁻¹ • (u+v) := by
      ext y
      simp [div_eq_mul_inv, mul_comm]
    rw [heq, hd']
    simp [div_eq_mul_inv, mul_comm, mul_add]
  rw [hn, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have hmul : S.normal u x * S.normal v x = 0 := by
    linarith only [h, h1 x hx, h2 x hx]
  have hp := pressure_pos hd ho
  rcases mul_eq_zero.mp hmul with hh|hh
  · have := h1 x hx
    rw [hh] at this
    linarith
  · have := h2 x hx
    rw [hh] at this
    linarith

end Surface
end Multiplicity
