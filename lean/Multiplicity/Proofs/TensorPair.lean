-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the stiffness and mass rates of a transported weak function using its square-integrable data.
module
public import Multiplicity.Proofs.InverseJet
public import Multiplicity.Proofs.RidgeBound

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {Y : Field d} {G : Cylinder d → Space d}
    {u v : Scalar d} {g h : Field d}

def massWeight (hu : MemLp u 2 (volume.restrict O)) (hv : MemLp v 2 (volume.restrict O)) :
    Weight O ℝ where
  L x := (u x * v x) • ContinuousLinearMap.id ℝ ℝ
  m x := ‖u x * v x‖
  integ := (hu.integrable_mul hv).norm
  bound x a := by simp
  meas _ hc := (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable).mul hc.aestronglyMeasurable

def stiffnessWeight (hg : MemLp g 2 (volume.restrict O)) (hh : MemLp h 2 (volume.restrict O)) :
    Weight O (Operator d) where
  L x := (innerSL ℝ (g x)).comp (ContinuousLinearMap.apply ℝ (Space d) (h x))
  m x := ‖g x‖ * ‖h x‖
  integ := hg.norm.integrable_mul hh.norm
  bound x A := by
    change ‖⟪g x,A (h x)⟫_ℝ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (A.le_opNorm (h x)) (norm_nonneg _)).trans ?_)
    exact le_of_eq (by ring)
  meas A hA := by
    have hc : Continuous (fun p : Operator d × Space d => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hg.aestronglyMeasurable.inner (hc.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hh.aestronglyMeasurable))

theorem raw_mass_rate (ho : Domain O) (hy : ContDiff ℝ ∞ Y) (hu : InteriorH1 O u) :
    HasDerivAt ((massWeight hu.2.1 hu.2.1).eval (jac Y)) (massRate O u Y) 0 := by
  have hr (x) := (at_time_deriv (jac_smooth hy) 0 x).unique (jac_rate Y x)
  have he : (massWeight hu.2.1 hu.2.1).eval (timeD (jac Y)) 0 = massRate O u Y := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hr]
    rfl
  rw [← he]
  exact Weight.derivative _ ho (jac_smooth hy) 0

theorem tensor_rate_pair (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) (x v : Space d) :
    ⟪v,timeD (tensor Y G) (0,x) v⟫_ℝ =
      ⟪v,v⟫_ℝ * divField Y x - 2 * ⟪v,fderiv ℝ Y x v⟫_ℝ := by
  rw [(tensor_jet hy hg hi x).2]
  change ⟪v,divField Y x • v + (-fderiv ℝ Y x v -
    ContinuousLinearMap.adjoint (fderiv ℝ Y x) v)⟫_ℝ = _
  rw [inner_add_right,inner_sub_right,inner_neg_right,real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,real_inner_comm (fderiv ℝ Y x v)]
  ring

theorem raw_energy_rate (ho : Domain O) (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) (hu : InteriorH1 O u) :
    HasDerivAt ((stiffnessWeight hu.2.2 hu.2.2).eval (tensor Y G)) (energyRate O u Y) 0 := by
  have he : (stiffnessWeight hu.2.2 hu.2.2).eval (timeD (tensor Y G)) 0 = energyRate O u Y := by
    have h1 := mul_div_integrable ho (integrable_ip hu.2.2 hu.2.2) hy
    have h2 := (matrix_integrable ho hu.2.2 hy).const_mul (2:ℝ)
    rw [energyRate,← integral_const_mul, ← integral_sub h1 h2]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => tensor_rate_pair hy hg hi x (grad u x)
  rw [← he]
  exact Weight.derivative _ ho (energy_tensor_smooth hy hg) 0

end Multiplicity
