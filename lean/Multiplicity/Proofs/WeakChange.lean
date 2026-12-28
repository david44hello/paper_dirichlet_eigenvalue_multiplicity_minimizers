-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Recognize the pulled integral entries by a Sobolev substitution on fixed domains.
module
public import Multiplicity.Proofs.TensorPair
public import Multiplicity.Proofs.Restriction

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d k : ℕ} {O U : Set (Space d)} {Y : Field d} {G : Cylinder d → Space d}
    {u v : Scalar d}

def precompose (T : Coeff k →ₗ[ℝ] Scalar d) (g : Field d) : Coeff k →ₗ[ℝ] Scalar d where
  toFun z := T z ∘ g
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

/-- For a finite linear family of interior-smooth Dirichlet representatives, a linear map
into the target completion realizes both integral pairings after diffeomorphic transport. -/
def SobolevSubstitution (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (e : Space d ≃ₜ Space d), Domain O → ContDiff ℝ ∞ e →
    ContDiff ℝ ∞ e.symm → ∀ (h : HeatDomain.RegularData (e '' O)) (k : ℕ)
    (T : Coeff k →ₗ[ℝ] Scalar d), (∀ z, Dirichlet O (T z)) →
      FormIdentification h (precompose T e.symm)

theorem substitution_grad (ho : Domain O) (hu : InteriorH1 O u) (hg : ContDiff ℝ ∞ G)
    {t : ℝ} (hi : ∀ x, G (t,variation Y t x) = x) {x : Space d} (hx : x ∈ O) :
    grad (u ∘ frozen G t) (variation Y t x) = transpose d (inverseSlope Y G (t,x)) (grad u x) := by
  have hs : DifferentiableAt ℝ u (frozen G t (variation Y t x)) := by
    rw [show frozen G t (variation Y t x) = x from hi x]
    exact (hu.1.contDiffAt (ho.1.mem_nhds hx)).differentiableAt (by simp)
  have h := (hs.hasFDerivAt.comp _ (inverseSlope_spatial Y hg t x)).fderiv
  rw [show frozen G t (variation Y t x) = x from hi x] at h
  apply ext_inner_right ℝ
  intro z
  rw [← grad_apply,h,ContinuousLinearMap.comp_apply,grad_apply]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

theorem substitution_energy (ho : Domain O) (hy : ContDiff ℝ ∞ Y) (hd : Deformation (variation Y))
    (hg : ContDiff ℝ ∞ G) (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ u v : Scalar d, ∀ hu : InteriorH1 O u, ∀ hv : InteriorH1 O v,
      stiffness (variation Y t '' O) (u ∘ frozen G t) (v ∘ frozen G t) =
        (stiffnessWeight hu.2.2 hv.2.2).eval (tensor Y G) t ∧
      l2 (variation Y t '' O) (u ∘ frozen G t) (v ∘ frozen G t) =
        (massWeight hu.2.1 hv.2.1).eval (jac Y) t := by
  filter_upwards [change_variables ho hy hd,hi] with t ht ht'
  intro u v hu hv
  constructor
  · rw [stiffness,ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    rw [substitution_grad ho hu hg ht' hx,substitution_grad ho hv hg ht' hx]
    let D := inverseSlope Y G (t,x)
    change jac Y (t,x) * ⟪ContinuousLinearMap.adjoint D (grad u x),transpose d D (grad v x)⟫_ℝ =
      ⟪grad u x,jac Y (t,x) • D (transpose d D (grad v x))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_right]
  · rw [l2,ht]
    apply integral_congr_ae
    filter_upwards with x
    change jac Y (t,x) * (u (G (t,variation Y t x)) * v (G (t,variation Y t x))) =
      u x * v x * jac Y (t,x)
    rw [ht',mul_comm]

end Multiplicity
