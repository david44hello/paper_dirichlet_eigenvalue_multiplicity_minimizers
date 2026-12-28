-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Obtain the stress identity from transport on ridge fields and separation by plane waves.
module
public import Multiplicity.Proofs.Deform
public import Multiplicity.Proofs.MinMax
public import Multiplicity.Proofs.Variations

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff NNReal
variable {d k : ℕ} {O : Set (Space d)} {u : Scalar d}

/-- Smooth Lipschitz functions of a single height with a constant vector coefficient. -/
def RidgeField (Y : Field d) : Prop :=
  ∃ (e b : Space d) (h : ℝ → ℝ) (K : ℝ≥0), ‖e‖ = 1 ∧ ContDiff ℝ ∞ h ∧
    LipschitzWith K h ∧ Y = ridge e b h

theorem ridge_family {Y : Field d} (hr : RidgeField Y) :
    Deformation (variation Y) := by
  obtain ⟨e,b,h,K,_,hs,hl,rfl⟩ := hr
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hc : ridge e b h = L ∘ h ∘ innerSL ℝ e := rfl
  rw [hc]
  exact smooth_deformation (L.contDiff.comp (hs.comp (innerSL ℝ e).contDiff))
    (L.lipschitzWith.comp (hl.comp (innerSL ℝ e).lipschitzWith))

/-- Transport and the min–max principle force zero first variation in each admissible ridge field. -/
theorem ridge_stationary (ho : Candidate O k) (hk : Gap O k)
    {Y : Field d} (hr : RidgeField Y) (ht : Transport O k realTrial u Y) :
    stress O u Y = 0 := by
  have hf := ridge_family hr
  obtain ⟨e,b,h,_,he,_,_,rfl⟩ := hr
  exact stress_of_transport (trial_bound k) ho.1 hk.2 u _ (candidate_ridge ho e b he h hf) ht

/-- An order-one functional formed from arbitrary square-integrable scalar and vector fields.
The data need not solve an equation or be related by differentiation. -/
def pairing (O : Set (Space d)) (f : Scalar d) (v : Field d) (c : ℝ) (Y : Field d) : ℝ :=
  (∫ x in O, ⟪v x,v x⟫_ℝ * divField Y x) -
  (∫ x in O, (f x * f x) * divField Y x) +
  c * (∫ x in O, divField Y x) -
  2 * (∫ x in O, ⟪v x, fderiv ℝ Y x (v x)⟫_ℝ)

/-- Fourier uniqueness input for a distribution of order one with compact support. -/
def RidgeSeparation (d : ℕ) : Prop :=
  ∀ (U : Set (Space d)) (f : Scalar d) (v : Field d) (c : ℝ),
    Domain U → MemLp f 2 (volume.restrict U) → MemLp v 2 (volume.restrict U) →
    (∀ Y, RidgeField Y → pairing U f v c Y = 0) →
    ∀ Y, ContDiff ℝ ∞ Y → pairing U f v c Y = 0

theorem stress_identity (ho : Candidate O k) (hk : Gap O k) (hu : UnitMode O 1 u)
    (hsep : RidgeSeparation d)
    (ht : ∀ Y, RidgeField Y → Transport O k realTrial u Y) : Stationary O u := by
  exact hsep O u (grad u) (pressure O) ho.1 hu.1.1.2.1 hu.1.1.2.2
    (fun Y hr => ridge_stationary ho hk hr (ht Y hr))

end Multiplicity
