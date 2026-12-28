-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Realize trial families in the completed Dirichlet form domain and use a dimension argument.
module
public import Multiplicity.Proofs.Spectrum
public import Multiplicity.Proofs.Isotropy
public import Multiplicity.Defs.Trials

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold HeatDomain

variable {d k : ℕ}

/-- The value of f is the restored energy minus the unscaled mass on a linear family
of Dirichlet trials. Injectivity is unnecessary for the lower bound. -/
def realTrial (U : Set (Space d)) (r : ℝ) (f : Form k) : Prop :=
  ∃ h : HeatDomain.RegularData U,
    ∃ T : (Space k × ℝ) →ₗ[ℝ] DomainH10 (𝓡 d) h.opens,
    ∀ x a, f x a = r * DomainH10.dirichletForm (T (x,a)) (T (x,a)) -
      ‖DomainH10.toLpRestrict (𝓡 d) h.opens (T (x,a))‖ ^ 2

theorem restored_le (O U : Set (Space d)) (ho : Domain O) (hk : eig O k = 1)
    (hle : cost O k ≤ cost U k) : 1 ≤ restore O U * eig U k := by
  unfold restore
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos (volume_pos ho) _), one_mul]
  unfold cost at hle
  rwa [hk, mul_one] at hle

theorem trial_bound (k : ℕ) : TrialBound d k realTrial := by
  rintro O U ho hk hle f ⟨h,T,hf⟩
  obtain ⟨M⟩ := HeatDomain.modes_exist h
  have hm := (HeatDomain.bounded_identification h).2.1
  have hdim : Module.finrank ℝ (Space k × ℝ) = k+1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  obtain ⟨⟨x,a⟩,hne,hr⟩ :=
    HeatDomain.exists_form_lower_of_finrank
      (B := DomainH10.dirichletForm) (J := DomainH10.toLpRestrict (𝓡 d) h.opens)
      (b := M.b) (u := M.u) (HeatDomain.energy_symm h)
      DomainH10.dirichletForm_self_nonneg hm M.values M.weak T hdim
  refine ⟨x,a, ?_, ?_⟩
  · by_contra! hh
    exact hne (Prod.ext hh.1 hh.2)
  rw [hf, sub_nonneg]
  have hlow := restored_le O U ho hk hle
  rw [eig_eq] at hlow
  have hpos : 0 ≤ restore O U := by unfold restore; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hpos)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hlow

end Multiplicity
