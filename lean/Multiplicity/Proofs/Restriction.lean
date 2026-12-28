-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Construct a symmetric trial matrix from a static identification of the two integral pairings.
module
public import Multiplicity.Defs.Realization
public import Multiplicity.Proofs.Germs

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped ContDiff Manifold HeatDomain

/-- Agreement with the two completed forms on a family of representatives. -/
def FormIdentification {d k : ℕ} {U : Set (Space d)} (h : HeatDomain.RegularData U)
    (T : Coeff k →ₗ[ℝ] Scalar d) : Prop :=
    ∃ L : Coeff k →ₗ[ℝ] DomainH10 (𝓡 d) h.opens, ∀ z w,
      DomainH10.dirichletForm (L z) (L w) = stiffness U (T z) (T w) ∧
      ⟪DomainH10.toLpRestrict (𝓡 d) h.opens (L z),
        DomainH10.toLpRestrict (𝓡 d) h.opens (L w)⟫_ℝ = l2 U (T z) (T w)

/-- Restriction of smooth functions zero on the frontier to the completed Dirichlet
space on a bounded open set. The two forms are the usual integral pairings. -/
def ZeroTraceRestriction (d : ℕ) : Prop :=
  ∀ (U : Set (Space d)) (h : HeatDomain.RegularData U) (k : ℕ)
    (T : Coeff k →ₗ[ℝ] Scalar d), (∀ z, ContDiff ℝ ∞ (T z)) →
    (∀ z x, x ∈ frontier U → T z x = 0) →
    FormIdentification h T

variable {d k : ℕ} {U O : Set (Space d)} {Y : Field d}

theorem form_matrix {h : HeatDomain.RegularData U} {T : Coeff k →ₗ[ℝ] Scalar d}
    (hp : FormIdentification h T) (r : ℝ) :
    ∃ A : Bilin k, realTrial U r (asForm A) ∧ (∀ z w, A z w = A w z) ∧
      ∀ z w, A z w = r * stiffness U (T z) (T w) - l2 U (T z) (T w) := by
  obtain ⟨L,hL⟩ := hp
  let D := L.toContinuousLinearMap
  let E := (DomainH10.toLpRestrict (𝓡 d) h.opens).comp D
  let M : Bilin k := (innerSL ℝ).bilinearComp E E
  let A : Bilin k := r • DomainH10.dirichletForm.bilinearComp D D - M
  have hA (z w) : A z w = r * DomainH10.dirichletForm (L z) (L w) - ⟪E z,E w⟫_ℝ := rfl
  refine ⟨A,⟨h,L,fun x a => ?_⟩,fun z w => ?_,fun z w => ?_⟩
  · rw [asForm,hA,real_inner_self_eq_norm_sq]; rfl
  · rw [hA,hA,HeatDomain.energy_symm h (L z),real_inner_comm (E z)]
  · rw [hA,(hL z w).1,← (hL z w).2]; rfl

theorem restricted_matrix (hd : 2 ≤ d) (hs : ZeroTraceRestriction d)
    (hu : Domain U) (T : Coeff k →ₗ[ℝ] Scalar d) (ht : ∀ z, ContDiff ℝ ∞ (T z))
    (hz : ∀ z x, x ∈ frontier U → T z x = 0) (r : ℝ) :
    ∃ A : Bilin k, realTrial U r (asForm A) ∧ (∀ z w, A z w = A w z) ∧
      ∀ z w, A z w = r * stiffness U (T z) (T w) - l2 U (T z) (T w) := by
  exact form_matrix (hs U (regular hd hu) k T ht hz) r

/-- Entries that are C³ at zero and come from symmetric trial matrices near zero
agree there with the entries of a C³ path of symmetric bilinear forms. -/
theorem path_of_entries (O : Set (Space d)) (U : ℝ → Set (Space d))
    (a : ℝ → Coeff k → Coeff k → ℝ)
    (ha : ∀ z w, ContDiffAt ℝ 3 (fun t => a t z w) 0)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), ∃ A : Bilin k,
      realTrial (U t) (restore O (U t)) (asForm A) ∧
      (∀ z w, A z w = A w z) ∧ ∀ z w, A z w = a t z w) :
    ∃ M : MatrixPath O k realTrial U, ∀ᶠ t in 𝓝 (0:ℝ), ∀ z w, M.A t z w = a t z w := by
  obtain ⟨b,_,hb,hall⟩ := clamp_time hv
  choose B hB using hall
  have h3 : ContDiffAt ℝ 3 B 0 := by
    refine clm_smooth_at fun z => clm_smooth_at fun w => (ha z w).congr_of_eventuallyEq ?_
    filter_upwards [hb] with t ht
    exact (hB t).2.2 z w |>.trans (by rw [ht]; rfl)
  obtain ⟨c,hc,he,hC⟩ := clamp_time (h3.eventually (by simp))
  refine ⟨⟨B ∘ c, contDiff_iff_contDiffAt.mpr (fun t =>
    (hC t).comp t (hc.of_le (by simp)).contDiffAt), fun t => (hB (c t)).2.1, ?_⟩, ?_⟩
  · filter_upwards [he,hb] with t ht ht'
    simp only [Function.comp_apply,ht,id_eq]
    simpa only [ht',id_eq] using (hB t).1
  filter_upwards [he,hb] with t ht ht'
  simpa only [Function.comp_apply,ht,ht',id_eq] using (hB t).2.2

end Multiplicity
