-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Apply connectedness of the convex frontier before exhausting the flat set by compact charts.
module
public import Multiplicity.Proofs.Curvature
public import Multiplicity.Proofs.Frontier

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Metric Set
variable {d m n : ℕ} {O U K E : Set (Space d)} {S : Surface O}

theorem chartBounds.comp {A : Set (Space m)} {φ : Space m → Space d} {ψ : Space d → Space n}
    (hg : chartBounds U ψ) (hf : chartBounds A φ) (h : φ '' A ⊆ U) :
    chartBounds A (ψ ∘ φ) := by
  obtain ⟨C,hC,h₁⟩ := hg
  obtain ⟨D,hD,h₂⟩ := hf
  refine ⟨C*D,mul_pos hC hD,fun x hx y hy => ?_⟩
  obtain ⟨h₃,h₄⟩ := h₁ _ (h (mem_image_of_mem _ hx)) _ (h (mem_image_of_mem _ hy))
  obtain ⟨h₅,h₆⟩ := h₂ x hx y hy
  constructor
  · rw [mul_assoc]
    exact h₃.trans (mul_le_mul_of_nonneg_left h₅ hC.le)
  rw [mul_comm C D,mul_assoc]
  exact h₆.trans (mul_le_mul_of_nonneg_left h₄ hD.le)

theorem thinIn.mono (h : thinIn m U K) (he : E ⊆ K) : thinIn m U E := by
  obtain ⟨A,hA,hK,h⟩ := h
  exact ⟨A,hA,he.trans hK,h⟩

theorem thinIn.union (hk : thinIn m U K) (he : thinIn m U E) : thinIn m U (K ∪ E) := by
  obtain ⟨A,hA,hK,h⟩ := hk
  obtain ⟨B,hB,hE,h'⟩ := he
  refine ⟨A ∪ B,hA.union hB,?_,fun P hp => hp.elim (h P) (h' P)⟩
  rw [sUnion_union]
  exact union_subset_union hK hE

theorem thinIn.image (hk : thinIn m U K) {φ : Space d → Space n} (hc : chartBounds U φ) :
    thinIn m univ (φ '' K) := by
  obtain ⟨A,hA,hK,h⟩ := hk
  refine ⟨(φ '' ·) '' A,hA.image _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨P,hp,hx⟩ := hK hx
    exact mem_sUnion_of_mem (mem_image_of_mem φ hx) (mem_image_of_mem _ hp)
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨h₁,ψ,r,hr,hψ,rfl⟩ := h P hp
  exact ⟨subset_univ _,φ ∘ ψ,r,hr,hc.comp hψ h₁,image_image _ _ _⟩

theorem flat_cover (hd : 2 ≤ d) (A : CurvatureCharts d) (M : BoundaryMaximum d)
    (Z : AnalyticZeroCover d) (ho : Domain O) (hv : Convex ℝ O) (ha : AnalyticBoundary O)
    (S : Surface O) : IsCompact (flatSet S) ∧ thinIn (d-2) univ (flatSet S) := by
  have hc := connected_boundary hd ho hv
  obtain ⟨g,hg,hzero,atlas⟩ := A O S ho hv ha
  obtain ⟨q,hq,hq'⟩ := curved_point hd M ho (analytic_smooth ha) S
  have hne : ∃ x ∈ frontier O, g x ≠ 0 := ⟨q,hq,fun h => ((hzero q hq).mp h) hq'⟩
  have hcompact : IsCompact (flatSet S) := by
    have he : flatSet S = frontier O ∩ g ⁻¹' {0} := by
      ext x
      exact and_congr_right fun h => (hzero x h).symm
    rw [he]
    exact (ho.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).inter_right
      (isClosed_singleton.preimage hg)
  refine ⟨hcompact,hcompact.induction_on ?_ (fun _ _ h hh => hh.mono h)
    (fun _ _ h₁ h₂ => h₁.union h₂) ?_⟩
  · exact ⟨∅,countable_empty,empty_subset _,fun _ h => h.elim⟩
  intro p hp
  obtain ⟨C⟩ := atlas p hp.1
  have hz := Z C.A _ C.openA C.connected C.analytic (nontrivial_on_chart hc atlas hne hp.1 C)
  refine ⟨flatSet S ∩ C.V,inter_mem_nhdsWithin _ (C.openV.mem_nhds C.center),
    (hz.image C.bounds).mono ?_⟩
  rintro x ⟨hx',hx⟩
  obtain ⟨z,hz,rfl⟩ := (show x ∈ C.φ '' C.A by rw [C.onto]; exact ⟨hx'.1,hx⟩)
  exact ⟨z,⟨hz,(hzero _ hx'.1).mpr hx'.2⟩,rfl⟩

end Multiplicity
