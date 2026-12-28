-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Thin

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Metric TopologicalSpace
open scoped ContDiff
variable {d : ℕ}

theorem regular_thin (H : LevelCharts d) {A : Set (Space (d-1))} {f : Scalar (d-1)}
    (ho : IsOpen A) (hf : AnalyticOnNhd ℝ f A) : thinIn (d-2) A (regularZeros A f) := by
  classical
  let B := regularZeros A f
  have aux (x : Space (d-1)) : ∃ P : Set (Space (d-1)), x ∈ B →
      P ∈ 𝓝[B] x ∧ P ⊆ A ∧ ∃ (φ : Space (d-2) → Space (d-1)) (r : ℝ),
        0 < r ∧ chartBounds (closedBall 0 r) φ ∧ P = φ '' closedBall 0 r := by
    by_cases hx : x ∈ B
    · obtain ⟨φ,r,h₁,h₂,h₃,h₄⟩ := H A f ho hf x hx
      exact ⟨_,fun _ => ⟨h₄,h₃,φ,r,h₁,h₂,rfl⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose P hP using aux
  obtain ⟨U,hU,hu,hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := B) (f := P) (fun x hx => (hP x hx).1)
  refine ⟨P '' U,hu.image _,?_,?_⟩
  · rwa [sUnion_image]
  rintro _ ⟨x,hx,rfl⟩
  exact (hP x (hU hx)).2

theorem analytic_cover (H : Mityagin d) (L : LevelCharts d) : AnalyticZeroCover d := by
  intro A f ho hc hf hn
  obtain ⟨g,hg,h⟩ := H A f ho hc hf hn
  choose U hU hcov hpieces using fun i => regular_thin L ho (hg i)
  refine ⟨⋃ i, U i,countable_iUnion hU,h.trans ?_,?_⟩
  · exact iUnion_subset fun i => (hcov i).trans (sUnion_mono (subset_iUnion U i))
  intro P hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  exact hpieces i P hi

end Multiplicity
