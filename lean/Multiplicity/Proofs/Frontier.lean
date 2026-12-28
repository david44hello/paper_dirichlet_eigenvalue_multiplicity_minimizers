-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Obtain connectedness of the convex boundary by transporting the unit sphere.
module

public import Multiplicity.Defs.Domain

@[expose] public noncomputable section
namespace Multiplicity

open Set

theorem connected_boundary {d : ℕ} {O : Set (Space d)}
    (hd : 2 ≤ d) (ho : Domain O) (hv : Convex ℝ O) :
    IsPreconnected (frontier O) := by
  have hi : (interior O).Nonempty := by
    rw [ho.1.interior_eq]
    exact ho.2.2
  obtain ⟨e, _, _, he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi ho.2.1
  have hr : 1 < Module.rank ℝ (Space d) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    unfold Space
    rw [finrank_euclideanSpace_fin]
    exact hd
  rw [← e.isPreconnected_image, he]
  exact isPreconnected_sphere hr 0 1

end Multiplicity
