-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.20 - Use the compactness of the target directly when applying the nullity criterion.
module
public import Multiplicity.Proofs.LevelCover

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Metric
open scoped ContDiff

variable {d : ℕ}

theorem remove_thin (B : SobolevNullity d) : RemovableSets d := by
  intro K hK ht
  obtain ⟨A,hA,he,hp⟩ := ht
  apply B.dense K hK
  apply B.countable K hK A hA he
  intro P hP
  obtain ⟨_,φ,r,hr,hφ,rfl⟩ := hp P hP
  refine ⟨?_,B.disk φ r hr hφ⟩
  obtain ⟨C,hC,h⟩ := hφ
  have hL : LipschitzOnWith ⟨C,hC.le⟩ φ (closedBall 0 r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => (h x hx y hy).1
  exact (isCompact_closedBall _ _).image_of_continuousOn hL.continuousOn

end Multiplicity
