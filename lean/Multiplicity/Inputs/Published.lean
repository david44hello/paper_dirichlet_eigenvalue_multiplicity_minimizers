-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.First
public import Multiplicity.Proofs.Ridge
public import Multiplicity.Proofs.Normalize
public import Multiplicity.Defs.Geometry
public import Multiplicity.Proofs.BoundaryCalculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff

/-- Identification between completed-space weak modes with bounded representatives
and the smooth-core weak equation and zero-trace approximation used here. -/
def WeakIdentification (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (h : HeatDomain.RegularData O) (M : HeatDomain.Modes h) (l : ℕ),
    UnitMode O (eig O l) (M.φ l)

/-- Background hypotheses exposed together. Their statements, including every field
of the structures in the smooth-domain theory, are part of the conditional result. -/
structure Background (d : ℕ) : Prop where
  approximation : RidgeDensity d
  smooth : SmoothTheory d

end Multiplicity
