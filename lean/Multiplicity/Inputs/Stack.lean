-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.30 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Dense
public import Multiplicity.Proofs.Nullity
public import Multiplicity.Proofs.SignedPatch

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace

structure StackInputs (d : ℕ) : Prop extends TrialSteps d where
  geometry : GeometryInputs d

variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

theorem Geometry.stack_stable (G : Geometry S) (hd : 2 ≤ d) (ho : Candidate O k)
    (hv : Convex ℝ O) (ha : AnalyticBoundary O) (hk : Gap O k)
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (htan : S.Tangent) (hext : SmoothExtension d) (hshape : ShapeLaw d)
    (hf : Fredholm G.F k) (A : GeometryInputs d) : Stable G.F := by
  have hs := analytic_smooth ha
  obtain ⟨hK,hthin⟩ := flat_cover hd A.curvature A.maximum (analytic_cover A.mityagin A.levels) ho.1 hv ha S
  exact G.stable_away hd ho hs (Or.inr ⟨hv,ha⟩) hk hc hp htan hext hshape
    (normal_motion A.tietze (positive_chart A.distance)) hf (G.dense_away (remove_thin A.nullity) A.pairings hK hthin ho.1 hs)

end Multiplicity
