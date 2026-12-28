-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.70 - Retain the general motion lemma as a defined interface and the two Sobolev inputs.
module
public import Multiplicity.Inputs.Published
public import Multiplicity.Proofs.Expansion
public import Multiplicity.Proofs.Stability
public import Multiplicity.Defs.Tests
public import Multiplicity.Defs.Reynolds
public import Multiplicity.Proofs.Restriction
public import Multiplicity.Proofs.WeakChange

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff

/-- The smooth local problem and the analytic convex problem permit different speeds. -/
def Regime {d : ℕ} (O : Set (Space d)) (k : ℕ) : Prop :=
  LocalMin O k ∨ Convex ℝ O ∧ AnalyticBoundary O

/-- Realization of normal graphs, including preservation of convexity for
speeds supported away from the zero-curvature set. -/
def MotionStep (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O) (k : ℕ), Domain O → Smooth O → Regime O k →
    ∀ f, S.speed k f → Nonempty (S.Motion k f)

/-- Inputs for transport on finite-dimensional subspaces and for unrestricted smooth
Dirichlet pencils. These do not include signs of variations or optimality. -/
structure TrialSteps (d : ℕ) : Prop where
  substitution : SobolevSubstitution d
  restriction : ZeroTraceRestriction d

end Multiplicity
