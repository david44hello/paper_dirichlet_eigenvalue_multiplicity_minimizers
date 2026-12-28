-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Defs.Variation

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)}

namespace Surface
variable (S : Surface O)

def robin (w b : Scalar d) : ℝ :=
  stiffness O w w - l2 O w w + S.boundaryTerm b b

/-- The real H¹ solutions at energy one. Smoothness in the interior is used to
select classical representatives. No smooth trace is required. -/
def Stability : Prop :=
  ∀ w b, Solves O w 1 → S.Trace w b → 0 ≤ S.robin w b

/-- Classical normal derivative of a function smooth across the boundary. -/
def normal (u : Scalar d) (x : Space d) : ℝ := ⟪S.N x, grad u x⟫_ℝ

def PressureLaw (u : Scalar d) : Prop :=
  ∀ x ∈ frontier O, (S.normal u x)^2 = pressure O

def speed (k : ℕ) (f : Scalar d) : Prop :=
  ContDiff ℝ ∞ f ∧ (∫ x, f x ∂S.area) = 0 ∧
    (LocalMin O k ∨ ∀ x ∈ frontier O ∩ tsupport f, S.curved x)

/-- The speed-weighted trace of a resonant solution for a smooth normal graph. -/
def speedTrace (u f : Scalar d) (x : Space d) : ℝ := -f x * S.normal u x

end Surface
end Multiplicity
