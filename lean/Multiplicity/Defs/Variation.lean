-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Defs.Domain

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}

def pressure (O : Set (Space d)) : ℝ := 2 / ((d:ℝ) * volume.real O)

/-- Stress at normalized energy, split into four integrals. -/
def stress (O : Set (Space d)) (u : Scalar d) (Y : Field d) : ℝ :=
  (∫ x in O, ⟪grad u x, grad u x⟫_ℝ * divField Y x) -
  (∫ x in O, (u x * u x) * divField Y x) +
  pressure O * (∫ x in O, divField Y x) -
  2 * (∫ x in O, ⟪grad u x, fderiv ℝ Y x (grad u x)⟫_ℝ)

def Stationary (O : Set (Space d)) (u : Scalar d) : Prop :=
  ∀ Y : Field d, ContDiff ℝ ∞ Y → stress O u Y = 0

def Isotropic (O : Set (Space d)) (u : Scalar d) : Prop :=
  ∀ e : Space d, ‖e‖ = 1 → (∫ x in O, ⟪e, grad u x⟫_ℝ ^ 2) = 1/(d:ℝ)

def variation (Y : Field d) (t : ℝ) (x : Space d) : Space d := x + t • Y x

def admissible (O : Set (Space d)) (k : ℕ) (Y : Field d) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (variation Y t '' O) k

/-- Either competition class in the paper, including the domain requirement. -/
def Candidate (O : Set (Space d)) (k : ℕ) : Prop :=
  Domain O ∧ ((Smooth O ∧ LocalMin O k) ∨ (Convex ℝ O ∧ StackMin O k))

def Gap (O : Set (Space d)) (k : ℕ) : Prop := eig O (k-1) < 1 ∧ eig O k = 1

end Multiplicity
