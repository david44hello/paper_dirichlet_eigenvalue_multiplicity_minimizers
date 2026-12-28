-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Describe first and second order information about families of Dirichlet trial forms.
module
public import Multiplicity.Defs.Variation

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology MeasureTheory
open scoped BigOperators InnerProductSpace


variable {d : ℕ}

abbrev Form (k : ℕ) := Space k → ℝ → ℝ

/-- Relative stiffness multiplier for rank cost at a fixed reference domain. -/
def restore (O U : Set (Space d)) : ℝ :=
  volume.real U ^ ((2:ℝ)/d) / volume.real O ^ ((2:ℝ)/d)

/-- Trial functions of `k + 1` real coordinates. Near zero, `trial` holds and `form t x a`
is bounded above by `-δ * ‖x‖^2 + 2 * C * |t|^m * ‖x‖ * |a| + diag t * a^2`. -/
structure TrialFamily (O : Set (Space d)) (k m : ℕ)
    (trial : Set (Space d) → ℝ → Form k → Prop) where
  moving : ℝ → Set (Space d)
  form : ℝ → Form k
  diag : ℝ → ℝ
  δ : ℝ
  C : ℝ
  gap : 0 < δ
  valid : ∀ᶠ t in 𝓝 (0:ℝ), trial (moving t) (restore O (moving t)) (form t)
  bound : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x a, form t x a ≤
    -δ*‖x‖^2 + 2*C*|t|^m*‖x‖*|a| + diag t*a^2

/-- The min–max consequence needed on a deformed domain, including the relative volume. -/
def TrialBound (d k : ℕ) (trial : Set (Space d) → ℝ → Form k → Prop) : Prop :=
  ∀ O U : Set (Space d), Domain O → eig O k = 1 → cost O k ≤ cost U k →
    ∀ f, trial U (restore O U) f → ∃ x a, (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ f x a

/-- The three first-order coefficients before the stiffness multiplier and mass are combined. -/
def massRate (O : Set (Space d)) (u : Scalar d) (Y : Field d) : ℝ :=
  ∫ x in O, (u x * u x) * divField Y x

def energyRate (O : Set (Space d)) (u : Scalar d) (Y : Field d) : ℝ :=
  (∫ x in O, ⟪grad u x, grad u x⟫_ℝ * divField Y x) -
  2 * (∫ x in O, ⟪grad u x, fderiv ℝ Y x (grad u x)⟫_ℝ)

def volumeRate (O : Set (Space d)) (Y : Field d) : ℝ :=
  pressure O * (∫ x in O, divField Y x)

end Multiplicity
