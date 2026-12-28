-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.20 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.TraceStability
public import Multiplicity.Proofs.Quadratic
public import Multiplicity.Proofs.DirichletSpan

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Metric Set
open scoped ContDiff

variable {d m : ℕ}

/-- Countably many bi-Lipschitz images of closed balls of dimension m. -/
def thinIn (m : ℕ) (U K : Set (Space d)) : Prop :=
  ∃ A : Set (Set (Space d)), A.Countable ∧ K ⊆ ⋃₀ A ∧
    ∀ P ∈ A, P ⊆ U ∧ ∃ (φ : Space m → Space d) (r : ℝ), 0 < r ∧
      chartBounds (closedBall 0 r) φ ∧ P = φ '' closedBall 0 r

/-- Mityagin, The Zero Set of a Real Analytic Function, Claim 2 and the implicit
function charts in Claim 1. Use smaller closed coordinate balls in these charts. -/
def AnalyticZeroCover (d : ℕ) : Prop :=
  ∀ (A : Set (Space (d-1))) (f : Scalar (d-1)), IsOpen A → IsConnected A →
    AnalyticOnNhd ℝ f A → (∃ x ∈ A, f x ≠ 0) →
      thinIn (d-2) A {x ∈ A | f x = 0}

/-- A compact set covered by these patches is minus-one-null. By the density
criterion of Chandler-Wilde, Hewett and Moiola it can be avoided by global
smooth compact approximations in the ordinary H¹ norm. -/
def RemovableSets (d : ℕ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → thinIn (d-2) univ K →
    ∀ f : Scalar d, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ Z : ℕ → Scalar d, (∀ i, ContDiff ℝ ∞ (Z i) ∧ HasCompactSupport (Z i) ∧
      ∀ x ∈ K, x ∉ tsupport (Z i)) ∧
      Tendsto (fun i => appError univ f (Z i)) atTop (𝓝 0)

end Multiplicity
