-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.20 - Establish comparisons for normal graphs in the local and convex cases.
module
public import Multiplicity.Proofs.Variations
public import Multiplicity.Proofs.Sections
public import Multiplicity.Proofs.MinMax
public import Multiplicity.Proofs.Boundary

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
namespace Surface
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

/-- A deformation with normal boundary velocity `Y x = f x • S.N x`. Unless `LocalMin O k`
holds, the deformed domains must be convex for all sufficiently small `|t|`. -/
structure Motion (S : Surface O) (k : ℕ) (f : Scalar d) where
  Y : Field d
  regular : ContDiff ℝ ∞ Y
  smooth : Deformation (variation Y)
  graph : ∀ x ∈ frontier O, Y x = f x • S.N x
  admissible : LocalMin O k ∨ ∀ᶠ t in 𝓝 (0:ℝ), Convex ℝ (variation Y t '' O)

theorem Motion.minimum {f : Scalar d} (P : Motion S k f)
    (hd : 2 ≤ d) (ho : Candidate O k) :
    ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (variation P.Y t '' O) k := by
  rcases ho with ⟨hO, ⟨_,hl⟩|⟨_,hg⟩⟩
  · exact hl _ P.smooth
  rcases P.admissible with hl|hc
  · exact hl _ P.smooth
  filter_upwards [hc, deformation_domain hO P.smooth] with t ht hh
  exact hg _ hh.1 (stack_of_convex hd ht)

end Surface
end Multiplicity
