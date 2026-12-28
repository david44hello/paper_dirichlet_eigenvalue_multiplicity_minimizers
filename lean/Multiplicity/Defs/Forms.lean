-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Defs.Domain

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Nonnegativity on vectors annihilating all Dirichlet tests. -/
def Stable {t : ℕ → ℝ} (F : FormSpectrum V t) : Prop :=
  ∀ w, (∀ y ∈ F.dir, F.R w y = 0) → 0 ≤ F.R w w

/-- Abstract vectors `x i` and `v i` for each of `d` coordinates, with spectral sums
for their squared coefficients and products, and identities at shifted energy `e`. -/
structure ModeData {t : ℕ → ℝ} (F : FormSpectrum V t) (d : ℕ) (e : ℝ) where
  v : Fin d → V
  x : Fin d → V
  B : Fin d → ℝ
  X : Fin d → ℝ
  dir : ∀ i, x i ∈ F.dir
  deriv : ∀ i, HasSum (fun l => (F.coeff l (v i))^2) (B i)
  moment : ∀ i, HasSum (fun l => (F.coeff l (x i))^2) (X i)
  pair : ∀ i, HasSum (fun l => F.coeff l (x i) * F.coeff l (v i)) (-1/2)
  coordinate : ∀ i l, F.R (x i) (F.mode l) =
    e * F.coeff l (x i) - 2 * F.coeff l (v i)
  gradient : ∑ i, B i = 1 + e

end Multiplicity
