-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - State the spectral frame and its two pairings independently of the change of variables.
module
public import Multiplicity.Proofs.TrialMatrix
public import Multiplicity.Proofs.MinMax

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)}

def bulk (O : Set (Space d)) (u v : Scalar d) := stiffness O u v - l2 O u v

def planeEnergy (O : Set (Space d)) (x y : Space k) : ℝ :=
  ∑ i : Fin k, eig O i.val * x i * y i

def planeMass (x y : Space k) : ℝ := ∑ i : Fin k, x i * y i

/-- A linear family of Dirichlet representatives with last vector `u`, identity mass
matrix and diagonal stiffness matrix with the first `k` eigenvalues followed by 1. -/
structure SpectralFrame (O : Set (Space d)) (k : ℕ) (u : Scalar d) where
  T : Coeff k →ₗ[ℝ] Scalar d
  last : T (lastVec k) = u
  dir : ∀ z, Dirichlet O (T z)
  energy : ∀ z w, stiffness O (T z) (T w) = planeEnergy O z.1 w.1 + z.2*w.2
  mass : ∀ z w, l2 O (T z) (T w) = planeMass z.1 w.1 + z.2*w.2

def SpectralExtension (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (k : ℕ), Domain O → Gap O k →
    ∀ u, UnitMode O 1 u → Nonempty (SpectralFrame O k u)

end Multiplicity
