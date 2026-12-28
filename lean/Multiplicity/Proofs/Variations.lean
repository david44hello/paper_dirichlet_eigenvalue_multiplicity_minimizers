-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Deduce first and second variation signs from realizable trial families and their diagonal expansions.
module
public import Multiplicity.Defs.Trials
public import Multiplicity.Proofs.LowerBlock
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff

variable {d k m : ℕ} {O : Set (Space d)}
  {trial : Set (Space d) → ℝ → Form k → Prop}

theorem TrialFamily.nonnegative_direction (L : TrialFamily O k m trial)
    (hm : TrialBound d k trial) (ho : Domain O) (hk : eig O k = 1)
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (L.moving t) k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ x a, (x ≠ 0 ∨ a ≠ 0) ∧ 0 ≤ L.form t x a := by
  filter_upwards [hmin, L.valid] with t ht hv
  exact hm O (L.moving t) ho hk ht _ hv

/-- The first-order transport information, with the stiffness, volume and mass
coefficients written separately. No sign or optimality is included. -/
def Transport (O : Set (Space d)) (k : ℕ)
    (trial : Set (Space d) → ℝ → Form k → Prop) (u : Scalar d) (Y : Field d) : Prop :=
  ∃ (L : TrialFamily O k 1 trial) (C : ℝ),
    (∀ᶠ t in 𝓝 (0:ℝ), L.moving t = variation Y t '' O) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), |L.diag t - t*(energyRate O u Y + volumeRate O Y - massRate O u Y)|
      ≤ C * |t|^2

theorem stress_of_transport (hm : TrialBound d k trial) (ho : Domain O)
    (hk : eig O k = 1) (u : Scalar d) (Y : Field d) (ha : admissible O k Y)
    (htr : Transport O k trial u Y) : stress O u Y = 0 := by
  obtain ⟨L,C,hL,hdiag⟩ := htr
  have hmin : ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (L.moving t) k := by
    filter_upwards [hL, ha] with t ht ht'
    rwa [ht]
  have hnon := L.nonnegative_direction hm ho hk hmin
  have h := lower_block_min_eq_zero L.gap L.bound hnon hdiag
  unfold energyRate volumeRate massRate at h
  unfold stress
  linarith only [h]

/-- Old-domain and shell contributions, and the volume correction, before cancellation.
The variables are the half curvature integral K, the normal derivative pairing W,
the speed integral I and the bulk quadratic form Q. -/
def oldShell (t I K W Q : ℝ) : ℝ :=
  (-2*t*I + t^2*(Q + 2*(-W + K))) + (t*I + t^2*(2*W - K)) + t^2*K

theorem shell_cancel (t K W Q : ℝ) : oldShell t 0 K W Q = t^2*(Q+2*K) := by
  unfold oldShell
  ring

theorem second_sign (hm : TrialBound d k trial) (ho : Domain O)
    (hk : eig O k = 1) (L : TrialFamily O k 2 trial)
    (hmin : ∀ᶠ t in 𝓝 (0:ℝ), cost O k ≤ cost (L.moving t) k)
    (I K W Q C : ℝ) (hmean : I = 0)
    (hdiag : ∀ᶠ t in 𝓝 (0:ℝ), |L.diag t - oldShell t I K W Q| ≤ C*|t|^3) :
    0 ≤ Q+2*K := by
  apply lower_block_second_variation (D := C) L.gap L.bound
    (L.nonnegative_direction hm ho hk hmin)
  simpa only [hmean, shell_cancel] using hdiag

end Multiplicity
