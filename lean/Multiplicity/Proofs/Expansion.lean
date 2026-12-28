-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Control the entire lower block using a uniform Taylor estimate on a finite-dimensional subspace.
module
public import Multiplicity.Proofs.Variations

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {d k : ℕ} {O : Set (Space d)} {trial : Set (Space d) → ℝ → Form k → Prop}

/-- The first-order expansion bounds `lower x` and `mixed x` in absolute value by
`C * ‖x‖^2` and `C * ‖x‖`, respectively. Near zero the Taylor error is at most
`C * |t|^2 * (‖x‖^2 + a^2)` uniformly in the coefficients `x` and `a`. -/
structure Pullback (O : Set (Space d)) (k : ℕ) (trial : Set (Space d) → ℝ → Form k → Prop)
    (u : Scalar d) (Y : Field d) where
  f : ℝ → Form k
  initial : Space k → ℝ
  lower : Space k → ℝ
  mixed : Space k → ℝ
  C : ℝ
  pos : 0 ≤ C
  lower0 : ∀ x, initial x ≤ -(1 - eig O (k-1))*‖x‖^2
  lower1 : ∀ x, |lower x| ≤ C*‖x‖^2
  cross : ∀ x, |mixed x| ≤ C*‖x‖
  valid : ∀ᶠ t in 𝓝 (0:ℝ), trial (variation Y t '' O)
    (restore O (variation Y t '' O)) (f t)
  taylor : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x a, |f t x a -
    (initial x + t*(lower x + 2*mixed x*a +
      (energyRate O u Y + volumeRate O Y - massRate O u Y)*a^2))| ≤
      C * |t|^2 * (‖x‖^2 + a^2)

theorem transport_of_pullback {u : Scalar d} {Y : Field d} (hk : Gap O k)
    (P : Pullback O k trial u Y) : Transport O k trial u Y := by
  let A := energyRate O u Y + volumeRate O Y - massRate O u Y
  let diag := fun t : ℝ => t*A + P.C*|t|^2
  let δ := (1-eig O (k-1))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hk.1)
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), |t| * P.C + P.C*|t|^2 < δ :=
    (isOpen_lt (by fun_prop : Continuous (fun t : ℝ => |t| * P.C + P.C*|t|^2))
      continuous_const).mem_nhds (by simpa using hd)
  have hbound : ∀ᶠ t in 𝓝 (0:ℝ), ∀ (x : Space k) (a : ℝ),
      P.f t x a ≤ -δ*‖x‖^2 + 2*P.C*|t|^1*‖x‖*|a| + diag t*a^2 := by
    filter_upwards [hsmall, P.taylor] with t ht h
    intro x a
    have h₁ : t * P.lower x ≤ |t| * (P.C*‖x‖^2) := (le_abs_self (t * P.lower x)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (P.lower1 x) (abs_nonneg t))
    have h₂ : t*P.mixed x*a ≤ |t| * (P.C*‖x‖)*|a| := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      gcongr
      exact P.cross x
    have h₃ := mul_le_mul_of_nonneg_right ht.le (sq_nonneg ‖x‖)
    have hh := (abs_le.mp (h x a)).2
    unfold diag A
    unfold δ at *
    linarith only [P.lower0 x, h₁, h₂, h₃, hh]
  refine ⟨⟨fun t => variation Y t '' O, P.f, diag, δ, P.C, hd, P.valid, hbound⟩,
    P.C, Eventually.of_forall (fun _ => rfl), Eventually.of_forall ?_⟩
  intro t
  change |t*A + P.C*|t|^2 - t*A| ≤ P.C*|t|^2
  rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg P.pos (sq_nonneg _))]

end Multiplicity
