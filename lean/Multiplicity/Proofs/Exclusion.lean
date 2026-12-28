-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Join the directional and conformal tests for an isolated cutoff in every dimension at least two.
module
public import Multiplicity.Proofs.Conformal

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ}
  {d j : ℕ} {p : ℝ} {F : FormSpectrum V t}

/-- Spatial derivatives at the previous eigenvalue and the dilation at the cutoff.
Coordinate zero follows the vector of derivative pairings, with any frame allowed if it vanishes. -/
structure TestData {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ}
    (F : FormSpectrum V t) (d j : ℕ) (p : ℝ) where
  prev : ModeData F d (-p)
  top : ModeData F d 0
  iso : ∀ i, top.B i = 1/(d:ℝ)
  parts : ∀ i, F.coeff (j-1) (top.v i) = -F.coeff j (prev.v i)
  axis : ∀ i : Fin d, i.val ≠ 0 → F.coeff j (prev.v i) = 0
  D : V
  dilation : ∀ z, F.R D z = 2 * F.coeff j z
  partsD : F.coeff j D = -((d:ℝ)+2)/2
  deriv : ∀ i l, F.R (prev.v i) (F.mode l) = -p * F.coeff l (prev.v i)
  trace : ∑ i, F.R (prev.v i) (prev.v i) = -p * (1-p)
  center : d = 2 → ∀ i, F.coeff j (top.x i) = 0
  conformal : d = 2 → ∃ g : Fin d → V,
    (∀ i l, F.R (g i) (F.mode l) = 2 * F.coeff l (top.x i)) ∧
    ∑ i, F.R (g i) (g i) ≤ 2 + ∑ i, top.X i

namespace TestData
variable (M : TestData F d j p)

theorem aligned {i : Fin d} (hi : i.val = 0) :
    ∑ a, weight M.prev a j = weight M.top i (j-1) := by
  rw [Finset.sum_eq_single i]
  · simp [weight, M.parts]
  · intro a _ hai
    have hn : a.val ≠ 0 := fun he => hai (Fin.ext (he.trans hi.symm))
    simp [weight, M.axis a hn]
  · simp

theorem bessel (i : Fin d) : weight M.top i (j-1) ≤ 1/(d:ℝ) := by
  rw [← M.iso i, ← (M.top.deriv i).tsum_eq]
  exact (M.top.deriv i).summable.le_tsum (j-1) fun _ _ => sq_nonneg _

/-- Signed spectral exclusion under the stated two-mode test identities.
The gap excludes only the open interval between the two consecutive values. -/
theorem unstable (hd : 2 ≤ d) (hp : 0 < p) (hp' : p < 1)
    (hz : ∀ l, t l = 0 ↔ l = j) (hg : ∀ l, t l ≤ -p ∨ 0 ≤ t l)
    (hk : t (j-1) = -p) (hf : Fredholm F j) (M : TestData F d j p) :
    ¬ Stable F := by
  intro hst
  have h := previous_loss hp hz hg hf hst M.prev M.D M.dilation M.partsD M.deriv M.trace
  rcases eq_or_lt_of_le hd with he|he
  · subst d
    have hB : ∑ i, M.prev.B i = 1-p := by rw [M.prev.gradient]; ring
    have ha : weight M.prev 0 j = weight M.top 0 (j-1) := by simp [weight, M.parts]
    have hzero : weight M.prev 1 j = 0 := by
      simp [weight, M.axis 1 (by decide)]
    have he' := plane_loss p (weight M.top 0 (j-1)) (fun i => weight M.prev i j)
      M.prev.B hB ha hzero h
    have hle : weight M.top 0 (j-1) ≤ 1/2 := by simpa using M.bessel 0
    have ha' := (planar_threshold _ _ hp hp' hle he').2
    obtain ⟨g,hg',htrace⟩ := M.conformal rfl
    exact conformal_exclusion (j-1) p hp hp' hz hg hk hf hst M.top
      (by simpa using M.iso 0) ha' (M.center rfl) g hg' htrace
  · let i : Fin d := ⟨0, by omega⟩
    have hineq := h (fun _ => 0)
    rw [M.aligned (i := i) rfl] at hineq
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    apply higher_impossible d p (weight M.top i (j-1)) hd' hp hp' (sq_nonneg _)
    · rw [mul_comm]
      exact (le_div_iff₀ (by linarith : (0:ℝ) < d)).mp (M.bessel i)
    · simpa using hineq

end TestData
end Multiplicity
