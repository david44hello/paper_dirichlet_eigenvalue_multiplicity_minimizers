-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Sum the signed resolvent estimates without discarding either side of the spectrum.
module
public import Multiplicity.Proofs.Scalar
public import Multiplicity.Proofs.Shift
public import Multiplicity.Proofs.Rule

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {d : ℕ}

/-- The data for each coordinate are squared derivative weights, their masses, and signed
resolvent sums. The simple zero is at j. The variable p is the normalized preceding gap. -/
theorem directional_loss (j : ℕ) (p : ℝ) (t : ℕ → ℝ) (b : Fin d → ℕ → ℝ)
    (B R : Fin d → ℝ) (hp : 0 < p) (hz : ∀ l, t l = 0 ↔ l = j)
    (hg : ∀ l, t l ≤ -p ∨ 0 ≤ t l) (hb : ∀ i l, 0 ≤ b i l)
    (hv : ∀ i l, t l = -p → b i l = 0) (hm : ∀ i, HasSum (b i) (B i))
    (hr : ∀ i, HasSum (fun l => b i l / t l) (R i))
    (hs : ∀ i, HasSum (fun l => b i l / (t l+p)) (1/4))
    (hstable : 0 ≤ -p*(1-p)+(2*p-((d:ℝ)+2)/4*p^2)*(∑ i, b i j) - p^2 * ∑ i, R i)
    (q : Fin d → ℝ) :
    0 ≤ -(1-p) - d*p/4 + (3-((d:ℝ)+2)/4*p)*(∑ i, b i j)
      - ∑ i, 2*q i*(p/4 - b i j) + ∑ i, (q i)^2*(B i-p/4) := by
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    shift_square j p (B i) (R i) t (b i) hp hz hg (hb i) (hv i) (hm i) (hr i) (hs i) (q i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  apply nonneg_of_mul_nonneg_left _ hp
  linarith only [mul_nonneg hp.le hsum, hstable]

/-- For two directions put the negative sign on the coordinate aligned with the projection.
The sum of the two linear terms is then exactly twice q times the squared projection. -/
theorem plane_loss (p A : ℝ) (b B : Fin 2 → ℝ)
    (hB : ∑ i, B i = 1-p) (hb : b 0 = A) (hz : b 1 = 0)
    (h : ∀ q : Fin 2 → ℝ, 0 ≤ -(1-p) - (2:ℕ)*p/4 +
      (3-((2:ℕ)+2:ℝ)/4*p)*(∑ i, b i) - ∑ i, 2*q i*(p/4 - b i) +
        ∑ i, (q i)^2*(B i-p/4)) :
    ∀ q : ℝ, 0 ≤ -1+p/2+(3-p)*A-2*q*A+q^2*(1-3*p/2) := by
  intro q
  have hh := h ![-q,q]
  simp [Fin.sum_univ_two, hb, hz] at hh
  rw [Fin.sum_univ_two] at hB
  linarith only [hh, congrArg (fun z => q^2*z) hB]

/-- The exact lower remainder estimate also follows by optimizing the supporting lines. -/
theorem exact_remainder (D E A : ℝ) (ha : 0 < A)
    (h : ∀ q : ℝ, 0 ≤ E - 2*q*A + q^2 * D) :
    0 < D ∧ A^2 / D ≤ E := by
  have hpos : 0 < D := by
    by_contra! hd
    let q := (E+1)/(2*A)
    have hq : 2*q*A = E+1 := by unfold q; field_simp
    linarith only [h q, hq, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) hd]
  refine ⟨hpos, ?_⟩
  have hh := h (A/D)
  field_simp at hh ⊢
  linarith

end Multiplicity
