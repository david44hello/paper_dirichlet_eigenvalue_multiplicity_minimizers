-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Retain the full signed loss in one direction through a squared affine residual.
module
public import Mathlib

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped InnerProductSpace BigOperators

/-- With a single zero and no poles between -p and zero, the loss dominates every tangent. -/
theorem shift_square (j : ℕ) (p B R : ℝ) (t b : ℕ → ℝ) (hp : 0 < p)
    (hzero : ∀ l, t l = 0 ↔ l = j)
    (hgap : ∀ l, t l ≤ -p ∨ 0 ≤ t l)
    (hb : ∀ l, 0 ≤ b l) (hvan : ∀ l, t l = -p → b l = 0)
    (hm : HasSum b B) (hr : HasSum (fun l => b l / t l) R)
    (hs : HasSum (fun l => b l / (t l + p)) (1/4 : ℝ)) (q : ℝ) :
    0 ≤ p*R - p/4 + b j - 2*q*(p/4 - b j) + q^2*(B - p/4) := by
  have lone : HasSum (fun l => if l = j then b j else 0) (b j) := hasSum_ite_eq j (b j)
  have rule := hs.mul_left p
  rw [show p * (1/4 : ℝ) = p/4 by ring] at rule
  apply hasSum_le _ (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) ((((hr.mul_left p).sub rule).add lone).sub
    ((rule.sub lone).mul_left (2*q)) |>.add ((hm.sub rule).mul_left (q^2)))
  intro l
  by_cases he : l = j
  · subst l
    rw [ite_eq_left rfl, (hzero j).mpr rfl]
    simp only [div_zero, zero_add, mul_zero, mul_div_cancel₀ _ hp.ne']
    linarith
  rw [ite_eq_right he]
  by_cases hm' : t l = -p
  · rw [hvan l hm']
    simp
  have ht : t l ≠ 0 := mt (hzero l).mp he
  have htp : t l + p ≠ 0 := by exact fun ha => hm' (by linarith)
  have hd : 0 < t l * (t l + p) := by
    rcases hgap l with h|h
    · exact mul_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (by linarith) htp)
    · exact mul_pos (lt_of_le_of_ne h ht.symm) (by linarith)
  convert div_nonneg (mul_nonneg (hb l) (sq_nonneg (p-q*t l))) hd.le using 1
  field_simp
  ring

end Multiplicity
