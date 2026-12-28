-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Deduce stress separation from uniform approximation of first derivatives by finite sums of ridge fields.
module
public import Multiplicity.Proofs.RidgeBound

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ}

/-- The derivative-only vector formulation of smooth ridge approximation on compact sets.
The scalar sine activation in Hornik (1991), Theorem 3, gives this input componentwise. -/
def RidgeDensity (d : ℕ) : Prop :=
  ∀ (K : Set (Space d)), IsCompact K → ∀ (Y : Field d), ContDiff ℝ ∞ Y →
    ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (g : Fin n → Field d), (∀ i, RidgeField (g i)) ∧
        ∀ x ∈ K, ‖fderiv ℝ Y x - ∑ i, fderiv ℝ (g i) x‖ ≤ ε

theorem ridge_smooth {Y : Field d} (h : RidgeField Y) : ContDiff ℝ ∞ Y := by
  obtain ⟨e,b,f,_,_,hs,_,rfl⟩ := h
  exact (hs.comp (innerSL ℝ e).contDiff).smul contDiff_const

theorem ridge_separation (happrox : RidgeDensity d) : RidgeSeparation d := by
  intro O f v c ho hf hv htest Y hY
  let W := weightBound f v c
  let I := ∫ x in O, W x
  let Z := pairing O f v c Y
  have hi : IntegrableOn W O volume := weight_integrable ho hf hv c
  have hwn (x) : 0 ≤ W x := by unfold W weightBound; positivity
  have hI : 0 ≤ I := integral_nonneg hwn
  have hb (ε : ℝ) (hε : 0 < ε) : ‖Z‖ ≤ I*ε := by
    obtain ⟨n,g,hg,hd⟩ := happrox (closure O) ho.2.1.isCompact_closure Y hY ε hε
    let p := fun (Y : Field d) x => paired f v c x (fderiv ℝ Y x)
    have hy := pairing_formula ho hf hv c hY
    have hgi (i) := pairing_formula ho hf hv c (ridge_smooth (hg i))
    have hint : IntegrableOn (fun x => ∑ i, p (g i) x) O volume :=
      integrable_finsetSum _ (fun i _ => (hgi i).1)
    have hz : Z = ∫ x in O, p Y x - ∑ i, p (g i) x := by
      rw [integral_sub hy.1 hint, integral_finsetSum _ (fun i _ => (hgi i).1)]
      have h0 (i) : (∫ x in O, p (g i) x) = 0 :=
        (hgi i).2.trans (htest _ (hg i))
      rw [Finset.sum_eq_zero (fun i _ => h0 i), sub_zero]
      exact hy.2.symm
    rw [hz]
    have hle : ∀ᵐ x ∂volume.restrict O, ‖p Y x - ∑ i, p (g i) x‖ ≤ W x * ε := by
      filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
      unfold p
      rw [← map_sum, ← map_sub]
      exact (pair_estimate f v c x _).trans
        (mul_le_mul_of_nonneg_left (hd _ (subset_closure hx)) (hwn x))
    have h := norm_integral_le_of_norm_le (hi.mul_const ε) hle
    simpa only [integral_mul_const] using h
  by_contra hne
  have hz : 0 < ‖Z‖ := norm_pos_iff.mpr hne
  have hpos : 0 < I+1 := by linarith
  have h := hb (‖Z‖/(I+1)) (div_pos hz hpos)
  rw [← mul_div_assoc, le_div_iff₀ hpos] at h
  linarith

end Multiplicity
