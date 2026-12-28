-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Correct each derivative by dilation and the Dirichlet resolvent and sum the stability tests.
module
public import Multiplicity.Proofs.Resolvent
public import Multiplicity.Proofs.Directional
public import Multiplicity.Proofs.Dilate

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ}
  {d j : ℕ} {p : ℝ} {F : FormSpectrum V t}

/-- Squared coefficient of a derivative in a specified direction. -/
def weight {e : ℝ} (m : ModeData F d e) (i : Fin d) (l : ℕ) :=
  (F.coeff l (m.v i)) ^ 2

/-- Pairing with the dilation removes the resonant coefficient. -/
theorem previous_test (hp : 0 < p) (hz : ∀ l, t l = 0 ↔ l = j)
    (hf : Fredholm F j) (hst : Stable F) (m : ModeData F d (-p))
    (D : V) (hD : ∀ z, F.R D z = 2 * F.coeff j z)
    (hv : ∀ i l, F.R (m.v i) (F.mode l) = -p * F.coeff l (m.v i)) (i : Fin d) :
    ∃ R : ℝ, HasSum (fun l => weight m i l / t l) R ∧
      p^2 * R ≤ F.R (m.v i + (p/2 * F.coeff j (m.v i)) • D)
        (m.v i + (p/2 * F.coeff j (m.v i)) • D) := by
  let z := m.v i + (p/2 * F.coeff j (m.v i)) • D
  have hpair (l : ℕ) : F.R z (F.mode l) =
      -p * F.coeff l (m.v i) + p*F.coeff j (m.v i)*(if l = j then 1 else 0) := by
    simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv, hD, F.orth]
    ring
  have hj : F.R z (F.mode j) = 0 := by rw [hpair, ite_eq_left rfl]; ring
  obtain ⟨T, ht, hle⟩ := resolvent_test hf hst z hj
  refine ⟨T / p^2, (ht.div_const _).congr_fun ?_, ?_⟩
  · intro l
    by_cases he : l = j
    · subst l
      simp [(hz j).mpr rfl]
    rw [hpair, ite_eq_right he]
    unfold weight
    field_simp
    ring
  · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
    exact hle

/-- Stability implies all the supporting-line inequalities in the derivative directions. -/
theorem previous_loss (hp : 0 < p) (hz : ∀ l, t l = 0 ↔ l = j)
    (hg : ∀ l, t l ≤ -p ∨ 0 ≤ t l)
    (hf : Fredholm F j) (hst : Stable F) (m : ModeData F d (-p))
    (D : V) (hD : ∀ z, F.R D z = 2 * F.coeff j z)
    (hDD : F.coeff j D = -((d:ℝ)+2)/2)
    (hv : ∀ i l, F.R (m.v i) (F.mode l) = -p * F.coeff l (m.v i))
    (htrace : ∑ i, F.R (m.v i) (m.v i) = -p * (1-p)) (q : Fin d → ℝ) :
    0 ≤ -(1-p) - d*p/4 + (3-((d:ℝ)+2)/4*p)*(∑ i, weight m i j)
      - ∑ i, 2*q i*(p/4 - weight m i j) + ∑ i, (q i)^2*(m.B i-p/4) := by
  choose R hr hle using previous_test hp hz hf hst m D hD hv
  apply directional_loss j p t (weight m) m.B R hp hz hg (fun _ _ => sq_nonneg _)
    _ m.deriv hr _ _ q
  · intro i l he
    have hu := (m.rule i).1 l (by rw [he, sub_self])
    simp [weight, hu]
  · intro i
    simpa only [weight, sub_neg_eq_add] using (m.rule i).2
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    rw [← Finset.mul_sum, dilation_sum F.R F.symm p D m.v
      (fun i => F.coeff j (m.v i)) (by rw [hD, hDD]; ring)
      (fun i => hD (m.v i)) htrace] at hsum
    exact sub_nonneg.mpr hsum

end Multiplicity
