-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Use both conformal forcing terms and the radial stress identity to bound the cubic moment.
module
public import Multiplicity.Proofs.Previous
public import Multiplicity.Proofs.Moments

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ}
  {j : ℕ} {F : FormSpectrum V t}

/-- Testing a conformal derivative against the Dirichlet subspace yields a signed
third moment. No positivity of the inverse on the orthogonal complement is required. -/
theorem conformal_test (hf : Fredholm F j) (hst : Stable F)
    (m : ModeData F 2 0) (i : Fin 2) (g : V)
    (hcenter : F.coeff j (m.x i) = 0)
    (hforce : ∀ l, F.R g (F.mode l) = 2 * F.coeff l (m.x i)) :
    ∃ N : ℝ, HasSum (fun l => weight m i l / (t l)^3) N ∧ 16*N ≤ F.R g g := by
  have h0 : F.R g (F.mode j) = 0 := by rw [hforce, hcenter, mul_zero]
  obtain ⟨T, ht, hle⟩ := resolvent_test hf hst g h0
  refine ⟨T/16, (ht.div_const _).congr_fun ?_, by linarith⟩
  intro l
  rw [hforce]
  unfold weight
  by_cases he : t l = 0
  · simp [he]
  have hc := m.comm i l
  rw [sub_zero] at hc
  rw [show F.coeff l (m.v i) = -(t l * F.coeff l (m.x i))/2 by linarith only [hc]]
  field_simp
  ring

/-- With centering at the unique zero of `t`, the spectral sum for each `i` equals `m.X i / 4`. -/
theorem plane_variance (hz : ∀ l, t l = 0 ↔ l = j)
    (m : ModeData F 2 0) (hcenter : ∀ i, F.coeff j (m.x i) = 0) (i : Fin 2) :
    HasSum (fun l => weight m i l / (t l)^2) (m.X i/4) := by
  apply centered_moment (fun l => F.coeff l (m.x i)) (fun l => F.coeff l (m.v i)) t
    _ _ (m.X i) (m.moment i)
  · intro l
    simpa only [sub_zero] using m.comm i l
  · intro l hl
    rw [(hz l).mp hl, hcenter]

/-- The two summed stress expressions bound the Robin trace of the conformal tests. -/
theorem radial_bound (M U L G : ℝ) (h : 4*(2+M) - 2*(U+2) - 4*L = 0)
    (hl : L ≤ U+2) (hg : G = 2*(M-U)) : G ≤ 2+U := by linarith

/-- In the plane, after aligning the first direction with the preceding projection,
stability rules out a projection exceeding the sharp threshold. -/
theorem conformal_exclusion (k : ℕ) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hz : ∀ l, t l = 0 ↔ l = j)
    (hg : ∀ l, t l ≤ -p ∨ 0 ≤ t l) (hk : t k = -p)
    (hf : Fredholm F j) (hst : Stable F)
    (m : ModeData F 2 0) (hiso : m.B 0 = 1/2)
    (ha : threshold < weight m 0 k)
    (hcenter : ∀ i, F.coeff j (m.x i) = 0)
    (g : Fin 2 → V) (hforce : ∀ i l, F.R (g i) (F.mode l) = 2 * F.coeff l (m.x i))
    (htrace : ∑ i, F.R (g i) (g i) ≤ 2 + ∑ i, m.X i) : False := by
  choose N hs hle using fun i => conformal_test hf hst m i (g i) (hcenter i) (hforce i)
  let C := fun l => weight m 0 l + weight m 1 l
  have hn (i l) : 0 ≤ weight m i l := sq_nonneg _
  have hB := m.gradient
  rw [Fin.sum_univ_two, add_zero] at hB
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at htrace
  apply unscaled_exclude k p (m.X 0 + m.X 1) (N 0 + N 1) t (weight m 0) C
    hp hp' ha hg hk (hn 0) (fun l => le_add_of_nonneg_right (hn 1 l))
  · rw [← hiso]; exact m.deriv 0
  · rw [← hB]; exact (m.deriv 0).add (m.deriv 1)
  · simpa only [weight, sub_zero] using (m.rule 0).2
  · rw [add_div]
    simpa only [C, add_div] using
      (plane_variance hz m hcenter 0).add (plane_variance hz m hcenter 1)
  · simpa only [C, add_div] using (hs 0).add (hs 1)
  linarith only [hle 0, hle 1, htrace]

end Multiplicity
