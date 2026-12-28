-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Ridge

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace

open Set
open scoped ContDiff NNReal
variable {d : ℕ}

private theorem hornik_sin_bound (s t : ℝ) :
    |Real.sin s - Real.sin t| ≤ |s-t| := by
  let u := (s+t)/2
  let v := (s-t)/2
  have h : Real.sin s - Real.sin t = 2 * (Real.cos u * Real.sin v) := by
    rw [← show u+v = s by unfold u v; ring,
        ← show u-v = t by unfold u v; ring, Real.sin_add, Real.sin_sub]
    ring
  rw [h, show s-t = 2*v by unfold v; ring]
  simp only [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    Real.abs_sin_le_abs

theorem hornik_ridge (hd : 2 ≤ d) (a b : Space d) (θ c : ℝ) :
    RidgeField (fun x => (c * hornikWave a θ x) • b) := by
  obtain ⟨e,he,ha⟩ : ∃ e : Space d, ‖e‖ = 1 ∧ ‖a‖ • e = a := by
    by_cases h : a = 0
    · subst a
      let i : Fin d := ⟨0,by omega⟩
      exact ⟨EuclideanSpace.single i 1, by simp, by simp⟩
    exact ⟨‖a‖⁻¹ • a, norm_smul_inv_norm (𝕜 := ℝ) h,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr h) a⟩
  refine ⟨e,c • b,fun t => Real.sin (‖a‖ * t + θ),‖a‖₊,he,?_,?_,?_⟩
  · fun_prop
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm]
    refine (hornik_sin_bound (‖a‖ * s + θ) (‖a‖ * t + θ)).trans ?_
    rw [show ‖a‖ * s + θ - (‖a‖ * t + θ) = ‖a‖ * (s-t) by ring,
      abs_mul, abs_of_nonneg (norm_nonneg a)]
  · funext x
    simp only [hornikWave,ridge]
    rw [← real_inner_smul_left, ha, mul_comm c, mul_smul]

private theorem eval_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Space d →L[ℝ] E) (v : Space d) : (A-B) v = A v - B v := rfl

private theorem eval_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (A : ι → Space d →L[ℝ] E) (v : Space d) :
    (∑ i ∈ s, A i) v = ∑ i ∈ s, A i v :=
  map_sum (ContinuousLinearMap.apply ℝ E v) A s

private theorem hornik_coordinate (hd : 2 ≤ d) (hs : ScalarHornik d)
    (K : Set (Space d)) (hK : IsCompact K) (Y : Field d) (hY : ContDiff ℝ ∞ Y)
    (b : Space d) (hb : ‖b‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (g : Fin n → Field d), (∀ j, RidgeField (g j)) ∧
      ∀ x ∈ K, ∀ v : Space d,
        ‖⟪b,fderiv ℝ Y x v⟫_ℝ • b - ∑ j, fderiv ℝ (g j) x v‖ ≤ δ * ‖v‖ := by
  let P := innerSL ℝ b
  obtain ⟨n,a,θ,c,ha⟩ := hs K hK (P ∘ Y) (P.contDiff.comp hY) δ hδ
  let L (j : Fin n) := (c j • ContinuousLinearMap.id ℝ ℝ).smulRight b
  let g : Fin n → Field d := fun j => L j ∘ hornikWave (a j) (θ j)
  refine ⟨n,g,fun j => hornik_ridge hd (a j) b (θ j) (c j),?_⟩
  intro x hx v
  have hp : fderiv ℝ (P ∘ Y) x v = ⟪b,fderiv ℝ Y x v⟫_ℝ :=
    congrArg (fun A : Space d →L[ℝ] ℝ => A v)
      (P.hasFDerivAt.comp x (hY.differentiable (by simp) x).hasFDerivAt).fderiv
  have hg (j : Fin n) : fderiv ℝ (g j) x v =
      (c j • fderiv ℝ (hornikWave (a j) (θ j)) x) v • b := by
    have hw : DifferentiableAt ℝ (hornikWave (a j) (θ j)) x := by
      exact (((innerSL ℝ (a j)).differentiableAt).add_const (θ j)).sin
    exact congrArg (fun A : Space d →L[ℝ] Space d => A v)
      ((L j).hasFDerivAt.comp x hw.hasFDerivAt).fderiv
  have hv := (fderiv ℝ (P ∘ Y) x -
    ∑ j, c j • fderiv ℝ (hornikWave (a j) (θ j)) x).le_of_opNorm_le (ha x hx) v
  rw [eval_sub,eval_sum, hp] at hv
  simp only [hg, ← Finset.sum_smul, ← sub_smul, norm_smul, hb, mul_one]
  exact hv

theorem ridge_density_of_scalar_hornik (hd : 2 ≤ d) (hs : ScalarHornik d) :
    RidgeDensity d := by
  classical
  intro K hK Y hY ε hε
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  have hB (z : Space d) : (∑ i, ⟪B i,z⟫_ℝ • B i) = z := by
    apply ext_inner_left ℝ
    intro w
    rw [inner_sum, ← B.sum_inner_mul_inner w z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, mul_comm]
  choose n g hg he using fun i : Fin d =>
    hornik_coordinate hd hs K hK Y hY (B i) (B.orthonormal.norm_eq_one i)
      (ε / d) (div_pos hε hd')
  let I := Σ i : Fin d, Fin (n i)
  let e := (Fintype.equivFin I).symm
  let G : I → Field d := fun p => g p.1 p.2
  refine ⟨Fintype.card I,fun j => G (e j),fun j => hg (e j).1 (e j).2,?_⟩
  intro x hx
  rw [e.sum_comp (fun p => fderiv ℝ (G p) x), Fintype.sum_sigma]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  simp only [eval_sub,eval_sum]
  rw [← hB (fderiv ℝ Y x v), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => he i x hx v)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_div_cancel₀ _ hd'.ne']

end Multiplicity
