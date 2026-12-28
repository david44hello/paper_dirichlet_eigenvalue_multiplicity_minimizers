-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Prove the homothety scaling law for eigenvalues and scale-invariant cost on all sets.
module
public import Multiplicity.Defs.Domain
@[expose] public noncomputable section
namespace Multiplicity

open MeasureTheory Set
open scoped ContDiff Pointwise

/-- Ambient dilation by `r > 0` as a continuous linear equivalence on `Space d`. -/
private def homothetyEquiv (d : ℕ) (r : ℝ) (hr : 0 < r) : Space d ≃L[ℝ] Space d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')

private lemma homothetyEquiv_apply (d : ℕ) (r : ℝ) (hr : 0 < r) (x : Space d) :
    homothetyEquiv d r hr x = r • x :=
  rfl

private lemma homothetyEquiv_symm_apply (d : ℕ) (r : ℝ) (hr : 0 < r) (x : Space d) :
    (homothetyEquiv d r hr).symm x = r⁻¹ • x := by
  apply (homothetyEquiv d r hr).injective
  rw [(homothetyEquiv d r hr).apply_symm_apply, homothetyEquiv_apply, smul_inv_smul₀ hr.ne']

private lemma homothetyEquiv_image (d : ℕ) (r : ℝ) (hr : 0 < r) (O : Set (Space d)) :
    homothetyEquiv d r hr '' O = r • O :=
  rfl

/-- Pushforward of real scalar functions along a continuous linear equivalence `A` via `u ↦ u ∘ A.symm`. -/
private def pushScalar {d : ℕ} (A : Space d ≃L[ℝ] Space d) : Scalar d ≃ₗ[ℝ] Scalar d where
  toFun u := u ∘ A.symm
  invFun v := v ∘ A
  left_inv u := by ext x; simp
  right_inv v := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pushScalar_mem_trials {d : ℕ} (A : Space d ≃L[ℝ] Space d) {O : Set (Space d)}
    {u : Scalar d} (hu : u ∈ trials O) :
    pushScalar A u ∈ trials (A '' O) := by
  rcases hu with ⟨hdiff, hcpt, hsupp⟩
  refine ⟨hdiff.comp A.symm.contDiff, hcpt.comp_homeomorph A.symm.toHomeomorph, ?_⟩
  intro x hx
  have hx' : A.symm x ∈ tsupport u :=
    A.symm.continuous.closure_preimage_subset (Function.support u) hx
  exact ⟨A.symm x, hsupp hx', A.apply_symm_apply x⟩

private lemma map_trials {d : ℕ} (A : Space d ≃L[ℝ] Space d) (O : Set (Space d)) :
    (trials O).map (pushScalar A : Scalar d →ₗ[ℝ] Scalar d) = trials (A '' O) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro u hu
    exact pushScalar_mem_trials A hu
  · intro v hv
    have hv' : pushScalar A.symm v ∈ trials (A.symm '' (A '' O)) :=
      pushScalar_mem_trials A.symm hv
    have himg : A.symm '' (A '' O) = O := A.toEquiv.symm_image_image O
    rw [himg] at hv'
    refine Submodule.mem_map.mpr ⟨pushScalar A.symm v, hv', ?_⟩
    ext x
    simp [pushScalar]

private lemma mass_pushScalar_homothety (d : ℕ) (r : ℝ) (hr : 0 < r) (u : Scalar d) :
    mass (pushScalar (homothetyEquiv d r hr) u) = r ^ d * mass u := by
  unfold mass
  have hfun : (fun x : Space d => (pushScalar (homothetyEquiv d r hr) u x) ^ 2) =
      fun x : Space d => (fun y : Space d => (u y) ^ 2) (r⁻¹ • x) := by
    ext x
    simp [pushScalar, homothetyEquiv_symm_apply]
  rw [hfun, volume.integral_comp_inv_smul_of_nonneg (fun y : Space d => (u y) ^ 2) hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

private lemma energy_pushScalar_homothety (d : ℕ) (r : ℝ) (hr : 0 < r) (u : Scalar d) :
    energy (pushScalar (homothetyEquiv d r hr) u) = (r ^ d / r ^ 2) * energy u := by
  unfold energy
  let g : Space d → ℝ := fun y => ∑ i : Fin d, (fderiv ℝ u y (EuclideanSpace.single i 1)) ^ 2
  have hcomp : pushScalar (homothetyEquiv d r hr) u = fun y : Space d => u (r⁻¹ • y) := by
    ext y
    simp [pushScalar, homothetyEquiv_symm_apply]
  have hint : (fun x : Space d =>
      ∑ i : Fin d, (fderiv ℝ (pushScalar (homothetyEquiv d r hr) u) x
        (EuclideanSpace.single i 1)) ^ 2) =
      fun x : Space d => (r ^ 2)⁻¹ * g (r⁻¹ • x) := by
    ext x
    rw [hcomp, fderiv_comp_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [hint, integral_const_mul, volume.integral_comp_inv_smul_of_nonneg g hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  change (r ^ 2)⁻¹ * (r ^ d * ∫ y, g y) = (r ^ d / r ^ 2) * ∫ y, g y
  ring

private def eigSet {d : ℕ} (O : Set (Space d)) (k : ℕ) : Set ℝ :=
  {m : ℝ | ∃ V : Submodule ℝ (Scalar d), V ≤ trials O ∧
    Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

private lemma eigSet_homothety_mem (d : ℕ) (r : ℝ) (hr : 0 < r) (O : Set (Space d)) (k : ℕ)
    {m : ℝ} (hm : m ∈ eigSet O k) :
    (r ^ 2)⁻¹ * m ∈ eigSet (homothetyEquiv d r hr '' O) k := by
  rcases hm with ⟨V, hV_le, hV_dim, hV_ineq⟩
  let A := homothetyEquiv d r hr
  refine ⟨V.map (pushScalar A : Scalar d →ₗ[ℝ] Scalar d), ?_, ?_, ?_⟩
  · exact (Submodule.map_mono hV_le).trans_eq (map_trials A O)
  · rw [(pushScalar A).finrank_map_eq, hV_dim]
  · intro v hv
    rcases Submodule.mem_map.mp hv with ⟨u, huV, rfl⟩
    change energy (pushScalar (homothetyEquiv d r hr) u) ≤
      (r ^ 2)⁻¹ * m * mass (pushScalar (homothetyEquiv d r hr) u)
    rw [energy_pushScalar_homothety d r hr u, mass_pushScalar_homothety d r hr u]
    have hscale : 0 ≤ r ^ d / r ^ 2 := by positivity
    calc
      (r ^ d / r ^ 2) * energy u ≤ (r ^ d / r ^ 2) * (m * mass u) :=
        mul_le_mul_of_nonneg_left (hV_ineq u huV) hscale
      _ = ((r ^ 2)⁻¹ * m) * (r ^ d * mass u) := by ring

private lemma eigSet_homothety (d : ℕ) (r : ℝ) (hr : 0 < r) (O : Set (Space d)) (k : ℕ) :
    eigSet (homothetyEquiv d r hr '' O) k = (r ^ 2)⁻¹ • eigSet O k := by
  ext m'
  constructor
  · intro hm'
    have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
    have hback := eigSet_homothety_mem d r⁻¹ hr_inv (homothetyEquiv d r hr '' O) k hm'
    have himg : homothetyEquiv d r⁻¹ hr_inv '' (homothetyEquiv d r hr '' O) = O := by
      rw [homothetyEquiv_image, homothetyEquiv_image, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [himg, inv_pow, inv_inv] at hback
    refine Set.mem_smul_set.mpr ⟨r ^ 2 * m', hback, ?_⟩
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    rw [smul_eq_mul, inv_mul_cancel_left₀ hr2]
  · intro hm'
    rcases Set.mem_smul_set.mp hm' with ⟨m, hm, rfl⟩
    rw [smul_eq_mul]
    exact eigSet_homothety_mem d r hr O k hm

private lemma eig_homothety (d : ℕ) (r : ℝ) (hr : 0 < r) (O : Set (Space d)) (k : ℕ) :
    eig (homothetyEquiv d r hr '' O) k = eig O k / r ^ 2 := by
  change sInf (eigSet (homothetyEquiv d r hr '' O) k) = sInf (eigSet O k) / r ^ 2
  rw [eigSet_homothety d r hr O k, Real.sInf_smul_of_nonneg (by positivity : 0 ≤ (r ^ 2)⁻¹),
    smul_eq_mul, div_eq_inv_mul]

private lemma volume_real_homothety (d : ℕ) (r : ℝ) (hr : 0 < r) (O : Set (Space d)) :
    volume.real (homothetyEquiv d r hr '' O) = r ^ d * volume.real O := by
  rw [homothetyEquiv_image, measureReal_def, measureReal_def,
    volume.addHaar_smul_of_nonneg hr.le O, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]

private lemma cost_homothety (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r)
    (O : Set (Space d)) (k : ℕ) :
    cost (homothetyEquiv d r hr '' O) k = cost O k := by
  unfold cost
  rw [volume_real_homothety d r hr O, eig_homothety d r hr O k,
    Real.mul_rpow (pow_nonneg hr.le d) measureReal_nonneg]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow : (r ^ d) ^ ((2 : ℝ) / d) = r ^ 2 := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr.le, mul_div_cancel₀ (2 : ℝ) hd_ne]
    exact Real.rpow_two r
  rw [hrpow]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  field_simp

theorem homothety (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) :
    ∃ A : Space d ≃L[ℝ] Space d, (∀ x, A x = r • x) ∧
      (∀ (O : Set (Space d)) k, eig (A '' O) k = eig O k / r^2) ∧
      ∀ (O : Set (Space d)) k, cost (A '' O) k = cost O k :=
  ⟨homothetyEquiv d r hr, homothetyEquiv_apply d r hr, eig_homothety d r hr,
    cost_homothety d hd r hr⟩

end Multiplicity
