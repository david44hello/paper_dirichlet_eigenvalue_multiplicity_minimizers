-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Bound the cost of the Fredholm correction by the finitely many lower-mode pairings.
module
public import Multiplicity.Defs.Forms

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ} {k : ℕ}

namespace FormSpectrum

variable (F : FormSpectrum V t)

def lowerSum (k : ℕ) (z : V) :=
  ∑ i ∈ Finset.range k, (F.R z (F.mode i))^2 / t i

/-- Correct a compatible trace by a Dirichlet solution. Only the coefficients below
the cutoff can increase the energy, even when the data have a large high-frequency tail. -/
theorem finite_loss (hf : Fredholm F k) (ht : ∀ i, k ≤ i → 0 ≤ t i)
    (z : V) (hz : F.R z (F.mode k) = 0) :
    ∃ w, z-w ∈ F.dir ∧ (∀ y ∈ F.dir, F.R w y = 0) ∧ F.R w w ≤ F.R z z - F.lowerSum k z := by
  obtain ⟨v,hv,hv'⟩ := hf z hz
  have hpair (l : ℕ) : F.R z (F.mode l) = t l * F.coeff l v := by
    rw [← hv' _ (F.mem l),F.symm,F.eigen _ _ hv]
  have hs : HasSum (fun l => (F.R z (F.mode l))^2 / t l) (F.R z v) := by
    refine (F.expansion _ _ hv).congr_fun fun l => ?_
    rw [hpair]
    by_cases h : t l = 0
    · simp [h]
    field_simp
  have hl : F.lowerSum k z ≤ F.R z v := by
    apply ge_of_tendsto hs.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop k] with n hn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      fun i _ hi => div_nonneg (sq_nonneg _) (ht i (by simpa using hi))
  refine ⟨z-v,by simpa using hv,fun y hy => ?_,?_⟩
  · rw [map_sub,LinearMap.sub_apply,hv' y hy,sub_self]
  simp only [map_sub,LinearMap.sub_apply,F.symm v z,hv' v hv]
  linarith only [hl]

/-- Convergence of the energy and each fixed pairing. -/
def FormLimit (Z : ℕ → V) (w : V) : Prop :=
  Tendsto (fun i => F.R (Z i) (Z i)) atTop (𝓝 (F.R w w)) ∧
    ∀ v, Tendsto (fun i => F.R (Z i) v) atTop (𝓝 (F.R w v))

theorem correct_limit {Z : ℕ → V} {w b : V} (h : F.FormLimit Z w)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    F.FormLimit (fun i => Z i - a i • b) w := by
  constructor
  · have hl := (h.1.sub ((ha.mul (h.2 b)).const_mul 2)).add ((ha.pow 2).mul_const (F.R b b))
    simp only [zero_mul,mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,F.symm b (Z i)]
    ring
  intro v
  simpa only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,zero_mul,sub_zero] using (h.2 v).sub (ha.mul_const (F.R b v))

theorem compatible_limit (D : Submodule ℝ V) (dense : ∀ w, ∃ Z : ℕ → V,
    (∀ i, Z i ∈ D) ∧ F.FormLimit Z w) {w : V} (hw : F.R w (F.mode k) = 0) :
    ∃ Z : ℕ → V, (∀ i, Z i ∈ D ∧ F.R (Z i) (F.mode k) = 0) ∧ F.FormLimit Z w := by
  obtain ⟨Z,hZ,hl⟩ := dense w
  by_cases hs : ∀ b ∈ D, F.R b (F.mode k) = 0
  · exact ⟨Z,fun i => ⟨hZ i,hs _ (hZ i)⟩,hl⟩
  push Not at hs
  obtain ⟨b,hb,hne⟩ := hs
  let a := fun i => F.R (Z i) (F.mode k) / F.R b (F.mode k)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a,hw] using (hl.2 (F.mode k)).div_const (F.R b (F.mode k))
  refine ⟨_,fun i => ⟨D.sub_mem (hZ i) (D.smul_mem (a i) hb),?_⟩,F.correct_limit hl ha⟩
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm

theorem stable_by_density (hf : Fredholm F k) (ht : ∀ i, k ≤ i → 0 ≤ t i)
    (D : Submodule ℝ V) (dense : ∀ w, ∃ Z : ℕ → V, (∀ i, Z i ∈ D) ∧ F.FormLimit Z w)
    (sign : ∀ z ∈ D, ∀ w, z-w ∈ F.dir → (∀ y ∈ F.dir, F.R w y = 0) → 0 ≤ F.R w w) :
    Stable F := by
  intro w hw
  obtain ⟨Z,hZ,hl⟩ := F.compatible_limit D dense (hw _ (F.mem k))
  have hsum : Tendsto (fun i => F.lowerSum k (Z i)) atTop (𝓝 (F.lowerSum k w)) :=
    tendsto_finsetSum _ (fun j _ => ((hl.2 (F.mode j)).pow 2).div_const (t j))
  have hz : F.lowerSum k w = 0 := by
    simp [lowerSum,fun i => hw _ (F.mem i)]
  rw [hz] at hsum
  have h := hl.1.sub hsum
  rw [sub_zero] at h
  apply ge_of_tendsto h
  refine Eventually.of_forall fun i => ?_
  obtain ⟨z,hz,hsol,hcost⟩ := F.finite_loss hf ht _ (hZ i).2
  exact (sign _ (hZ i).1 z hz hsol).trans hcost

end FormSpectrum
end Multiplicity
