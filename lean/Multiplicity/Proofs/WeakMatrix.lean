-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Derive the weak first variation using smooth weighted integrals and the completed forms.
module
public import Multiplicity.Proofs.WeakChange
public import Multiplicity.Proofs.VolumeJet
public import Multiplicity.Proofs.FirstChange
public import Multiplicity.Proofs.Ridge

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {Y : Field d} {G : Cylinder d → Space d}
    {u v : Scalar d}

theorem volume_motion (ho : Domain O) (hy : ContDiff ℝ ∞ Y) (hd : Deformation (variation Y)) :
    ContDiffAt ℝ 3 (multiplier O Y) 0 ∧ HasDerivAt (multiplier O Y) (volumeRate O Y) 0 := by
  have he : areaPath O Y =ᶠ[𝓝 (0:ℝ)] (volumeWeight ho).eval (jac Y) := by
    filter_upwards [change_variables ho hy hd] with t h
    have hh := h (fun _ => 1)
    simp only [mul_one] at hh
    exact hh
  have h₁ : ContDiffAt ℝ 3 (areaPath O Y) 0 :=
    ((Weight.regularity _ ho (jac_smooth hy) 3).contDiffAt).congr_of_eventuallyEq he
  have h₂ : HasDerivAt (areaPath O Y) (∫ x in O, divField Y x) 0 := by
    have hh := ((volumeWeight ho).derivative ho (jac_smooth hy) 0).congr_of_eventuallyEq he
    have hr : (volumeWeight ho).eval (timeD (jac Y)) 0 = ∫ x in O, divField Y x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => (at_time_deriv (jac_smooth hy) 0 x).unique (jac_rate Y x)
    rwa [hr] at hh
  have hp : areaPath O Y 0 ≠ 0 := by rw [area_zero]; exact (volume_pos ho).ne'
  rw [multiplier_eq]
  refine ⟨(h₁.rpow_const_of_ne hp).div_const _, ?_⟩
  have ha := (h₂.rpow_const (p := (2:ℝ)/d) (Or.inl hp)).div_const ((volume.real O)^((2:ℝ)/d))
  rw [area_zero,simplify_volume_power ho] at ha
  exact ha

theorem weak_form_entry (hd : 2 ≤ d) (ho : Domain O) (B : SobolevSubstitution d)
    (T : Coeff k →ₗ[ℝ] Scalar d) (hT : ∀ z, Dirichlet O (T z))
    (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    {t : ℝ} (e : Space d ≃ₜ Space d) (he : ⇑e = variation Y t)
    (hin : ∀ x, G (t,e x) = x) :
    ∃ A : Bilin k, realTrial (variation Y t '' O) (multiplier O Y t) (asForm A) ∧
      (∀ z w, A z w = A w z) ∧ ∀ z w, A z w =
        multiplier O Y t * stiffness (variation Y t '' O) (T z ∘ frozen G t) (T w ∘ frozen G t) -
        l2 (variation Y t '' O) (T z ∘ frozen G t) (T w ∘ frozen G t) := by
  have hf : ContDiff ℝ ∞ e := by
    rw [he]
    exact contDiff_id.add ((contDiff_const (c := t)).smul hy)
  have hi : ⇑e.symm = frozen G t := by
    ext y : 1
    simpa [frozen] using (hin (e.symm y)).symm
  have hb : ContDiff ℝ ∞ e.symm := hi ▸ frozen_smooth hg t
  have h := B O e ho hf hb (regular hd (domain_homeo ho e)) k T hT
  rw [hi] at h
  unfold multiplier
  rw [← he]
  exact form_matrix h _

namespace SpectralFrame
variable (P : SpectralFrame O k u)

def K (Y : Field d) (G : Cylinder d → Space d) (z w : Coeff k) :=
  (stiffnessWeight (P.dir z).1.2.2 (P.dir w).1.2.2).eval (tensor Y G)

def M (Y : Field d) (z w : Coeff k) :=
  (massWeight (P.dir z).1.2.1 (P.dir w).1.2.1).eval (jac Y)

theorem K_zero (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x) (z w : Coeff k) :
    P.K Y G z w 0 = stiffness O (P.T z) (P.T w) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [(tensor_jet hy hg hi x).1]
  rfl

theorem M_zero (Y : Field d) (z w : Coeff k) :
    P.M Y z w 0 = l2 O (P.T z) (P.T w) := by
  apply integral_congr_ae
  filter_upwards with x
  change (P.T z x * P.T w x) * jac Y (0,x) = _
  rw [jac_zero,mul_one]

include P in
theorem weak_matrix (hd : 2 ≤ d) (ho : Domain O) (B : SobolevSubstitution d)
    (hy : ContDiff ℝ ∞ Y) (hf : Deformation (variation Y)) :
    Nonempty (Pullback O k realTrial u Y) := by
  obtain ⟨G,hg,he⟩ := extend_inverse hf
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, G (t,variation Y t x) = x := by
    filter_upwards [he] with t ht
    obtain ⟨e,he',hi⟩ := ht
    rwa [← he']
  let a := fun t z w => multiplier O Y t * P.K Y G z w t - P.M Y z w t
  obtain ⟨hr,hρ⟩ := volume_motion ho hy hf
  have ha (z w) : ContDiffAt ℝ 3 (fun t => a t z w) 0 :=
    (hr.mul ((Weight.regularity _ ho (energy_tensor_smooth hy hg) 3).contDiffAt)).sub
      ((Weight.regularity _ ho (jac_smooth hy) 3).contDiffAt)
  obtain ⟨A,hA⟩ := path_of_entries O (fun t => variation Y t '' O) a ha (by
    filter_upwards [he, substitution_energy ho hy hf hg hi] with t ht hsub
    obtain ⟨e,he',hin⟩ := ht
    obtain ⟨A,hh,hsy,heq⟩ := weak_form_entry hd ho B P.T P.dir hy hg e he' hin
    refine ⟨A,hh,hsy,fun z w => ?_⟩
    obtain ⟨hK,hM⟩ := hsub _ _ (P.dir z).1 (P.dir w).1
    rw [heq,hK,hM]
    rfl)
  have h0 (z w) : A.A 0 z w = bulk O (P.T z) (P.T w) := by
    rw [hA.self_of_nhds]
    simp only [a, multiplier_zero ho, one_mul, P.K_zero hy hg hi, P.M_zero, bulk]
  refine matrix_first A (spectral_initial hd ho P h0) ?_
  let z := lastVec k
  have hK : HasDerivAt (P.K Y G z z) (energyRate O (P.T z) Y) 0 :=
    raw_energy_rate ho hy hg hi (P.dir z).1
  have hM : HasDerivAt (P.M Y z z) (massRate O (P.T z) Y) 0 :=
    raw_mass_rate ho hy (P.dir z).1
  have hu : P.K Y G z z 0 = 1 := by
    rw [P.K_zero hy hg hi,P.energy]
    simp [planeEnergy,z,lastVec]
  have h := ((hρ.mul hK).sub hM).congr_of_eventuallyEq
    (show (fun t => A.A t z z) =ᶠ[𝓝 0] _ from hA.mono fun t ht => ht z z)
  have hh := (operator_entry_deriv A.smooth z z).unique h
  rw [hu,multiplier_zero ho,mul_one,one_mul,show P.T z = u from P.last,add_comm] at hh
  exact hh

end SpectralFrame

end Multiplicity
