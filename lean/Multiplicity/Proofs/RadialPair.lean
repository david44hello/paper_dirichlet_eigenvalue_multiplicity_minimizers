-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the dilation pairing by summing the coordinate integration by parts formula.
module
public import Multiplicity.Proofs.DilationFlux

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem x_dot_grad (S : Surface O) (ho : Domain O) (p : Space d)
    (E : OrthonormalBasis (Fin d) ℝ (Space d))
    (hu : ContDiff ℝ ∞ u) (hz : ∀ x ∈ frontier O, u x = 0)
    (hm : l2 O u u = 1) : l2 O u (radialD p u) = -(d:ℝ)/2 := by
  let f := fun i : Fin d => fun x => axis p (E i) x * u x * partialD (E i) u x
  have hterm (i) : (∫ x in O, f i x) = -1/2 :=
    coord_mixed ho S (E i) p (E.orthonormal.norm_eq_one i) hu hz hm
  have hs (x) : u x * radialD p u x = ∑ i, f i x := by
    unfold radialD
    rw [← sum_pair E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f axis partialD
    ring
  unfold l2
  simp_rw [hs]
  rw [integral_finsetSum]
  · simp [hterm]
    ring
  intro i _
  exact volume_integrable ho (((axis_smooth p (E i)).mul hu).continuous.mul
    (partial_smooth (E i) hu).continuous)

theorem Geometry.dilation_mass (G : Geometry S) (ho : Domain O) (k : ℕ) (p : Space d)
    (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    G.F.coeff k (G.dilation p k) = -((d:ℝ)+2)/2 := by
  let u := (G.F.mode k).val
  have hu : ContDiff ℝ ∞ u := (G.modes k).2.1
  have hm : l2 O u u = 1 := (G.modes k).1.2.2
  have h := x_dot_grad S ho p E hu (G.modes k).2.2 hm
  have h₁ : IntegrableOn (fun x => u x * radialD p u x) O volume :=
    volume_integrable ho (hu.continuous.mul (radial_smooth p hu).continuous)
  have h₂ : IntegrableOn (fun x => u x * u x) O volume :=
    volume_integrable ho (hu.continuous.mul hu.continuous)
  rw [G.coeff]
  change (∫ x in O, u x * (radialD p u x-u x)) = _
  simp only [mul_sub]
  rw [integral_sub h₁ h₂]
  unfold l2 at hm h
  linarith only [hm,h]

end Multiplicity
