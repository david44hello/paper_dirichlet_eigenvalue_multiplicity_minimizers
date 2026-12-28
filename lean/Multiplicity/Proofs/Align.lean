-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Choose the centroid and rotate the first coordinate toward the two-mode projection by a reflection.
module
public import Multiplicity.Proofs.Calculus
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {O : Set (Space d)} {S : Surface O}

theorem align_vector (hd : 2 ≤ d) (w : Space d) :
    ∃ E : OrthonormalBasis (Fin d) ℝ (Space d),
      ∀ i : Fin d, i.val ≠ 0 → inner ℝ (E i) w = 0 := by
  let j : Fin d := ⟨0,by omega⟩
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  by_cases h : w = 0
  · exact ⟨B, by simp [h]⟩
  let z := ‖w‖⁻¹ • w
  have hz : ‖B j‖ = ‖z‖ := by
    rw [B.orthonormal.norm_eq_one]
    simp [z, norm_smul, norm_ne_zero_iff.mpr h]
  let L := Submodule.reflection (ℝ ∙ (B j - z))ᗮ
  let E := B.map L
  have hj : E j = z := Submodule.reflection_sub hz
  refine ⟨E, fun i hi => ?_⟩
  have hn : i ≠ j := fun h => hi (congrArg Fin.val h)
  have ho : inner ℝ (E i) (E j) = 0 := E.orthonormal.2 hn
  rw [hj] at ho
  change inner ℝ (E i) (‖w‖⁻¹ • w) = 0 at ho
  rw [real_inner_smul_right] at ho
  exact (mul_eq_zero.mp ho).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr h))

theorem area_centroid (ho : Domain O) :
    ∃ p : Space d, ∀ e : Space d, (∫ x in O, inner ℝ e (x-p)) = 0 := by
  let p := (volume.real O)⁻¹ • ∫ x in O, x
  have hi : IntegrableOn (fun x : Space d => x) O volume := volume_integrable ho continuous_id
  have hc : IntegrableOn (fun _ => p) O volume := integrableOn_const ho.2.1.measure_lt_top.ne
  refine ⟨p, fun e => ?_⟩
  have hsub : IntegrableOn (fun x => x-p) O volume := hi.sub hc
  rw [integral_inner hsub, integral_sub hi hc, setIntegral_const]
  unfold p
  rw [smul_inv_smul₀ (volume_pos ho).ne', sub_self, inner_zero_right]

theorem geometry_frame {k : ℕ} (G : Geometry S) (hd : 2 ≤ d) (ho : Domain O) :
    Nonempty (G.Frame k) := by
  let w := fun x => (G.F.mode k).val x • grad (G.F.mode (k-1)).val x
  have hw : IntegrableOn w O volume :=
    volume_integrable ho ((smooth_field (G.F.mode k)).continuous.smul
      (grad_smooth (smooth_field (G.F.mode (k-1)))).continuous)
  obtain ⟨E,hE⟩ := align_vector hd (∫ x in O, w x)
  obtain ⟨p,hp⟩ := area_centroid ho
  refine ⟨⟨E,p,fun i => hp (E i),fun i hi => ?_⟩⟩
  have h := hE i hi
  rw [← integral_inner hw] at h
  simpa only [w, real_inner_smul_right, l2] using h

end Multiplicity
