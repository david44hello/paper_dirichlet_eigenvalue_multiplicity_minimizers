-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the smooth volume density and its first variation by the determinant identity at the identity.
module
public import Multiplicity.Proofs.Rate
public import Multiplicity.Proofs.Deform

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

abbrev Operator (d : ℕ) := Space d →L[ℝ] Space d

variable {d : ℕ} {O : Set (Space d)} {Y : Field d}

def slope (Y : Field d) (t : ℝ) (x : Space d) : Operator d :=
  ContinuousLinearMap.id ℝ (Space d) + t • fderiv ℝ Y x

def jac (Y : Field d) (p : Cylinder d) := (slope Y p.1 p.2).det

theorem slope_deriv (hy : ContDiff ℝ ∞ Y) (t : ℝ) (x : Space d) :
    HasFDerivAt (variation Y t) (slope Y t x) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).add (((hy.differentiable (by simp) x).hasFDerivAt).const_smul t)

theorem det_smooth : ContDiff ℝ ∞ (fun A : Operator d => A.det) := by
  let b := Module.finBasis ℝ (Space d)
  let M := fun A : Operator d => LinearMap.toMatrix b b A.toLinearMap
  have hc (i j) : ContDiff ℝ ∞ (fun A => M A i j) := by
    let L : Operator d →ₗ[ℝ] ℝ :=
      { toFun := fun A => M A i j
        map_add' := fun A B => by simp [M]
        map_smul' := fun r A => by simp [M] }
    exact L.toContinuousLinearMap.contDiff
  have he : (fun A : Operator d => A.det) = fun A => (M A).det := by
    funext A
    exact (LinearMap.det_toMatrix b A.toLinearMap).symm
  rw [he]
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hc (σ i) i)

open Polynomial in
theorem det_id_rate (A : Operator d) :
    HasDerivAt (fun t : ℝ => (ContinuousLinearMap.id ℝ (Space d) + t • A).det)
      (traceMap d A) 0 := by
  let b := Module.finBasis ℝ (Space d)
  let M := LinearMap.toMatrix b b A.toLinearMap
  have he (t : ℝ) : (ContinuousLinearMap.id ℝ (Space d) + t • A).det = (1 + t • M).det := by
    change LinearMap.det (LinearMap.id + t • A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b,map_add,map_smul,LinearMap.toMatrix_id]
  have ht : traceMap d A = M.trace := LinearMap.trace_eq_matrix_trace ℝ b _
  let p := (1 + (X : Polynomial ℝ) • M.map C).det.divX.divX
  have hj : (fun t : ℝ => (ContinuousLinearMap.id ℝ (Space d) + t • A).det) =
        fun t => 1 + M.trace * t + p.eval t * t^2 :=
      funext fun t => (he t).trans (Matrix.det_one_add_smul t M)
  rw [hj,ht]
  have h := hasDerivAt_id' (0:ℝ)
  simpa [Pi.mul_def,Pi.add_def,Pi.pow_def] using ((h.const_mul M.trace).const_add 1).add ((p.hasDerivAt 0).mul (h.pow 2))

theorem jac_smooth (hy : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (jac Y) :=
  det_smooth.comp (contDiff_const.add (contDiff_fst.smul
    ((hy.fderiv_right (m := ∞) (by simp)).comp contDiff_snd)))

theorem jac_zero (Y : Field d) (x : Space d) : jac Y (0,x) = 1 := by
  have h : slope Y 0 x = ContinuousLinearMap.id ℝ (Space d) := by
    ext v : 1
    change v + (0:ℝ) • fderiv ℝ Y x v = v
    rw [zero_smul,add_zero]
  change (slope Y 0 x).det = 1
  rw [h]
  exact LinearMap.det_id

theorem jac_rate (Y : Field d) (x : Space d) :
    HasDerivAt (fun t => jac Y (t,x)) (divField Y x) 0 := det_id_rate (fderiv ℝ Y x)

theorem jac_positive (ho : Domain O) (hy : ContDiff ℝ ∞ Y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ O, 0 < jac Y (t,x) := by
  have h : ({0} : Set ℝ) ×ˢ closure O ⊆ {p | 0 < jac Y p} := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    change 0 < jac Y (t,x)
    rw [ht,jac_zero]
    exact one_pos
  obtain ⟨U,V,hU,_,hu,hv,he⟩ := generalized_tube_lemma isCompact_singleton
    ho.2.1.isCompact_closure (isOpen_lt continuous_const (jac_smooth hy).continuous) h
  filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with t ht
  exact fun x hx => he ⟨ht,hv (subset_closure hx)⟩

theorem change_variables (ho : Domain O) (hy : ContDiff ℝ ∞ Y)
    (hd : Deformation (variation Y)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ g : Scalar d, (∫ y in variation Y t '' O, g y) =
      ∫ x in O, jac Y (t,x) * g (variation Y t x) := by
  filter_upwards [jac_positive ho hy, deformation_domain ho hd] with t hpos ht
  intro g
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.1.measurableSet
    (fun x _ => (slope_deriv hy t x).hasFDerivWithinAt) ht.2.injOn g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
  exact congrArg (· * g (variation Y t x)) (abs_of_pos (hpos x hx))

end Multiplicity
