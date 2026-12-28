-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Cancel the sum of the Robin boundary terms using the normal second derivative.
module
public import Multiplicity.Defs.Classical

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {S : Surface O}

theorem sum_pair (E : OrthonormalBasis (Fin d) ℝ (Space d)) (v w : Space d) :
    ∑ i, ⟪E i, v⟫_ℝ * ⟪E i, w⟫_ℝ = ⟪v,w⟫_ℝ := by
  conv_rhs => rw [← E.sum_inner_mul_inner v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm v (E i)]

theorem mixed_normal (S : Surface O) {u : Scalar d} (hu : ContDiff ℝ ∞ u)
    (e x : Space d) :
    S.normal (partialD e u) x = ⟪e, fderiv ℝ (grad u) x (S.N x)⟫_ℝ := by
  unfold Surface.normal
  rw [partial_grad e hu, hessian_eq hu, hessian_eq hu]
  exact (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

theorem sum_flux_zero {u : Scalar d} {a : ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : ClassicalData S u a) (E : OrthonormalBasis (Fin d) ℝ (Space d))
    (x : Space d) (hx : x ∈ frontier O) :
    ∑ i, (S.normal (partialD (E i) u) x + S.H x * partialD (E i) u x) *
      partialD (E i) u x = 0 := by
  simp only [mixed_normal S hu, partialD, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, sum_pair E]
  rw [real_inner_comm (grad u x) _, hc.normal _ hx, real_inner_smul_left, hc.nn _ hx,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx]
  ring

namespace Geometry
variable (G : Geometry S)

theorem boundary_energy (ho : Domain O) (w : SmoothField d) (a : ℝ)
    (he : ClassicalEquation O w.val a) :
    G.F.R w w = (a-1) * (∫ x in O, w.val x^2) +
      ∫ x, (S.normal w.val x + S.H x * w.val x) * w.val x ∂S.area := by
  rw [G.green ho, ← integral_const_mul]
  apply congrArg (· + _)
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  change (-Lap w.val x - w.val x) * w.val x = _
  rw [he x hx]
  ring

theorem derivative_trace (ho : Domain O) (l : ℕ)
    (hc : ClassicalData S (G.F.mode l).val (eig O l))
    (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    ∑ i, G.F.R (G.derivativeMode l (E i)) (G.derivativeMode l (E i)) =
      (eig O l - 1) * eig O l := by
  have hu := smooth_field (G.F.mode l)
  have he i := G.boundary_energy ho (G.derivativeMode l (E i)) (eig O l)
    (derivative_eq ho hu hc.equation (E i))
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht := G.sum_deriv ho l E
  change (∑ i, ∫ x in O, (G.derivativeMode l (E i)).val x ^ 2) = eig O l at ht
  rw [ht, ← integral_finsetSum]
  · suffices (∫ x, ∑ i, (S.normal (partialD (E i) (G.F.mode l).val) x +
        S.H x * partialD (E i) (G.F.mode l).val x) * partialD (E i) (G.F.mode l).val x
          ∂S.area) = 0 from add_eq_left.mpr this
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    exact sum_flux_zero hu hc E x hx
  · intro i _
    have hv := smooth_field (G.derivativeMode l (E i))
    exact S.integrable ho (((S.normal_smooth hv).continuous.add
      (S.H_continuous.mul hv.continuous)).mul hv.continuous)

end Geometry
end Multiplicity
