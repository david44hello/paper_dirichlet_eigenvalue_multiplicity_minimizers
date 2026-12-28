-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the signed third moment test on smooth modes by computing its full Robin energy.
module
public import Multiplicity.Proofs.Rellich
public import Multiplicity.Proofs.StressFields

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d}

theorem quad_bulk_sum (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (p : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    ∑ i, (∫ x in O, 2 * (axis p (E i) x * u x) * quadDeriv p (E i) u x) =
      ∫ x in O, u x * ⟪radialField p x, grad u x⟫_ℝ := by
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    calc
      _ = 2 * u x * (∑ i, axis p (E i) x * ⟪quad p (E i) x, grad u x⟫_ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold quadDeriv
        ring
      _ = _ := by rw [sum_quad, radialField, real_inner_smul_left, radiusHalf]; ring
  · intro i _
    apply volume_integrable ho
    exact (continuous_const.mul ((axis_smooth p (E i)).continuous.mul hu.continuous)).mul
      (quadDeriv_smooth p (E i) hu).continuous

theorem quad_boundary_sum (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (hc : ClassicalData S u 1) (hp : S.PressureLaw u)
    (p : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    ∑ i, (∫ x, S.normal u x * axis p (E i) x * quadDeriv p (E i) u x ∂S.area) =
      ∫ x, (pressure O / 2) * ⟪S.N x, radialField p x⟫_ℝ ∂S.area := by
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [S.support] with x hx
    calc
      _ = (S.normal u x)^2 * (∑ i, axis p (E i) x * ⟪quad p (E i) x, S.N x⟫_ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [quadDeriv, hc.normal x hx, real_inner_smul_right]
        ring
      _ = _ := by
        rw [sum_quad, hp x hx, radialField, real_inner_smul_right, radiusHalf,
          real_inner_comm (S.N x) (x-p)]
        ring
  · intro i _
    exact S.integrable ho (((S.normal_smooth hu).continuous.mul
      (axis_smooth p (E i)).continuous).mul (quadDeriv_smooth p (E i) hu).continuous)

namespace Geometry
variable (G : Geometry S)

def gMode (k : ℕ) (p e : Space d) : SmoothField d :=
  ⟨quadDeriv p e (G.F.mode k).val, quadDeriv_smooth p e (smooth_field _)⟩

theorem g_energy (hd : d = 2) (ho : Domain O)
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (p e : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    G.F.R (G.gMode k p e) (G.gMode k p e) =
      (∫ x in O, 2 * (axis p e x * (G.F.mode k).val x) * quadDeriv p e (G.F.mode k).val x) +
      ∫ x, S.normal (G.F.mode k).val x * axis p e x * quadDeriv p e (G.F.mode k).val x
        ∂S.area := by
  rw [G.green ho]
  have hu := (G.modes k).2.1
  congr 1
  · apply setIntegral_congr_fun ho.1.measurableSet
    intro x hx
    exact congrArg (· * (G.gMode k p e).val x) (quad_lap hd p e E ho hu hc.equation x hx)
  · apply integral_congr_ae
    filter_upwards [S.support] with x hx
    exact congrArg (· * (G.gMode k p e).val x) (quadDeriv_flux p e hu hc hp x hx)

theorem g_trace (hd : d = 2) (ho : Domain O)
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (T : DerivativeTests G k) :
    ∑ i, G.F.R (G.gMode k T.A.o (T.A.e i)) (G.gMode k T.A.o (T.A.e i)) =
      2 * (T.A.areaMoment - ∑ i, T.high.m.X i) := by
  have hu := (G.modes k).2.1
  have hz := (G.modes k).2.2
  simp_rw [fun i => G.g_energy hd ho hc hp T.A.o (T.A.e i) T.A.e]
  rw [Finset.sum_add_distrib, quad_bulk_sum ho hu, quad_boundary_sum ho hu hc hp,
    integrated_area hd, integrated_radial hd ho S hu hz, summed_variance ho T.A T.high]
  unfold Frame.areaMoment variance
  ring

theorem g_force (hd : d = 2) (ho : Domain O)
    (hc : ClassicalData S (G.F.mode k).val 1) (T : DerivativeTests G k)
    (i : Fin d) (l : ℕ) :
    G.F.R (G.gMode k T.A.o (T.A.e i)) (G.F.mode l) = 2 * G.F.coeff l (T.high.m.x i) := by
  rw [G.project ho, G.coeff, l2, ← integral_const_mul]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  change (-Lap (quadDeriv T.A.o (T.A.e i) (G.F.mode k).val) x -
    quadDeriv T.A.o (T.A.e i) (G.F.mode k).val x) * (G.F.mode l).val x =
    2 * ((G.F.mode l).val x * (T.high.m.x i).val x)
  rw [quad_lap hd _ _ T.A.e ho (G.modes k).2.1 hc.equation x hx, T.high.val_x]
  unfold axis
  ring

end Geometry
end Multiplicity
