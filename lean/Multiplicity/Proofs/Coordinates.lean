-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Mode

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

theorem basis_squares (E : OrthonormalBasis (Fin d) ℝ (Space d)) (v : Space d) :
    ∑ i, ⟪E i, v⟫_ℝ ^ 2 = ⟪v,v⟫_ℝ := by
  conv_rhs => rw [← E.sum_inner_mul_inner v v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm v (E i), sq]

namespace Geometry
variable (G : Geometry S)

theorem energy_mode (l : ℕ) :
    stiffness O (G.F.mode l).val (G.F.mode l).val = eig O l := by
  have h := G.F.eigen l _ (G.F.mem l)
  rw [G.form, G.F.orth, ite_eq_left rfl, mul_one, (G.modes l).1.2.2] at h
  have hz : S.boundaryTerm (G.F.mode l).val (G.F.mode l).val = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [(G.modes l).2.2 x hx]
  rw [hz, shift] at h
  linarith

def derivativeMode (l : ℕ) (e : Space d) : SmoothField d :=
  ⟨partialD e (G.F.mode l).val, partial_smooth e (smooth_field _)⟩

def coordinateMode (l : ℕ) (e p : Space d) : SmoothField d :=
  ⟨fun x => axis p e x * (G.F.mode l).val x, (axis_smooth p e).mul (smooth_field _)⟩

theorem coordinate_project (ho : Domain O) (l : ℕ)
    (he : ClassicalEquation O (G.F.mode l).val (eig O l))
    (e p : Space d) (r : ℕ) :
    G.F.R (G.coordinateMode l e p) (G.F.mode r) =
      (eig O l - 1) * G.F.coeff r (G.coordinateMode l e p) -
      2 * G.F.coeff r (G.derivativeMode l e) := by
  let w := G.coordinateMode l e p
  let v := G.derivativeMode l e
  let f := (G.F.mode r).val
  have hf : Continuous f := (smooth_field _).continuous
  have h₁ : IntegrableOn (fun x => (eig O l - 1) * (f x * w.val x)) O volume :=
    volume_integrable ho (continuous_const.mul (hf.mul (smooth_field w).continuous))
  have h₂ : IntegrableOn (fun x => 2 * (f x * v.val x)) O volume :=
    volume_integrable ho (continuous_const.mul (hf.mul (smooth_field v).continuous))
  rw [G.project ho, G.coeff, G.coeff, l2, l2, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h₁ h₂]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  change (-Lap (fun y => axis p e y * (G.F.mode l).val y) x -
    axis p e x * (G.F.mode l).val x) * f x =
    (eig O l - 1) * (f x * (axis p e x * (G.F.mode l).val x)) -
      2 * (f x * partialD e (G.F.mode l).val x)
  rw [product_eq (smooth_field _) he e p x hx]
  ring

theorem parseval_diag (hP : G.Parseval) (w : SmoothField d) :
    HasSum (fun i => (G.F.coeff i w)^2) (∫ x in O, w.val x ^ 2) := by
  simpa only [l2, sq] using hP w w

theorem sum_deriv (ho : Domain O) (l : ℕ) (E : OrthonormalBasis (Fin d) ℝ (Space d)) :
    (∑ i, ∫ x in O, (partialD (E i) (G.F.mode l).val x)^2) = eig O l := by
  rw [← integral_finsetSum, ← G.energy_mode l]
  · apply integral_congr_ae
    filter_upwards with x
    exact basis_squares E _
  · intro i _
    exact volume_integrable ho ((partial_smooth (E i) (smooth_field _)).continuous.pow 2)

def coordinates (ho : Domain O) (hP : G.Parseval) (A : Frame G k)
    (l : ℕ) (a : ℝ) (ha : eig O l - 1 = a)
    (he : ClassicalEquation O (G.F.mode l).val (eig O l)) : Coordinates G A l a where
  m := {
    v := fun i => G.derivativeMode l (A.e i)
    x := fun i => G.coordinateMode l (A.e i) A.o
    B := fun i => ∫ x in O, (G.derivativeMode l (A.e i)).val x ^ 2
    X := fun i => ∫ x in O, (G.coordinateMode l (A.e i) A.o).val x ^ 2
    dir := fun i => (G.zero _).mpr fun x hx => by
      change axis _ _ _ * _ = 0
      rw [(G.modes l).2.2 _ hx, mul_zero]
    deriv := fun _ => G.parseval_diag hP _
    moment := fun _ => G.parseval_diag hP _
    pair := fun i => by
      have h := hP (G.coordinateMode l (A.e i) A.o) (G.derivativeMode l (A.e i))
      exact (coord_mixed ho S (A.e i) A.o (A.e.orthonormal.norm_eq_one i)
        (G.modes l).2.1 (G.modes l).2.2 (G.modes l).1.2.2) ▸ h
    coordinate := fun i r => by rw [← ha]; exact G.coordinate_project ho l he _ _ _
    gradient := by rw [← ha, show 1 + (eig O l - 1) = eig O l by ring]; exact G.sum_deriv ho l A.e
  }
  val_v := fun _ _ => rfl
  val_x := fun _ _ => rfl
  norm_v := fun _ => rfl
  norm_x := fun _ => rfl

end Geometry
end Multiplicity
