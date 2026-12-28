-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.InteriorJet
public import Multiplicity.Defs.Path
public import Multiplicity.Proofs.IntegralPath

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {u : Scalar d} {p : Space d} {r : ℝ}

def liftWeight (ho : Domain O) (hu : InteriorH1 O u) : Weight O ℝ where
  L x := u x • ContinuousLinearMap.id ℝ ℝ
  m x := ‖u x‖
  integ := by
    let _ : IsFiniteMeasure (volume.restrict O) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact ho.2.1.measure_lt_top⟩
    exact (hu.2.1.integrable (by norm_num)).norm
  bound x a := by simp
  meas _ hc := hu.2.1.aestronglyMeasurable.mul hc.aestronglyMeasurable

theorem cosh_parts (s : ℝ) {f g h : ℝ → ℝ} (hs : HasCompactSupport f)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) :
    (∫ t, (s * Real.cosh t) * h t) = ∫ t, (s * Real.cosh t) * f t := by
  let A := fun t => s * Real.cosh t
  let B := fun t => s * Real.sinh t
  have hA : Continuous A := continuous_const.mul Real.continuous_cosh
  have hB : Continuous B := continuous_const.mul Real.continuous_sinh
  have h₀ : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h₁ : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hs' : HasCompactSupport g := (show deriv f = g from funext fun x => (hf x).deriv) ▸ hs.deriv
  have hs'' : HasCompactSupport h := (show deriv g = h from funext fun x => (hg x).deriv) ▸ hs'.deriv
  have H₁ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := A) (u' := B) (v := g) (v' := h) (fun t _ => (Real.hasDerivAt_cosh t).const_mul s)
    (fun t _ => hg t) ((hA.mul hc).integrable_of_hasCompactSupport hs''.mul_left)
    ((hB.mul h₁).integrable_of_hasCompactSupport hs'.mul_left)
    ((hA.mul h₁).integrable_of_hasCompactSupport hs'.mul_left)
  have H₂ := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := B) (u' := A) (v := f) (v' := g) (fun t _ => (Real.hasDerivAt_sinh t).const_mul s)
    (fun t _ => hf t) ((hB.mul h₁).integrable_of_hasCompactSupport hs'.mul_left)
    ((hA.mul h₀).integrable_of_hasCompactSupport hs.mul_left)
    ((hB.mul h₀).integrable_of_hasCompactSupport hs.mul_left)
  exact H₁.trans ((congrArg Neg.neg H₂).trans (neg_neg _))

theorem parts_time (ho : Domain O) (hu : InteriorH1 O u) {q : Path d}
    (hq : CylinderTest p r q) (s : ℝ) :
    (∫ t : ℝ, (s * Real.cosh t) * ∫ x in O, u x * timeD (timeD q) (t,x)) =
    ∫ t : ℝ, (s * Real.cosh t) * ∫ x in O, u x * q (t,x) := by
  let W := liftWeight ho hu
  have hs : HasCompactSupport (W.eval q) := by
    refine (isCompact_Icc (a := -r) (b := r)).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hout
    have hz : ∀ x, q (t,x) = 0 := by
      intro x
      by_contra hne
      exact hout (Ioo_subset_Icc_self (hq.2 (subset_tsupport q hne)).1)
    apply ht
    unfold Weight.eval
    simp_rw [hz,map_zero,integral_zero]
  exact cosh_parts s hs (W.derivative ho hq.1) (W.derivative ho (smooth_time hq.1))
    (W.regularity ho (smooth_time (smooth_time hq.1)) 1).continuous

end Multiplicity
