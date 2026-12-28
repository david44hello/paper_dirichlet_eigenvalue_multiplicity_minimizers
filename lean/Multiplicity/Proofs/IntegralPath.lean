-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Differentiate smooth coefficient fields against fixed integrable weights on a bounded open set.
module
public import Multiplicity.Proofs.Material

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem at_time_deriv {F : Cylinder d → E} (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : Space d) :
    HasDerivAt (fun s => F (s,x)) (timeD F (t,x)) t := by
  simpa [timeD,timeUnit,Prod.mk_add_mk,Prod.smul_mk] using
    ray_derivative hf ((0:ℝ),x) (timeUnit d) t

/-- A family of continuous linear scalar evaluations with integrable operator norm bound. -/
structure Weight (O : Set (Space d)) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : Space d → E →L[ℝ] ℝ
  m : Scalar d
  integ : IntegrableOn m O volume
  bound : ∀ x v, ‖L x v‖ ≤ m x * ‖v‖
  meas : ∀ A : Space d → E, Continuous A →
    AEStronglyMeasurable (fun x => L x (A x)) (volume.restrict O)

namespace Weight
variable (W : Weight O E) {F : Cylinder d → E}

def eval (F : Cylinder d → E) (t : ℝ) := ∫ x in O, W.L x (F (t,x))

theorem integrable (ho : Domain O) (hf : Continuous F) (t : ℝ) :
    IntegrableOn (fun x => W.L x (F (t,x))) O volume := by
  have hh : Continuous (fun x => F (t,x)) := hf.comp (continuous_const.prodMk continuous_id)
  exact (W.integ.mul_continuousOn_of_subset hh.norm.continuousOn ho.1.measurableSet
    ho.2.1.isCompact_closure subset_closure).mono' (W.meas _ hh)
      (Eventually.of_forall fun x => W.bound _ _)

theorem derivative (ho : Domain O) (hf : ContDiff ℝ ∞ F) (t : ℝ) :
    HasDerivAt (W.eval F) (W.eval (timeD F) t) t := by
  let I := Icc (t-1) (t+1)
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (I ×ˢ closure O) := isCompact_Icc.prod ho.2.1.isCompact_closure
  have hd := (smooth_time hf).continuous
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict O)
    (F := fun s x => W.L x (F (s,x))) (F' := fun s x => W.L x (timeD F (s,x)))
    (bound := fun x => |W.m x| * B) hI
    (Eventually.of_forall fun s => (W.integrable ho hf.continuous s).aestronglyMeasurable)
    (W.integrable ho hf.continuous t) (W.integrable ho hd t).aestronglyMeasurable ?_
    (W.integ.abs.mul_const _) ?_).2
  · filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    intro s hs
    exact (W.bound x _).trans (mul_le_mul (le_abs_self _) (hB (s,x)
      ⟨hs,subset_closure hx⟩) (norm_nonneg _) (abs_nonneg _))
  · exact Eventually.of_forall fun x s _ =>
      (W.L x).hasFDerivAt.comp_hasDerivAt s (at_time_deriv hf s x)

theorem regularity (ho : Domain O) (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ n (W.eval F) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t =>
      (W.derivative ho hf t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (W.derivative ho hf t).differentiableAt,by simp,?_⟩
    rw [show deriv (W.eval F) = W.eval (timeD F) from funext fun t => (W.derivative ho hf t).deriv]
    exact ih (smooth_time hf)

end Weight

end Multiplicity
