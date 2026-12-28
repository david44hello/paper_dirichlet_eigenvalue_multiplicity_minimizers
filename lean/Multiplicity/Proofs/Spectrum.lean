-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Identify the test-function spectrum, prove strict positivity and obtain bounded weak modes.
module
public import Multiplicity.Defs.Domain
public import HeatDomain.SmoothModes

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {O : Set (Space d)}

/-- The application and the heat theory use exactly the same real test spaces and energies. -/
theorem eig_eq (O : Set (Space d)) : eig O = HeatDomain.eigenvalue O := rfl

theorem regular (hd : 2 ≤ d) (ho : Domain O) : HeatDomain.RegularData O :=
  ⟨by omega, ho.1, ho.2.1, ho.2.2⟩

theorem ordered (hd : 2 ≤ d) (ho : Domain O) : Monotone (eig O) := by
  rw [eig_eq]
  exact (HeatDomain.bounded_identification (regular hd ho)).2.1

/-- No eigenvalue can be nonpositive, since its heat multiplier would be at least one
at every positive time, whereas the heat trace tends to zero. -/
theorem eig_pos (hd : 2 ≤ d) (ho : Domain O) (k : ℕ) : 0 < eig O k := by
  rw [eig_eq]
  by_contra! hk
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm : Tendsto (fun t : ℝ => 4*Real.pi*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have ht := ((tendsto_rpow_neg_atTop (show 0 < (d:ℝ)/2 by positivity)).comp hm).mul_const
    (volume O).toReal
  rw [zero_mul] at ht
  obtain ⟨t, ht0, ht1⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have h := (HeatDomain.bounded_identification (regular hd ho)).2.2.2.2 ht0
  have hle := h.summable.le_tsum k fun i _ => (Real.exp_pos _).le
  rw [h.tsum_eq] at hle
  have hlo := Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht0.le) hk)
  have hi := HeatDomain.diagonalIntegral_le ho.1 ho.2.1.measure_lt_top.ne ht0
  rw [neg_div] at hi
  exact (not_lt.mpr (hlo.trans (hle.trans hi))) ht1

/-- The bounded representatives are obtained from the heat kernel without an assumption
on the boundary. Their weak equation uses the completed Dirichlet space. -/
theorem bounded_modes (hd : 2 ≤ d) (ho : Domain O) :
    Nonempty (HeatDomain.Modes (regular hd ho)) :=
  HeatDomain.modes_exist _

/-- A nontrivial test of the variational definition, including a higher rank. -/
theorem disk_second :
    let U := Metric.ball (0 : Space 2) 1
    0 < eig U 0 ∧ eig U 0 ≤ eig U 1 ∧ (HeatDomain.dirichletUpperBounds U 1).Nonempty := by
  intro U
  have h : Domain U := ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    ⟨0, Metric.mem_ball_self one_pos⟩⟩
  exact ⟨eig_pos le_rfl h _, ordered le_rfl h (Nat.zero_le _),
    (HeatDomain.bounded_identification (regular le_rfl h)).1 1⟩

end Multiplicity
