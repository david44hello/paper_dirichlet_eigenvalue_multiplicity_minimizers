-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Give concrete domain examples and show convex slices are stacks in every fixed unit direction.
module
public import Multiplicity.Proofs.Isotropy

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Metric Set
open scoped ContDiff

theorem convex_sections {d : ℕ} {O : Set (Space d)} (hc : Convex ℝ O) (e : Space d) (r : ℝ) :
    Convex ℝ (O ∩ {x | ⟪e,x⟫_ℝ = r}) := by
  apply hc.inter
  intro x hx y hy a b _ _ hab
  change ⟪e,x⟫_ℝ = r at hx
  change ⟪e,y⟫_ℝ = r at hy
  change ⟪e,a • x + b • y⟫_ℝ = r
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy,
    ← add_mul, hab, one_mul]

theorem stack_of_convex {d : ℕ} (hd : 2 ≤ d) {O : Set (Space d)}
    (hc : Convex ℝ O) : Stack O := by
  let i : Fin d := ⟨0, by omega⟩
  exact ⟨EuclideanSpace.single i 1, by simp, Filter.Eventually.of_forall (convex_sections hc _)⟩

theorem identity_deformation (d : ℕ) : Deformation (fun _ => (id : Field d)) := by
  refine ⟨rfl, fun _ => id, Filter.Eventually.of_forall fun t => ?_⟩
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => ⟨contDiffAt_snd, contDiffAt_snd⟩⟩

/-- The unit disk is a smooth bounded open set and a competitor in the stack problem. -/
theorem disk_example :
    let O := ball (0 : Space 2) 1
    Domain O ∧ Smooth O ∧ Convex ℝ O ∧ Stack O ∧ 0 < pressure O := by
  intro O
  have ho : Domain O := ⟨isOpen_ball, isBounded_ball, 0, mem_ball_self one_pos⟩
  have hc : Convex ℝ O := convex_ball _ _
  refine ⟨ho, ?_, hc, stack_of_convex le_rfl hc, pressure_pos le_rfl ho⟩
  intro x hx
  have hn : ‖x‖ = 1 := by simpa [O, frontier_ball] using hx
  let f : Scalar 2 := fun y => ⟪y,y⟫_ℝ - 1
  refine ⟨f, ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).contDiffAt, by simp [f, hn], ?_, ?_⟩
  · have hder := ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).sub_const 1
    intro hzero
    have he := congrArg (fun g : Space 2 →L[ℝ] ℝ => g x) (hder.fderiv.symm.trans hzero)
    simp [hn] at he
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [O, mem_ball, dist_zero_right, f, real_inner_self_eq_norm_sq]
    constructor <;> intro hh <;> nlinarith [norm_nonneg y]

end Multiplicity
