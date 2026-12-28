-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.InteriorJet
public import Multiplicity.Defs.Path
public import Multiplicity.Proofs.Quadratic

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}
    {p e n : Space d} {r : ℝ}

theorem lap_constant (a : ℝ) (x : Space d) :
    Lap (fun _ : Space d => a) x = 0 := by
  have hg : grad (fun _ : Space d => a) = fun _ => 0 := by
    ext y : 1
    apply ext_inner_right ℝ
    intro v
    rw [← grad_apply]
    simp
  rw [Lap,hg]
  simp [divField]

theorem lap_multiple (a : ℝ) (hu : ContDiff ℝ ∞ u) (x : Space d) :
    Lap (fun y => a * u y) x = a * Lap u x := by
  rw [Lap_mul contDiff_const hu,lap_constant]
  simp [grad,gradient]

def quadraticBarrier (p n : Space d) (δ K A D : ℝ) : Scalar d :=
  ((fun _ => δ) - (fun y => K * radiusHalf p y)) +
    (fun y => A * ((axis p n y) * (axis p n y + 2*D)))

theorem barrier_smooth (p n : Space d) (δ K A D : ℝ) :
    ContDiff ℝ ∞ (quadraticBarrier p n δ K A D) :=
  (contDiff_const.sub (contDiff_const.mul (radiusHalf_smooth p))).add
    (contDiff_const.mul ((axis_smooth p n).mul ((axis_smooth p n).add contDiff_const)))

theorem barrier_lap (p : Space d) (hn : ‖n‖ = 1) (δ K A D : ℝ) (x : Space d) :
    Lap (quadraticBarrier p n δ K A D) x = 2*A - K*d := by
  have hl : ContDiff ℝ ∞ (fun y => axis p n y + 2*D) :=
    (axis_smooth p n).add contDiff_const
  have he : Lap (fun y => axis p n y + 2*D) x = 0 := by
    change Lap (axis p n + fun _ => 2*D) x = 0
    rw [Lap_add (axis_smooth p n) contDiff_const, Lap_axis,lap_constant,add_zero]
  have hg : grad (fun y => axis p n y + 2*D) x = n := by
    change grad (axis p n + fun _ => 2*D) x = n
    rw [grad_plus (axis_smooth p n) contDiff_const,axis_grad]
    simp [grad,gradient]
  have h₁ : ContDiff ℝ ∞ ((fun _ : Space d => δ) - fun y => K * radiusHalf p y) :=
    contDiff_const.sub (contDiff_const.mul (radiusHalf_smooth p))
  have h₂ := (axis_smooth p n).mul hl
  rw [quadraticBarrier, Lap_add h₁ (contDiff_const.mul h₂)]
  change Lap (fun y => δ - K * radiusHalf p y) x + _ = _
  rw [Lap_sub contDiff_const (contDiff_const.mul (radiusHalf_smooth p)),lap_constant,
    lap_multiple K (radiusHalf_smooth p),radiusHalf_lap,lap_multiple A h₂,
    Lap_mul (axis_smooth p n) hl,he,Lap_axis,axis_grad,hg,real_inner_self_eq_norm_sq,hn]
  ring

theorem barrier_exists (ho : Domain O) (p : Space d) (hn : ‖n‖ = 1)
    (hp : ∀ y ∈ O, ⟪n,y-p⟫_ℝ ≤ 0) {δ M B ρ : ℝ}
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : 0 < ρ) :
    ∃ b : Scalar d, ContDiff ℝ ∞ b ∧ b p = δ ∧ (∀ x ∈ O, Lap b x = B) ∧
      ∀ x ∈ closure O, b x ≤ δ ∧ (x ∉ ball p ρ → b x ≤ -M) := by
  obtain ⟨D,hD⟩ := ho.2.1.isCompact_closure.exists_bound_of_continuousOn
    (axis_smooth p n).continuous.continuousOn
  have hq : closure O ⊆ {x | axis p n x ≤ 0} :=
    closure_minimal (fun x hx => hp x hx) (isClosed_le (axis_smooth _ _).continuous continuous_const)
  let K := (2*(M+δ))/ρ^2
  let A := (B+K*d)/2
  have hk : 0 ≤ K := by unfold K; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨quadraticBarrier p n δ K A D,barrier_smooth _ _ _ _ _ _,?_,?_,?_⟩
  · simp [quadraticBarrier,radiusHalf,axis]
  · intro x _
    rw [barrier_lap p hn]
    unfold A
    ring
  intro x hx
  have hx' : axis p n x ≤ 0 := hq hx
  have hx'' : |axis p n x| ≤ D := hD x hx
  have hnon : A * (axis p n x * (axis p n x + 2*D)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos ha
    apply mul_nonpos_of_nonpos_of_nonneg hx'
    linarith only [(abs_le.mp hx'').1, (abs_nonneg _).trans hx'']
  simp only [quadraticBarrier,Pi.add_apply,Pi.sub_apply,radiusHalf]
  constructor
  · linarith only [hnon,mul_nonneg hk (sq_nonneg ‖x-p‖)]
  intro hxout
  have hs : ρ ≤ ‖x-p‖ := by simpa [mem_ball,dist_eq_norm] using hxout
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hs 2) hk
  rw [show K*ρ^2 = 2*(M+δ) from div_mul_cancel₀ _ (by positivity)] at hmul
  linarith only [hnon,hmul]

end Multiplicity
