-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Evaluate the dilation forcing and the boundary consequence of pointwise pressure.
module
public import Multiplicity.Proofs.DerivativeTrace

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u v : Scalar d} {a : ℝ}

def radialD (p : Space d) (u : Scalar d) (x : Space d) := ⟪x-p,grad u x⟫_ℝ
def dilationD (p : Space d) (u : Scalar d) (x : Space d) := radialD p u x - u x

theorem radial_smooth (p : Space d) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (radialD p u) :=
  (contDiff_id.sub contDiff_const).inner ℝ (grad_smooth hu)

theorem Lap_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Space d) :
    Lap (u+v) x = Lap u x + Lap v x := by
  have hg : grad (u+v) = fun y => grad u y + grad v y := by
    ext y : 1
    apply ext_inner_right ℝ
    intro w
    rw [inner_add_left, ← grad_apply, ← grad_apply, ← grad_apply,
      ((hu.differentiable (by simp) y).hasFDerivAt.add (hv.differentiable (by simp) y).hasFDerivAt).fderiv]
    rfl
  unfold Lap
  rw [hg, div_sum (grad_smooth hu) (grad_smooth hv)]

theorem Lap_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Space d) :
    Lap (fun y => u y - v y) x = Lap u x - Lap v x := by
  have h := Lap_add (u := u-v) (hu.sub hv) hv x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem Lap_finsum {ι : Type*} (s : Finset ι) (f : ι → Scalar d)
    (h : ∀ i, ContDiff ℝ ∞ (f i)) (x : Space d) :
    Lap (∑ i ∈ s, f i) x = ∑ i ∈ s, Lap (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ContDiff ℝ ∞ (0 : Scalar d) := contDiff_const
    have hh := Lap_add h0 h0 x
    rw [add_zero] at hh
    linarith
  | @insert i s hi ih =>
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      rw [show (∑ j ∈ s, f j) = (fun x => ∑ j ∈ s, f j x) by ext; rw [Finset.sum_apply]]
      exact ContDiff.sum fun j _ => h j
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Lap_add (h i) hs, ih]

theorem radial_forcing (p : Space d) (E : OrthonormalBasis (Fin d) ℝ (Space d))
    (ho : Domain O) (hu : ContDiff ℝ ∞ u) (he : ClassicalEquation O u a)
    (x : Space d) (hx : x ∈ O) :
    Lap (radialD p u) x = -a * radialD p u x - 2*a*u x := by
  let f := fun i : Fin d => fun y => axis p (E i) y * partialD (E i) u y
  have hsum : radialD p u = ∑ i, f i := by
    ext z
    rw [Finset.sum_apply]
    exact (sum_pair E (z-p) (grad u z)).symm
  have hh (i) : ContDiff ℝ ∞ (f i) := (axis_smooth _ _).mul (partial_smooth _ hu)
  have hterm (i) : Lap (f i) x = -a * f i x +
      2 * ⟪E i, fderiv ℝ (grad u) x (E i)⟫_ℝ := by
    unfold f
    rw [Lap_mul (axis_smooth _ _) (partial_smooth _ hu),
      derivative_eq ho hu he _ x hx, Lap_axis, axis_grad, partial_grad _ hu]
    ring
  rw [hsum, Lap_finsum _ f hh, Finset.sum_apply]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ht := LinearMap.trace_eq_sum_inner (fderiv ℝ (grad u) x).toLinearMap E
  change Lap u x = ∑ i, ⟪E i, fderiv ℝ (grad u) x (E i)⟫_ℝ at ht
  rw [← ht, he x hx]
  ring

theorem pressure_local (hu : ContDiff ℝ ∞ u) (hp : S.PressureLaw u)
    (x : Space d) (hx : x ∈ frontier O) :
    ∀ᶠ y in 𝓝[frontier O] x, S.normal u y = S.normal u x := by
  by_cases h : S.normal u x = 0
  · filter_upwards [self_mem_nhdsWithin] with y hy
    nlinarith only [h, hp x hx, hp y hy]
  have hn : S.normal u x + S.normal u x ≠ 0 := by intro ha; exact h (by linarith)
  have ht : ∀ᶠ y in 𝓝 x, S.normal u y + S.normal u x ≠ 0 :=
    (isOpen_ne_fun ((S.normal_smooth hu).continuous.add continuous_const)
      continuous_const).mem_nhds hn
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyO
  have hm : (S.normal u y - S.normal u x) * (S.normal u y + S.normal u x) = 0 := by
    linarith only [hp y hyO, hp x hx]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hy)

theorem hessian_normal (hu : ContDiff ℝ ∞ u) (hc : ClassicalData S u a)
    (hp : S.PressureLaw u) (x : Space d) (hx : x ∈ frontier O) :
    fderiv ℝ (grad u) x (S.N x) = (-S.H x * S.normal u x) • S.N x := by
  apply ext_inner_left ℝ
  intro e
  have htan : ⟪S.N x, e - ⟪S.N x,e⟫_ℝ • S.N x⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx]
    ring
  have ht := hc.tangential x hx (pressure_local hu hp x hx) _ htan
  rw [inner_sub_left, real_inner_smul_left, hc.nn x hx] at ht
  rw [real_inner_smul_right, real_inner_comm (S.N x) e]
  linarith

end Multiplicity
