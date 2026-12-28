-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.Dilation

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
namespace Surface
variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {u : Scalar d} {a : ℝ}

theorem boundary_gradient (ht : S.Tangent) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0) (x : Space d) (hx : x ∈ frontier O) :
    grad u x = S.normal u x • S.N x := by
  apply ext_inner_right ℝ
  intro v
  have hp : ⟪S.N x, v - ⟪S.N x,v⟫_ℝ • S.N x⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx]
    ring
  have h := ht u hu x hx (by filter_upwards [self_mem_nhdsWithin] with y hy; exact hz y hy)
    _ hp
  rw [map_sub, map_smul, smul_eq_mul, ← S.normal_eq] at h
  rw [real_inner_smul_left, ← grad_apply]
  linarith

theorem surface_null_derivative {W : Field d} (ht : S.Tangent) (hw : ContDiff ℝ ∞ W)
    (x : Space d) (hx : x ∈ frontier O) (hz : ∀ᶠ y in 𝓝[frontier O] x, W y = 0)
    (v : Space d) (hv : ⟪S.N x,v⟫_ℝ = 0) : fderiv ℝ W x v = 0 := by
  apply ext_inner_left ℝ
  intro b
  let L := innerSL ℝ b
  have h := ht (L ∘ W) (L.contDiff.comp hw) x hx (hz.mono fun y hy => by simp [hy]) v hv
  rw [(L.hasFDerivAt.comp x (hw.differentiable (by simp) x).hasFDerivAt).fderiv] at h
  rw [inner_zero_right]
  exact h

theorem surface_null_trace {W : Field d} (ht : S.Tangent) (hw : ContDiff ℝ ∞ W)
    (x : Space d) (hx : x ∈ frontier O) (hz : ∀ᶠ y in 𝓝[frontier O] x, W y = 0) :
    divField W x = ⟪S.N x, fderiv ℝ W x (S.N x)⟫_ℝ := by
  let L := (innerSL ℝ (S.N x)).toLinearMap
  have he : (fderiv ℝ W x).toLinearMap = L.smulRight (fderiv ℝ W x (S.N x)) := by
    ext v : 1
    have hp : ⟪S.N x, v - ⟪S.N x,v⟫_ℝ • S.N x⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, S.unit _ hx]
      ring
    have h := surface_null_derivative ht hw x hx hz _ hp
    rw [map_sub, map_smul] at h
    exact sub_eq_zero.mp h
  rw [divField, he, LinearMap.trace_smulRight]
  rfl

theorem trace_of_agreement {W Y : Field d} (ht : S.Tangent) (hw : ContDiff ℝ ∞ W)
    (hy : ContDiff ℝ ∞ Y) (x : Space d) (hx : x ∈ frontier O)
    (hz : ∀ᶠ y in 𝓝[frontier O] x, W y = Y y) :
    divField W x - divField Y x =
      ⟪S.N x, fderiv ℝ W x (S.N x)⟫_ℝ - ⟪S.N x, fderiv ℝ Y x (S.N x)⟫_ℝ := by
  have h := surface_null_trace ht (W := W-Y) (hw.sub hy) x hx
    (hz.mono fun y h' => sub_eq_zero.mpr h')
  have hd := ((hw.differentiable (by simp) x).hasFDerivAt.sub
    (hy.differentiable (by simp) x).hasFDerivAt).fderiv
  change traceMap d (fderiv ℝ (W-Y) x) = _ at h
  rw [hd, map_sub] at h
  rw [← inner_sub_right]
  exact h

theorem normal_second (ht : S.Tangent) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0) (he : ClassicalEquation O u a)
    (x : Space d) (hx : x ∈ frontier O) :
    ⟪S.N x, fderiv ℝ (grad u) x (S.N x)⟫_ℝ = -S.H x * S.normal u x := by
  have h0 : divField (grad u) x = 0 := by
    have hc : closure O ⊆ {y | divField (grad u) y = -a*u y} :=
      closure_minimal (fun y hy => he y hy)
        (isClosed_eq (div_continuous (grad_smooth hu)) (continuous_const.mul hu.continuous))
    exact (show divField (grad u) x = -a*u x from hc hx.1).trans
      (by rw [hz _ hx, mul_zero])
  have hn := S.normal_smooth hu
  have h := trace_of_agreement ht (grad_smooth hu) (Y := fun y => S.normal u y • S.N y)
    (hn.smul S.smooth) x hx (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact boundary_gradient ht hu hz y hy)
  rw [h0, div_product hn S.smooth] at h
  have hd := ((hn.differentiable (by simp) x).hasFDerivAt.smul
    (S.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  change _ = _ - ⟪S.N x, fderiv ℝ (S.normal u • S.N) x (S.N x)⟫_ℝ at h
  rw [hd] at h
  change 0 - _ = _ - ⟪S.N x, S.normal u x • fderiv ℝ S.N x (S.N x) +
    fderiv ℝ (S.normal u) x (S.N x) • S.N x⟫_ℝ at h
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, S.unit _ hx, grad_apply] at h
  unfold H
  linarith only [h]


theorem tangent_second (ht : S.Tangent) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0)
    (x : Space d) (hx : x ∈ frontier O) (hloc : ∀ᶠ y in 𝓝[frontier O] x, S.normal u y = S.normal u x)
    (v : Space d) (hv : ⟪S.N x,v⟫_ℝ = 0) :
    ⟪v, fderiv ℝ (grad u) x (S.N x)⟫_ℝ = 0 := by
  have hunit := ht (fun y => ⟪S.N y,S.N y⟫_ℝ - 1)
    ((S.smooth.inner ℝ S.smooth).sub contDiff_const) x hx (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [S.unit y hy]) v hv
  have hn := (S.smooth.differentiable (by simp) x).hasFDerivAt
  rw [((hn.inner ℝ hn).sub_const 1).fderiv] at hunit
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, real_inner_comm (S.N x) _] at hunit
  have hvan := surface_null_derivative ht (W := grad u - S.normal u x • S.N)
    ((grad_smooth hu).sub (contDiff_const.smul S.smooth)) x hx (by
      filter_upwards [hloc, self_mem_nhdsWithin] with y hy hyO
      simp only [Pi.sub_apply, Pi.smul_apply, boundary_gradient ht hu hz y hyO, hy, sub_self])
    v hv
  rw [(((grad_smooth hu).differentiable (by simp) x).hasFDerivAt.sub
    (hn.const_smul (S.normal u x))).fderiv] at hvan
  have hv' := sub_eq_zero.mp (show fderiv ℝ (grad u) x v -
    S.normal u x • fderiv ℝ S.N x v = 0 from hvan)
  rw [hessian_eq hu, (hu.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _,
    ← hessian_eq hu, hv', real_inner_smul_right]
  have hh : ⟪S.N x, fderiv ℝ S.N x v⟫_ℝ = 0 := by
    linarith only [hunit]
  rw [hh, mul_zero]

theorem classical_data (ht : S.Tangent) (hu : smoothEigen O a u)
    (he : ClassicalEquation O u a) : ClassicalData S u a :=
  ⟨he, boundary_gradient ht hu.2.1 hu.2.2, normal_second ht hu.2.1 hu.2.2 he,
    tangent_second ht hu.2.1 hu.2.2⟩

end Surface
end Multiplicity
