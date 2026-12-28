-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Apply the first-order Reynolds theorem twice and compute the mean-curvature term for normal speeds.
module
public import Multiplicity.Proofs.Rate
public import Multiplicity.Proofs.BoundaryCalculus
public import Multiplicity.Proofs.MovingDensity

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

/-- First-order Reynolds formula in divergence form along a smooth affine perturbation.
The Eulerian velocity and the scalar derivatives are used only near time zero. -/
def ReynoldsFirst (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (Y : Field d), Domain O → Smooth O → ContDiff ℝ ∞ Y →
    Deformation (variation Y) →
    ∃ V : Cylinder d → Space d, ContDiff ℝ ∞ V ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x, V (t,variation Y t x) = Y x) ∧
      ∀ q : Path d, ContDiff ℝ ∞ q →
        ContDiffAt ℝ 2 (moving O Y q) 0 ∧
          deriv (moving O Y q) =ᶠ[𝓝 0] moving O Y (transportRate V q)

variable {d : ℕ} {O : Set (Space d)} {S : Surface O} {f : Scalar d}
    {Y : Field d} {V : Cylinder d → Space d} {q : Path d}

theorem trace_normal_field (ht : S.Tangent) (hY : ContDiff ℝ ∞ Y)
    (hf : ContDiff ℝ ∞ f) (hv : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (x : Space d) (hx : x ∈ frontier O) :
    divField Y x - ⟪S.N x, fderiv ℝ Y x (S.N x)⟫_ℝ = f x * S.H x := by
  have h := Surface.trace_of_agreement ht hY (Y := fun y => f y • S.N y)
    (hf.smul S.smooth) x hx (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hv y hy)
  rw [div_product hf S.smooth] at h
  have hd := ((hf.differentiable (by simp) x).hasFDerivAt.smul
    (S.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  change _ = _ - ⟪S.N x, fderiv ℝ (f • S.N) x (S.N x)⟫_ℝ at h
  rw [hd] at h
  change _ - _ = _ - ⟪S.N x, f x • fderiv ℝ S.N x (S.N x) +
    fderiv ℝ f x (S.N x) • S.N x⟫_ℝ at h
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, S.unit _ hx, grad_apply] at h
  unfold Surface.H
  linarith only [h]

theorem rate_integral (ho : Domain O) (hY : ContDiff ℝ ∞ Y)
    (hn : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (h0 : atZero V = Y) (hq : ContDiff ℝ ∞ q) :
    moving O Y (transportRate V q) 0 = (∫ x in O, timeD q (0,x)) + flux S f (atZero q) := by
  have h1 := smooth_initial (smooth_time hq)
  have h2 := (smooth_initial hq).smul hY
  have hi : IntegrableOn (fun x => timeD q (0,x)) O volume :=
    volume_integrable ho h1.continuous
  have hd := volume_integrable ho (div_continuous h2)
  rw [moving_zero]
  change (∫ x in O, timeD q (0,x) + divField (atZero q • atZero V) x) = _
  rw [h0, integral_add hi hd, S.gauss _ h2]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  change ⟪S.N x,atZero q x • Y x⟫_ℝ = f x * atZero q x
  simp only [hn x hx, real_inner_smul_right, real_inner_self_eq_norm_sq,
    S.unit x hx]
  ring

def firstFlux (q : Path d) (V : Cylinder d → Space d) : Field d :=
  atZero (q • timeD V + timeD q • V)

theorem rate_boundary (ht : S.Tangent) (hY : ContDiff ℝ ∞ Y) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (h0 : atZero V = Y) (h1 : atZero (timeD V) = fun x => -fderiv ℝ Y x (Y x))
    (hq : ContDiff ℝ ∞ q) (x : Space d) (hx : x ∈ frontier O) :
    ⟪S.N x,firstFlux q V x⟫_ℝ + f x * atZero (transportRate V q) x =
      2 * (f x * atZero (timeD q) x) +
        (f x)^2 * (S.normal (atZero q) x + S.H x * atZero q x) := by
  change ⟪S.N x,atZero q x • atZero (timeD V) x + atZero (timeD q) x • atZero V x⟫_ℝ +
    f x * (atZero (timeD q) x + divField (fun y => atZero q y • atZero V y) x) = _
  rw [h0,h1,div_product (smooth_initial hq) hY]
  have hh := trace_normal_field ht hY hf hn x hx
  rw [show divField Y x = f x * S.H x + ⟪S.N x, fderiv ℝ Y x (S.N x)⟫_ℝ
    by linarith only [hh]]
  simp only [hn x hx, map_smul, inner_add_right, real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, S.unit x hx, Surface.normal,
    real_inner_comm (S.N x) (grad (atZero q) x)]
  ring


theorem rate_acceleration (ho : Domain O) (ht : S.Tangent) (hY : ContDiff ℝ ∞ Y)
    (hf : ContDiff ℝ ∞ f) (hn : ∀ x ∈ frontier O, Y x = f x • S.N x)
    (hv : ContDiff ℝ ∞ V) (h0 : atZero V = Y)
    (h1 : atZero (timeD V) = fun x => -fderiv ℝ Y x (Y x))
    (hq : ContDiff ℝ ∞ q) :
    moving O Y (transportRate V (transportRate V q)) 0 =
      (∫ x in O, timeD (timeD q) (0,x)) + 2 * flux S f (atZero (timeD q)) +
        fluxRate S f (atZero q) := by
  have hp : ContDiff ℝ ∞ (firstFlux q V) :=
    ((hq.smul (smooth_time hv)).add ((smooth_time hq).smul hv)).comp
      (contDiff_const.prodMk contDiff_id)
  have hq' := smooth_initial (smooth_time hq)
  have ha : IntegrableOn (fun x => atZero (timeD (timeD q)) x) O volume :=
    volume_integrable ho (smooth_initial (smooth_time (smooth_time hq))).continuous
  have hb := volume_integrable ho (div_continuous hp)
  have hN : Continuous (fun x => ⟪S.N x,firstFlux q V x⟫_ℝ) :=
    S.smooth.continuous.inner hp.continuous
  have i1 := S.integrable ho hN
  have i2 : Integrable (fun x => f x * atZero (transportRate V q) x) S.area :=
    S.integrable ho (hf.continuous.mul (smooth_initial (smooth_rate hv hq)).continuous)
  have i3 : Integrable (fun x => 2 * (f x * atZero (timeD q) x)) S.area :=
    S.integrable ho (continuous_const.mul (hf.continuous.mul hq'.continuous))
  have i4 : Integrable (fun x => f x^2 * (S.normal (atZero q) x + S.H x * atZero q x)) S.area :=
    S.integrable ho ((hf.continuous.pow 2).mul
      ((S.normal_smooth (smooth_initial hq)).continuous.add
        (S.H_continuous.mul (smooth_initial hq).continuous)))
  rw [rate_integral ho hY hn h0 (smooth_rate hv hq), rate_time hv hq]
  change (∫ x in O, atZero (timeD (timeD q)) x + divField (firstFlux q V) x) + _ = _
  rw [integral_add ha hb, S.gauss _ hp, add_assoc, add_assoc]
  unfold flux fluxRate
  rw [← integral_add i1 i2, ← integral_const_mul, ← integral_add i3 i4]
  apply congrArg (_ + ·)
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  exact rate_boundary ht hY hf hn h0 h1 hq x hx

theorem scalar_transport (h : ReynoldsFirst d) (ho : Domain O) (hs : Smooth O)
    (ht : S.Tangent) (hY : ContDiff ℝ ∞ Y) (hf : ContDiff ℝ ∞ f)
    (hd : Deformation (variation Y)) (hn : ∀ x ∈ frontier O, Y x = f x • S.N x) :
    ScalarTransport S Y f := by
  obtain ⟨V,hv,hmat,hR⟩ := h O Y ho hs hY hd
  obtain ⟨h0,h1⟩ := frozen_velocity hv hmat
  refine ⟨fun q hq => (hR q hq).1, ?_, ?_⟩
  · intro q hq
    rw [(hR q hq).2.eq_of_nhds]
    exact rate_integral ho hY hn h0 hq
  · intro q hq
    rw [(hR q hq).2.deriv_eq, (hR _ (smooth_rate hv hq)).2.eq_of_nhds]
    exact rate_acceleration ho ht hY hf hn hv h0 h1 hq

end Multiplicity
