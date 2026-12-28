-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Prove Reynolds transport by differentiating the determinant and the material density in reference coordinates.
module
public import Multiplicity.Proofs.Reynolds
public import Multiplicity.Proofs.Germs
public import Multiplicity.Proofs.IntegralPath
public import Multiplicity.Proofs.Jacobian

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ} {O : Set (Space d)} {Y : Field d} {V : Cylinder d → Space d}
    {q : Path d}

def volumeWeight (ho : Domain O) : Weight O ℝ where
  L _ := ContinuousLinearMap.id ℝ ℝ
  m _ := 1
  integ := volume_integrable ho continuous_const
  bound x v := by simp
  meas _ h := h.aestronglyMeasurable

def frozen (V : Cylinder d → Space d) (t : ℝ) : Field d := fun x => V (t,x)

theorem frozen_smooth (hv : ContDiff ℝ ∞ V) (t : ℝ) :
    ContDiff ℝ ∞ (frozen V t) := hv.comp (contDiff_const.prodMk contDiff_id)

theorem slope_comp (hy : ContDiff ℝ ∞ Y) (hv : ContDiff ℝ ∞ V)
    (t : ℝ) (he : ∀ x, V (t,variation Y t x) = Y x) (x : Space d) (s : ℝ) :
    slope Y s x = (slope (frozen V t) (s-t) (variation Y t x)).comp (slope Y t x) := by
  have hi : frozen V t ∘ variation Y t = Y := funext he
  have ha := ((((frozen_smooth hv t).differentiable (by simp) (variation Y t x)).hasFDerivAt).comp
    x (slope_deriv hy t x)).fderiv
  rw [hi] at ha
  have heq (v : Space d) :
      fderiv ℝ (frozen V t) (variation Y t x) (slope Y t x v) = fderiv ℝ Y x v :=
    congrArg (fun B : Operator d => B v) ha.symm
  ext v : 1
  change v + s • fderiv ℝ Y x v = slope Y t x v +
    (s-t) • fderiv ℝ (frozen V t) (variation Y t x) (slope Y t x v)
  rw [heq,sub_smul]
  change _ = v + t • fderiv ℝ Y x v + _
  abel

theorem jac_rate_at (hy : ContDiff ℝ ∞ Y) (hv : ContDiff ℝ ∞ V)
    (t : ℝ) (he : ∀ x, V (t,variation Y t x) = Y x) (x : Space d) :
    HasDerivAt (fun s => jac Y (s,x))
      (divField (frozen V t) (variation Y t x) * jac Y (t,x)) t := by
  let Z := frozen V t
  let y := variation Y t x
  have hh : (fun s => jac Y (s,x)) = (fun s => jac Z (s-t,y) * jac Y (t,x)) := by
    funext s
    change (slope Y s x).det = _
    rw [slope_comp hy hv t he x s]
    exact LinearMap.det_comp _ _
  have hz : HasDerivAt (fun s => jac Z (s,y)) (divField Z y) (t-t) := by
    rw [sub_self]
    exact jac_rate Z y
  rw [hh]
  have h := (hz.comp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)).mul_const (jac Y (t,x))
  simpa only [mul_one, Function.comp_def] using h

def pulled (Y : Field d) (q : Path d) (p : Cylinder d) := jac Y p * q (liftField Y p)

theorem pulled_smooth (hy : ContDiff ℝ ∞ Y) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (pulled Y q) := (jac_smooth hy).mul (hq.comp (lift_smooth hy))

theorem pulled_time (hy : ContDiff ℝ ∞ Y) (hv : ContDiff ℝ ∞ V)
    (t : ℝ) (he : ∀ x, V (t,variation Y t x) = Y x) (x : Space d)
    (hq : ContDiff ℝ ∞ q) :
    timeD (pulled Y q) (t,x) = pulled Y (transportRate V q) (t,x) := by
  let y := variation Y t x
  have hd : HasDerivAt (fun s => q (s,variation Y s x))
      (fderiv ℝ q (t,y) (1,Y x)) t := by
    simpa [y,variation,Prod.mk_add_mk,Prod.smul_mk] using
      ray_derivative hq ((0:ℝ),x) (1,Y x) t
  have H := (at_time_deriv (pulled_smooth hy hq) t x).unique ((jac_rate_at hy hv t he x).mul hd)
  change _ = jac Y (t,x) * (timeD q (t,y) + divField (fun a => slice q t a • frozen V t a) y)
  rw [H,div_product (smooth_slice hq t) (frozen_smooth hv t),← grad_apply,
    slice_differential hq,show frozen V t y = Y x from he x,
    show ((1:ℝ),Y x) = timeUnit d + (0,Y x) by simp [timeUnit],map_add]
  unfold timeD y liftField slice
  ring

theorem reynolds (d : ℕ) : ReynoldsFirst d := by
  intro O Y ho _ hy hd
  obtain ⟨G,hg,he⟩ := extend_inverse hd
  let V := Y ∘ G
  have hv := hy.comp hg
  have hV : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, V (t,variation Y t x) = Y x := by
    filter_upwards [he] with t ht
    obtain ⟨e,he',hi⟩ := ht
    intro x
    simp [V,← he',hi]
  let W := volumeWeight ho
  have hm (q : Path d) : moving O Y q =ᶠ[𝓝 0] W.eval (pulled Y q) := by
    filter_upwards [change_variables ho hy hd] with t ht
    exact ht (fun y => q (t,y))
  refine ⟨V,hv,hV,fun q hq => ⟨?_,?_⟩⟩
  · exact ((W.regularity ho (pulled_smooth hy hq) 2).contDiffAt).congr_of_eventuallyEq (hm q)
  refine (hm q).deriv.trans (EventuallyEq.trans ?_ (hm (transportRate V q)).symm)
  filter_upwards [hV] with t ht
  rw [(W.derivative ho (pulled_smooth hy hq) t).deriv]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg (W.L x) (pulled_time hy hv t ht x hq)

end Multiplicity
