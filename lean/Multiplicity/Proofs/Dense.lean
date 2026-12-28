-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Localize the global removability criterion and pass to the Robin and fixed linear pairings.
module
public import Multiplicity.Proofs.Thin

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set MeasureTheory Metric
open scoped ContDiff
variable {d : ℕ} {O K : Set (Space d)} {S : Surface O}

theorem compact_grad {u : Scalar d} (hu : HasCompactSupport u) :
    HasCompactSupport (grad u) := by
  apply (hu.fderiv (𝕜 := ℝ)).mono'
  intro x hx
  apply subset_tsupport
  exact fun h => hx (by simp [grad,gradient,show fderiv ℝ u x = 0 from h])

theorem compact_sq {E : Type*} [NormedAddCommGroup E] {g : Space d → E}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => ‖g x‖^2) volume := by
  simp_rw [sq]
  exact (hg.norm.mul hg.norm).integrable_of_hasCompactSupport hc.norm.mul_left

theorem restrict_error (O : Set (Space d)) {u v z : Scalar d}
    (hv : ContDiff ℝ ∞ v) (hz : ContDiff ℝ ∞ z) (h₁ : HasCompactSupport v)
    (h₂ : HasCompactSupport z) (ho : Domain O) (he : ∀ x ∈ O, u =ᶠ[𝓝 x] v) :
    appError O u z ≤ appError univ v z := by
  have hi : Integrable (fun x => (v x-z x)^2) volume := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
      compact_sq (hv.continuous.sub hz.continuous) (h₁.sub h₂)
  have hj : Integrable (fun x => ‖grad v x - grad z x‖^2) volume :=
    compact_sq ((grad_smooth hv).continuous.sub (grad_smooth hz).continuous)
      ((compact_grad h₁).sub (compact_grad h₂))
  unfold appError
  rw [setIntegral_univ,setIntegral_univ]
  refine add_le_add (le_trans (le_of_eq ?_) (setIntegral_le_integral (s := O) hi
    (Eventually.of_forall fun _ => sq_nonneg _))) (le_trans (le_of_eq ?_)
      (setIntegral_le_integral (s := O) hj (Eventually.of_forall fun _ => sq_nonneg _)))
  · apply setIntegral_congr_fun ho.1.measurableSet
    intro x hx
    dsimp only
    rw [(he x hx).eq_of_nhds]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  dsimp only
  rw [show grad u x = grad v x from (he x hx).gradient_eq]

theorem approximate_away (R : RemovableSets d) (hk : IsCompact K)
    (ht : thinIn (d-2) univ K) (ho : Domain O) (w : SmoothField d) :
    ∃ Z : ℕ → SmoothField d, (∀ i, Z i ∈ away K) ∧
      Tendsto (fun i => appError O w.val (Z i).val) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ho.2.1
  let b : ContDiffBump (0:Space d) := ⟨|C|+1,|C|+2,by positivity,by linarith⟩
  let v := fun x => b x * w.val x
  have hv : ContDiff ℝ ∞ v := b.contDiff.mul (smooth_field w)
  have hvc : HasCompactSupport v := b.hasCompactSupport.mul_right
  have he (x) (hx : x ∈ O) : w.val =ᶠ[𝓝 x] v := by
    have hx' : x ∈ ball (0:Space d) b.rIn := by
      rw [mem_ball,dist_zero_right]
      change ‖x‖ < |C|+1
      linarith only [hC x hx,le_abs_self C]
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx'] with y hy
    simp [v,show b y = 1 from hy]
  obtain ⟨Z,hZ,hl⟩ := R K hk ht v hv hvc
  refine ⟨fun i => ⟨Z i,(hZ i).1⟩,fun i x hx =>
    notMem_tsupport_iff_eventuallyEq.mp ((hZ i).2.2 _ hx),?_⟩
  refine squeeze_zero (fun i => ?_) (fun i =>
    restrict_error O hv (hZ i).1 hvc (hZ i).2.1 ho he) hl
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem Geometry.dense_away (G : Geometry S) (R : RemovableSets d) (C : PairContinuity d)
    (hk : IsCompact K) (ht : thinIn (d-2) univ K) (ho : Domain O) (hs : Smooth O)
    (w : SmoothField d) :
    ∃ Z : ℕ → SmoothField d, (∀ i, Z i ∈ away K) ∧ G.F.FormLimit Z w := by
  obtain ⟨Z,hZ,hl⟩ := approximate_away R hk ht ho w
  have pairing (T : ℕ → SmoothField d) (v : SmoothField d)
      (hv : Tendsto (fun i => appError O v.val (T i).val) atTop (𝓝 0)) :
      Tendsto (fun i => G.F.R (Z i) (T i)) atTop (𝓝 (G.F.R w v)) := by
    obtain ⟨h₁,h₂,h₃⟩ := C O S ho hs Z T w v hl hv
    simp_rw [G.form]
    exact (h₁.sub h₂).add h₃
  refine ⟨Z,hZ,pairing _ _ hl,fun v => pairing (fun _ => v) v ?_⟩
  simp [appError]

end Multiplicity
