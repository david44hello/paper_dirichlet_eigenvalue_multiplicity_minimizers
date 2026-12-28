-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Approximate smooth zero-boundary functions by smooth compact trials using level cutoffs.
module

public import Multiplicity.Proofs.CoreRestriction
public import Multiplicity.Proofs.EnergySpace

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology MeasureTheory Set
open scoped BigOperators InnerProductSpace ContDiff

variable {d : ℕ} {O : Set (Space d)} {u : Scalar d}

namespace TraceZero

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem bump_smooth : ContDiff ℝ ∞ (⇑bump) := bump.contDiff

theorem bump_out (t : ℝ) (ht : 2 < |t|) : bump t = 0 :=
  bump.zero_of_le_dist (by simpa [bump, Real.norm_eq_abs] using ht.le)

def factor (t : ℝ) : ℝ := bump t + t * fderiv ℝ bump t 1

theorem factor_continuous : Continuous factor :=
  bump_smooth.continuous.add (continuous_id.mul
    ((bump_smooth.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const))

theorem factor_out (t : ℝ) (ht : 2 < |t|) : factor t = 0 := by
  have ha : Continuous (fun s : ℝ => |s|) := continuous_id.abs
  have he : ⇑bump =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(ha.tendsto t).eventually (lt_mem_nhds ht)] with s hs
    exact bump_out s hs
  rw [factor, he.eq_of_nhds, he.fderiv_eq]
  simp

/-- The part removed by the scalar cutoff. -/
def loss (n : ℕ) (u : Scalar d) : Scalar d :=
  fun x => bump ((n : ℝ) * u x) * u x

theorem loss_smooth (hu : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ ∞ (loss n u) :=
  (bump_smooth.comp ((contDiff_const (c := (n : ℝ))).mul hu)).mul hu

theorem grad_loss (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : Space d) :
    grad (loss n u) x = factor ((n : ℝ) * u x) • grad u x := by
  let v : Scalar d := (n : ℝ) • u
  have hv : ContDiff ℝ ∞ v := contDiff_const.smul hu
  have hg : grad (⇑bump ∘ v) x = fderiv ℝ bump (v x) 1 • grad v x := by
    apply ext_inner_right ℝ
    intro e
    rw [← grad_apply, real_inner_smul_left, ← grad_apply,
      ((bump_smooth.differentiable (by simp) (v x)).hasFDerivAt.comp x
        (hv.differentiable (by simp) x).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    simpa only [smul_eq_mul, one_mul, mul_one, mul_comm] using
      (fderiv ℝ bump (v x)).map_smul (fderiv ℝ v x e) (1 : ℝ)
  change grad (fun y => (⇑bump ∘ v) y * u y) x = _
  rw [grad_product (bump_smooth.comp hv) hu, hg,
    show grad v x = (n : ℝ) • grad u x from grad_scale hu _ x]
  simp only [v, Function.comp_apply, Pi.smul_apply, smul_eq_mul, factor,
    add_smul, smul_smul, mul_assoc, mul_comm]

theorem inside (ho : Domain O) (w : Scalar d) {x : Space d} (hx : x ∈ O) :
    O.indicator w =ᶠ[𝓝 x] w := by
  filter_upwards [ho.1.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

def trial (O : Set (Space d)) (u : Scalar d) (n : ℕ) : Scalar d :=
  O.indicator (u - loss n u)

theorem trial_mem (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (hz : ∀ x ∈ frontier O, u x = 0) (n : ℕ) :
    trial O u n ∈ trials O := by
  let w := u - loss n u
  have off (x : Space d) (hx : x ∉ O) :
      O.indicator w =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases hc : x ∈ closure O
    · have h0 := hz x ⟨hc, fun h => hx (interior_subset h)⟩
      have h : Continuous (fun y => (n : ℝ) * u y) :=
        continuous_const.mul hu.continuous
      have ht : Tendsto (fun y => (n : ℝ) * u y) (𝓝 x) (𝓝 0) := by
        simpa only [h0, mul_zero] using h.tendsto x
      filter_upwards [ht.eventually bump.eventuallyEq_one] with y hy
      by_cases hyo : y ∈ O
      · rw [indicator_of_mem hyo]
        change u y - bump ((n : ℝ) * u y) * u y = 0
        rw [show bump ((n : ℝ) * u y) = 1 from hy, one_mul, sub_self]
      exact indicator_of_notMem hyo _
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    exact indicator_of_notMem (fun h => hy (subset_closure h)) _
  have hs : tsupport (O.indicator w) ⊆ O := by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (off x hn)) hx
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    ho.2.1.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      (hs.trans subset_closure), hs⟩
  intro x
  by_cases hx : x ∈ O
  · exact (hu.sub (loss_smooth hu n)).contDiffAt.congr_of_eventuallyEq (inside ho w hx)
  exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (off x hx)

/-- A common dominated convergence argument for the scalar and gradient errors. -/
theorem scaled_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ho : Domain O) (hu : Continuous u) {a : ℝ → ℝ} (ha : Continuous a)
    (hout : ∀ t : ℝ, 2 < |t| → a t = 0)
    {f : Space d → E} (hf : Continuous f)
    (hz : ∀ᵐ x ∂volume, u x = 0 → f x = 0) :
    Tendsto (fun n : ℕ => ∫ x in O, ‖a ((n : ℝ) * u x) • f x‖^2)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ha.continuousOn
  have hb (t : ℝ) : ‖a t‖ ≤ C := by
    by_cases ht : 2 < |t|
    · rw [hout t ht, norm_zero]
      exact (norm_nonneg (a 0)).trans (hC 0 (by norm_num [mem_Icc]))
    exact hC t (abs_le.mp (le_of_not_gt ht))
  have hi : IntegrableOn (fun x => (C * ‖f x‖)^2) O volume :=
    volume_integrable ho ((continuous_const.mul hf.norm).pow 2)
  rw [← show (∫ _x in O, (0 : ℝ)) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence
    (fun x => (C * ‖f x‖)^2) ?_ hi ?_ ?_
  · intro n
    exact (((ha.comp (continuous_const.mul hu)).smul hf).norm.pow 2).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)) 2
  filter_upwards [ae_restrict_of_ae hz] with x hx
  refine tendsto_const_nhds.congr' ?_
  by_cases h : u x = 0
  · exact Eventually.of_forall fun n => by simp [hx h]
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_gt_atTop (2 / |u x|))] with n hn'
  have ht : 2 < |(n : ℝ) * u x| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ (abs_pos.mpr h)).mp hn'
  simp [hout _ ht]

theorem error_limit (ho : Domain O) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ᵐ x ∂volume, u x = 0 → grad u x = 0) :
    Tendsto (fun n => appError O u (trial O u n)) atTop (𝓝 0) := by
  have hm := scaled_limit ho hu.continuous bump_smooth.continuous bump_out
    hu.continuous (Eventually.of_forall fun _ h => h)
  have hd := scaled_limit ho hu.continuous factor_continuous factor_out
    (grad_smooth hu).continuous hg
  have h := hm.add hd
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold appError trial
  refine congrArg₂ (· + ·) ?_ ?_
  · apply setIntegral_congr_fun ho.1.measurableSet
    intro x hx
    simp only [indicator_of_mem hx, Pi.sub_apply, sub_sub_cancel,
      Real.norm_eq_abs, sq_abs, smul_eq_mul, loss]
  apply setIntegral_congr_fun ho.1.measurableSet
  intro x hx
  have he : grad (O.indicator (u - loss n u)) x = grad (u - loss n u) x :=
    (inside ho _ hx).gradient_eq
  have hp := grad_plus (u := u - loss n u) (hu.sub (loss_smooth hu n)) (loss_smooth hu n) x
  rw [sub_add_cancel] at hp
  dsimp only
  rw [he, ← grad_loss hu n x, hp, add_sub_cancel_left]

theorem smoothZero_of_ae
    (Z : ∀ v : Scalar d, ContDiff ℝ ∞ v →
      ∀ᵐ x ∂volume, v x = 0 → grad v x = 0) :
    SmoothZero d := by
  intro O ho u hu hz
  refine ⟨smooth_h1 ho hu, fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := ((error_limit ho hu (Z u hu)).eventually (gt_mem_nhds hε)).exists
  exact ⟨trial O u n, trial_mem ho hu hz n, hn⟩

/-- A simple real zero has a right-hand interval free of other zeros.
Choosing a rational in each such interval gives an injection. -/
theorem countable_simple {s : Set ℝ} (f : ℝ → ℝ)
    (h : ∀ t ∈ s, f t = 0 ∧ ∃ a : ℝ, HasDerivAt f a t ∧ a ≠ 0) :
    s.Countable := by
  have gap (t : s) : ∃ q : ℚ, t.val < q ∧
      ∀ y : s, t.val < y.val → (q : ℝ) ≤ y.val := by
    obtain ⟨h0,a,ha,hne⟩ := h t t.property
    have hn : ∀ᶠ z in 𝓝 a, z ≠ 0 :=
      (isOpen_ne_fun continuous_id continuous_const).mem_nhds hne
    have he := ha.tendsto_slope_zero_right.eventually hn
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at he
    obtain ⟨r,hr,he⟩ := he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t.val < t.val + r by linarith)
    refine ⟨q,hq,fun y hy => le_of_not_gt fun hy' => ?_⟩
    have hd : dist (y.val - t.val) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hy)]
      linarith
    apply he hd (sub_pos.mpr hy)
    change (y.val - t.val)⁻¹ * (f (t.val + (y.val - t.val)) - f t.val) = 0
    rw [show t.val + (y.val - t.val) = y.val by ring,
      (h y y.property).1, h0, sub_zero, mul_zero]
  choose q hq hs using gap
  have inj : Function.Injective q := by
    intro x y hxy
    apply Subtype.ext
    exact le_antisymm
      (le_of_not_gt fun hlt => (not_lt_of_ge (hs y x hlt))
        (by rw [← hxy]; exact hq x))
      (le_of_not_gt fun hlt => (not_lt_of_ge (hs x y hlt))
        (by rw [hxy]; exact hq y))
  exact Set.countable_coe_iff.mp inj.countable

/-- Slice the regular zero set along a fixed direction, then interchange
the two integrations and use translation invariance. -/
theorem directional_null (hu : ContDiff ℝ ∞ u) (e : Space d) :
    volume {x | u x = 0 ∧ ⟪grad u x,e⟫_ℝ ≠ 0} = 0 := by
  let S := {x | u x = 0 ∧ ⟪grad u x,e⟫_ℝ ≠ 0}
  have hS : MeasurableSet S :=
    (isClosed_eq hu.continuous continuous_const).measurableSet.inter
      (isOpen_ne_fun ((grad_smooth hu).continuous.inner continuous_const)
        continuous_const).measurableSet
  let A : Set (Space d × ℝ) := (fun p => p.1 + p.2 • e) ⁻¹' S
  have hA : MeasurableSet A :=
    hS.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hc (x : Space d) : (Prod.mk x ⁻¹' A).Countable := by
    apply countable_simple (fun t => u (x + t • e))
    intro t ht
    change u (x + t • e) = 0 ∧ ⟪grad u (x + t • e),e⟫_ℝ ≠ 0 at ht
    have hh : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using (((hasDerivAt_id' t).smul_const e).const_add x)
    refine ⟨ht.1, fderiv ℝ u (x + t • e) e, ?_, ?_⟩
    · exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hh
    rw [grad_apply]
    exact ht.2
  have h0 : ((volume : Measure (Space d)).prod (volume : Measure ℝ)) A = 0 := by
    have hn (x : Space d) : volume (Prod.mk x ⁻¹' A) = 0 :=
      (hc x).measure_zero volume
    rw [Measure.prod_apply hA]
    simp [hn]
  have h1 : ((volume : Measure ℝ).prod (volume : Measure (Space d)))
      (Prod.swap ⁻¹' A) = 0 := by
    rw [← Measure.map_apply measurable_swap hA, Measure.prod_swap, h0]
  have ht (t : ℝ) :
      volume (Prod.mk t ⁻¹' (Prod.swap ⁻¹' A)) = volume S := by
    change volume ((fun x => x + t • e) ⁻¹' S) = volume S
    exact (measurePreserving_add_right volume (t • e)).measure_preimage
      hS.nullMeasurableSet
  rw [Measure.prod_apply (hA.preimage measurable_swap)] at h1
  simp_rw [ht] at h1
  rw [lintegral_const] at h1
  exact (mul_eq_zero.mp h1).resolve_right
    (isOpen_univ.measure_pos (volume : Measure ℝ) univ_nonempty).ne'

theorem grad_zero_ae (u : Scalar d) (hu : ContDiff ℝ ∞ u) :
    ∀ᵐ x ∂volume, u x = 0 → grad u x = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h (i : Fin d) : ∀ᵐ x ∂volume, u x = 0 → ⟪grad u x,b i⟫_ℝ = 0 := by
    rw [ae_iff]
    simp only [not_imp]
    exact directional_null hu (b i)
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro hz
  have hn : ‖grad u x‖^2 = 0 := by
    rw [← b.sum_sq_inner_left]
    exact Finset.sum_eq_zero fun i _ => by rw [hx i hz]; norm_num
  simpa using hn

end TraceZero

theorem smoothZero (d : ℕ) : SmoothZero d :=
  TraceZero.smoothZero_of_ae TraceZero.grad_zero_ae

end Multiplicity
