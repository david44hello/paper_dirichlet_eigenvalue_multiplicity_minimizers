-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Prove closedness of the classical gradient on the core using local integration by parts and test functions.
module

public import Multiplicity.Proofs.WeakMode
public import Multiplicity.Proofs.Dense
public import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff

variable {d : ℕ} {O : Set (Space d)}

private theorem close_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure (Space d)}
    {p a : Space d → E} {b : ℕ → Space d → E}
    (hp : MemLp p 2 μ) (ha : MemLp a 2 μ) (hb : ∀ n, MemLp (b n) 2 μ)
    (ht : Tendsto (fun n => ∫ x, ‖a x - b n x‖^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪p x,b n x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪p x,a x⟫_ℝ ∂μ)) := by
  let A := ha.toLp a
  let B (n : ℕ) := (hb n).toLp (b n)
  have hs : Tendsto (fun n => ‖A - B n‖^2) atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    symm
    dsimp only
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub A (B n), ha.coeFn_toLp, (hb n).coeFn_toLp]
      with x hx hy hz
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hy, hz]
  have hB : Tendsto B atTop (𝓝 A) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hs.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
    rw [dist_comm, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn
  rw [← L2.toLp_inner_of_ae_eq (𝕜 := ℝ) hp ha.coeFn_toLp]
  refine (((innerSL ℝ (hp.toLp p)).continuous.tendsto A).comp hB).congr' ?_
  exact Eventually.of_forall fun n =>
    L2.toLp_inner_of_ae_eq (𝕜 := ℝ) hp (hb n).coeFn_toLp

private theorem close_classical (ho : IsOpen O) {w : Scalar d}
    (hw : ContDiffOn ℝ ∞ w O) :
    TauCeti.HasWeakFDerivOn volume ⟨O,ho⟩ w
      (fun x => innerSL ℝ (grad w x)) :=
  TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (Ω := ⟨O,ho⟩) (u := w) (hw.of_le (by simp))

/-- Integration by parts needs smoothness only inside the open set. -/
private theorem close_parts (ho : IsOpen O) {w φ : Scalar d}
    (hw : ContDiffOn ℝ ∞ w O) (hφ : φ ∈ trials O) (e : Space d) :
    (∫ x in O, ⟪φ x • e,grad w x⟫_ℝ) =
      -(∫ x in O, ⟪fderiv ℝ φ x e,w x⟫_ℝ) := by
  have h := ((close_classical ho hw).hasWeakLineDerivOn e
    ).setIntegral_fderiv_mul_eq_neg (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
  have h' := neg_eq_iff_eq_neg.mp h.symm
  simp only [real_inner_smul_left,innerSL_apply_apply,real_inner_comm e,
    RCLike.inner_apply,conj_trivial,mul_comm] at h' ⊢
  exact h'

theorem smoothGradientClosure (d : ℕ) (hd : 2 ≤ d) :
    SmoothGradientClosure d := by
  let _ : NeZero d := ⟨by omega⟩
  intro O ho u hu hm f hf g hg hv hw
  have hf₁ (n : ℕ) : MemLp (f n) 2 (volume.restrict O) :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hf n).2.1
  have hf₂ (n : ℕ) : MemLp (grad (f n)) 2 (volume.restrict O) :=
    (grad_smooth (hf n).1).continuous.memLp_of_hasCompactSupport
      (compact_grad (hf n).2.1)
  have hv' : Tendsto (fun n => ∫ x in O, ‖u x - f n x‖^2) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv
  have hg' : LocallyIntegrableOn g O volume :=
    (MeasureTheory.Lp.locallyIntegrableOn (hg.toLp g) (by norm_num)).congr hg.coeFn_toLp
  have hu' : LocallyIntegrableOn (grad u) O volume :=
    (close_classical ho hu).locallyIntegrableOn_gradient
  have test (φ : Scalar d) (hφ : φ ∈ trials O) :
      (∫ x in O, φ x • (g x - grad u x)) = 0 := by
    have hi : IntegrableOn (fun x => φ x • g x) O volume :=
      (hg'.integrable_smul_left_of_hasCompactSupport
        hφ.1.continuous.continuousOn hφ.2.1 hφ.2.2).integrableOn
    have hj : IntegrableOn (fun x => φ x • grad u x) O volume :=
      (hu'.integrable_smul_left_of_hasCompactSupport
        hφ.1.continuous.continuousOn hφ.2.1 hφ.2.2).integrableOn
    simp_rw [smul_sub]
    rw [integral_sub hi hj, sub_eq_zero]
    apply ext_inner_right ℝ
    intro e
    rw [← integral_inner_left (𝕜 := ℝ) hi,
      ← integral_inner_left (𝕜 := ℝ) hj]
    have hp : MemLp (fun x => φ x • e) 2 (volume.restrict O) :=
      (hφ.1.continuous.smul continuous_const).memLp_of_hasCompactSupport
        (hφ.2.1.comp_left (g := fun t : ℝ => t • e) (zero_smul ℝ e))
    have hq : MemLp (fun x => fderiv ℝ φ x e) 2 (volume.restrict O) :=
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ e)
    have h₁ := close_pair hp hg hf₂ hw
    have h₂ := close_pair hq hm hf₁ hv'
    have he : (∫ x in O, ⟪φ x • e,g x⟫_ℝ) =
        ∫ x in O, ⟪φ x • e,grad u x⟫_ℝ := by
      rw [close_parts ho hu hφ e]
      refine tendsto_nhds_unique h₁ (h₂.neg.congr' ?_)
      exact Eventually.of_forall fun n =>
        (close_parts ho (hf n).1.contDiffOn hφ e).symm
    simpa only [real_inner_smul_left,real_inner_smul_right,real_inner_comm e] using he
  have hl : LocallyIntegrableOn (fun x => g x - grad u x) O volume :=
    hg'.sub hu'
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl (by
    intro φ hφ hc hs
    have ht : φ ∈ trials O := ⟨hφ,hc,hs⟩
    have he : (∫ x in O, φ x • (g x - grad u x)) =
        ∫ x, φ x • (g x - grad u x) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht.2.2 h)), zero_smul]
    simpa only [he] using test φ ht)
  simpa only [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet,
    Pi.zero_apply, Pi.sub_apply, sub_eq_zero] using hz

theorem weakIdentification (hd : 2 ≤ d) : WeakIdentification d :=
  weakIdentification_of_gradientClosure (smoothGradientClosure d hd)

end Multiplicity
