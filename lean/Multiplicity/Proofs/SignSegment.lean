-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.InteriorJet
public import Multiplicity.Defs.Path

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u : Scalar d} {p e n : Space d}

theorem left_end_sign {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : Continuous f)
    (he : f T = 0) (hd : ∀ t ∈ Ico 0 T, f t < 0 →
      ∃ z, HasDerivAt f z t ∧ z < 0) : 0 ≤ f 0 := by
  by_contra! h
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc.continuousOn
  have hl : f t < 0 := (hmin (left_mem_Icc.mpr hT.le)).trans_lt h
  have hlt := lt_of_le_of_ne ht.2 (by rintro rfl; exact hl.ne he)
  obtain ⟨z,hz,hz'⟩ := hd t ⟨ht.1,hlt⟩ hl
  have ha := hz.tendsto_slope_zero_right.eventually (gt_mem_nhds hz')
  have hb : ∀ᶠ s in 𝓝[>] (0:ℝ), s < T - t :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hlt))
  obtain ⟨s,hs,hs',hs''⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (ha.and hb)).exists
  change 0 < s at hs
  have hh : f t ≤ f (t+s) := hmin (show t+s ∈ Icc (0:ℝ) T from
    ⟨add_nonneg ht.1 hs.le,by linarith⟩)
  exact (not_lt.mpr (mul_nonneg (inv_pos.mpr hs).le (sub_nonneg.mpr hh))) hs'

theorem segment_sign (ho : Domain O) (hu : InteriorH1 O u)
    (hc : Continuous (O.indicator u)) {s : ℝ} (x : Space d) {T : ℝ} (ht : 0 < T)
    (he : x - T • e ∉ O) (hd : ∀ t ∈ Icc 0 T, x - t • e ∈ O →
      0 < partialD (s • e) u (x - t • e)) : 0 ≤ s * O.indicator u x := by
  let g : ℝ → Space d := fun t => x - t • e
  have hg : Continuous g := continuous_const.sub (continuous_id.smul continuous_const)
  let f := fun t => s * O.indicator u (g t)
  have hs : f 0 = s * O.indicator u x := by simp [f,g]
  rw [← hs]
  apply left_end_sign ht (continuous_const.mul (hc.comp hg))
  · simp [g,indicator_of_notMem he]
  intro t htl hf
  have ha : g t ∈ O := by
    by_contra hh
    simp [indicator_of_notMem hh] at hf
  have hloc : f =ᶠ[𝓝 t] (fun a => s * u (g a)) := by
    filter_upwards [hg.continuousAt.eventually (ho.1.mem_nhds ha)] with a hab
    exact congrArg (s * ·) (indicator_of_mem hab _)
  have hder : HasDerivAt g (-e) t := by
    simpa using (((hasDerivAt_id' t).smul_const e).const_sub x)
  have hh := (((hu.diff ho ha).hasFDerivAt.comp_hasDerivAt t hder).const_mul s)
  refine ⟨_,hh.congr_of_eventuallyEq hloc,?_⟩
  have hpos := hd t ⟨htl.1,htl.2.le⟩ ha
  change 0 < ⟪s • e,grad u (g t)⟫_ℝ at hpos
  rw [real_inner_smul_left,real_inner_comm] at hpos
  rw [grad_apply,inner_neg_right,mul_neg]
  exact neg_lt_zero.mpr hpos

theorem nearby_sign (ho : Domain O) (hu : InteriorH1 O u)
    (hc : Continuous (O.indicator u)) {s : ℝ}
    (hn : ∀ y ∈ O, ⟪n,y-p⟫_ℝ ≤ 0) (he : ⟪n,e⟫_ℝ < 0)
    (hd : ∀ᶠ y in 𝓝 p, y ∈ O → 0 < partialD (s • e) u y) :
    ∀ᶠ x in 𝓝 p, 0 ≤ s * O.indicator u x := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hd
  have hsmall : ∀ᶠ t in 𝓝 (0:ℝ), t * ‖e‖ < δ/2 :=
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const).mem_nhds
      (by simpa using half_pos hδ)
  obtain ⟨T,hT,hT'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hsmall.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))).exists
  change 0 < T at hT
  have hg : Continuous (fun x => ⟪n,x - T • e - p⟫_ℝ) :=
    continuous_const.inner ((continuous_id.sub continuous_const).sub continuous_const)
  have hx : 0 < ⟪n,p - T • e - p⟫_ℝ := by
    rw [sub_right_comm, sub_self, zero_sub,inner_neg_right,real_inner_smul_right]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hT he)
  filter_upwards [ball_mem_nhds p (half_pos hδ),hg.continuousAt.eventually (lt_mem_nhds hx)]
    with x hx' hh
  refine segment_sign ho hu hc x hT (fun h => (not_lt.mpr (hn _ h)) hh) ?_
  intro t ht
  apply hball
  rw [mem_ball,dist_eq_norm,sub_right_comm]
  have hm := mem_ball.mp hx'
  rw [dist_eq_norm] at hm
  have ht' := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg e)
  apply (norm_sub_le _ _).trans_lt
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  linarith only [ht',hm,hT']

end Multiplicity
