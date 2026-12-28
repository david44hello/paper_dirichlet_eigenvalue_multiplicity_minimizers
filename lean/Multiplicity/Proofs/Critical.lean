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
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}

theorem sign_bound {r c a b x y : ℝ} (hr : 0 < r) (hc : 0 < c)
    (ha : a ^ 2 = c) (hb : b ^ 2 = c) (hx : x ≤ -r/2) (hy : y ≤ -r/2) :
    |a-b| ≤ (2*Real.sqrt c / (c*r^2)) * (a*x-b*y)^2 := by
  by_cases he : a = b
  · rw [he,sub_self,abs_zero]
    positivity
  have he' : b = -a := by
    have h : (a-b)*(a+b) = 0 := by nlinarith
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he))
  rw [he',show a*x - -a*y = a*(x+y) by ring,mul_pow,ha,
    show a - -a = 2*a by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    show |a| = Real.sqrt c by rw [← ha,Real.sqrt_sq_eq_abs]]
  have hh : r^2 ≤ (x+y)^2 := by nlinarith [sq_le_sq.mpr (show |r| ≤ |x+y| by
    rw [abs_of_pos hr]; exact le_trans (by linarith : r ≤ -(x+y)) (neg_le_abs _))]
  calc
    _ = 2*Real.sqrt c / (c*r^2) * (c*r^2) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

theorem fractional_constant (H : CriticalRigidity d) {A : Set (Space (d-1))}
    (ho : IsOpen A) (hc : IsConnected A) {f g : Scalar (d-1)} (hf : Measurable f)
    (hg : Integrable (secondDif d g) (chartMeasure (d := d) A))
    {K : ℝ} (h : ∀ᵐ x ∂(volume.restrict A), ∀ᵐ y ∂(volume.restrict A),
      |f x - f y| ≤ K * (g x - g y)^2) (hmeas : Measurable g) :
    ∃ c : ℝ, ∀ᵐ x ∂(volume.restrict A), f x = c := by
  have hfs : Measurable (fun x : DoubleChart d => |f x.1 - f x.2|) := by
    simp_rw [← Real.norm_eq_abs]
    exact ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm
  have hgs : Measurable (fun x : DoubleChart d => K * (g x.1 - g x.2)^2) :=
    measurable_const.mul (((hmeas.comp measurable_fst).sub (hmeas.comp measurable_snd)).pow_const 2)
  have ht : ∀ᵐ p ∂(chartMeasure (d := d) A), |f p.1 - f p.2| ≤ K * (g p.1 - g p.2)^2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hfs hgs)).mpr h
  apply H A ho hc f hf
  refine (hg.const_mul K).mono' ?_ ?_
  · unfold firstDif
    exact (hfs.div ((measurable_fst.sub measurable_snd).norm.pow_const d)).aestronglyMeasurable
  filter_upwards [ht] with p hp
  rw [firstDif,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |f p.1-f p.2| / ‖p.1-p.2‖^d)]
  change _ ≤ K * ((g p.1-g p.2)^2 / ‖p.1-p.2‖^d)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hp (by positivity)

theorem trace_constant (H : CriticalRigidity d) (ha : ConvexData S u a)
    {p e : Space d} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (P : TracePatch S (fun x => a x • S.N x) p (r/2))
    (hsq : ∀ᵐ x ∂S.area, a x ^ 2 = c)
    (hn : ∀ᵐ x ∂(S.area.restrict P.V), ⟪e,S.N x⟫_ℝ ≤ -r/2) :
    ∃ b : ℝ, b^2 = c ∧ ∀ᵐ x ∂(S.area.restrict P.V), a x = b := by
  have hj := (P.transfer (fun x => ⟪e,S.N x⟫_ℝ ≤ -r/2 ∧ a x^2 = c)).mp
    (hn.and (ae_restrict_of_ae hsq))
  obtain ⟨b,hb⟩ := fractional_constant H P.opened P.connected (ha.measurable.comp P.measurable)
    (P.fractional e) (K := 2*Real.sqrt c/(c*r^2)) (by
      filter_upwards [hj] with x hx
      filter_upwards [hj] with y hy
      rw [real_inner_smul_right,real_inner_smul_right]
      exact sign_bound hr hc hx.2 hy.2 hx.1 hy.1) (by
        exact measurable_const.inner ((ha.measurable.comp P.measurable).smul
          (S.normal.comp P.measurable)))
  let _ : NeZero (volume.restrict P.A) := ⟨by
    rw [Ne,Measure.restrict_eq_zero]
    exact (P.opened.measure_pos volume P.connected.nonempty).ne'⟩
  obtain ⟨x,hx,he⟩ := (hj.and hb).exists
  refine ⟨b,?_,(P.transfer (fun x => a x = b)).mpr hb⟩
  rw [← he]
  exact hx.2

end Multiplicity
