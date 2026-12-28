-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Pass the smooth stability inequality to all finite-energy Helmholtz solutions by core approximation.
module
public import Multiplicity.Proofs.TraceStability

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

namespace FormSpectrum
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℕ → ℝ} (F : FormSpectrum V t)

/-- Scalar form limits against the fixed basis suffice to pass the sign to a weak limit.
The test pairing in the resonant direction is corrected before imposing the sign. -/
theorem pass_sign (hf : Fredholm F k) (ht : ∀ i, k ≤ i → 0 ≤ t i)
    (hs : Stable F) (Z : ℕ → V) {r : ℝ}
    (hr : Tendsto (fun i => F.R (Z i) (Z i)) atTop (𝓝 r))
    (hfix : ∀ v, ∃ a, Tendsto (fun i => F.R (Z i) v) atTop (𝓝 a))
    (hzero : ∀ l, Tendsto (fun i => F.R (Z i) (F.mode l)) atTop (𝓝 0)) : 0 ≤ r := by
  have hlim (T : ℕ → V) (hh : ∀ i, F.R (T i) (F.mode k) = 0)
      (he : Tendsto (fun i => F.R (T i) (T i)) atTop (𝓝 r))
      (hz : ∀ l, Tendsto (fun i => F.R (T i) (F.mode l)) atTop (𝓝 0)) : 0 ≤ r := by
    have hl : Tendsto (fun i => F.lowerSum k (T i)) atTop (𝓝 0) := by
      have hj := tendsto_finsetSum (Finset.range k) (fun l _ => ((hz l).pow 2).div_const (t l))
      simpa [lowerSum] using hj
    have h := he.sub hl
    rw [sub_zero] at h
    apply ge_of_tendsto h
    refine Eventually.of_forall fun i => ?_
    obtain ⟨z,_,hsol,hcost⟩ := F.finite_loss hf ht _ (hh i)
    exact (hs _ hsol).trans hcost
  by_cases h : ∀ b, F.R b (F.mode k) = 0
  · exact hlim Z (fun i => h _) hr hzero
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,hm⟩ := hfix b
  let a := fun i => F.R (Z i) (F.mode k) / F.R b (F.mode k)
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (hzero k).div_const (F.R b (F.mode k))
  refine hlim (fun i => Z i - a i • b) ?_ ?_ ?_
  · intro i
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hb).symm
  · have hl := (hr.sub ((ha.mul hm).const_mul 2)).add ((ha.pow 2).mul_const (F.R b b))
    simp only [zero_mul,mul_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero] at hl
    refine hl.congr' (Eventually.of_forall fun i => ?_)
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,F.symm b (Z i)]
    ring
  intro l
  simpa only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,zero_mul,sub_zero] using (hzero l).sub (ha.mul_const (F.R b (F.mode l)))

end FormSpectrum

/-- For interior-smooth H¹ `w` with trace `b`, smooth fields approximate the Robin quadratic value and
the bulk and curvature-weighted boundary pairings with each fixed smooth test. No equation is required. -/
def SmoothApproximation (d : ℕ) : Prop :=
  ∀ (O : Set (Space d)) (S : Surface O), Domain O → Smooth O →
    ∀ (w b : Scalar d), InteriorH1 O w → S.Trace w b →
    ∃ Z : ℕ → SmoothField d,
      Tendsto (fun i => S.robin (Z i).val (Z i).val) atTop (𝓝 (S.robin w b)) ∧
      ∀ v : SmoothField d,
        Tendsto (fun i => bulk O (Z i).val v.val) atTop (𝓝 (bulk O w v.val)) ∧
        Tendsto (fun i => S.boundaryTerm (Z i).val v.val) atTop (𝓝 (S.boundaryTerm b v.val))

theorem Geometry.full_stable (G : Geometry S) (hd : 2 ≤ d) (ho : Domain O) (hs : Smooth O)
    (hk : Gap O k) (hf : Fredholm G.F k) (hst : Stable G.F) (H : SmoothApproximation d) :
    S.Stability := by
  intro w b hw hb
  obtain ⟨Z,hr,hz⟩ := H O S ho hs w b hw.1 hb
  have hlim (v) : Tendsto (fun i => G.F.R (Z i) v) atTop
      (𝓝 (bulk O w v.val + S.boundaryTerm b v.val)) := by
    simp_rw [G.form]
    exact (hz v).1.add (hz v).2
  refine G.F.pass_sign hf (fun i hi => sub_nonneg.mpr (hk.2 ▸ ordered hd ho hi)) hst Z ?_
    (fun v => ⟨_,hlim v⟩) ?_
  · simp_rw [G.form]
    exact hr
  intro l
  have h := hlim (G.F.mode l)
  have h₀ : S.boundaryTerm b (G.F.mode l).val = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [S.support] with x hx
    simp [(G.modes l).2.2 x hx]
  rwa [weak_test ho hw (G.modes l).1.1,h₀,zero_add] at h

end Multiplicity
