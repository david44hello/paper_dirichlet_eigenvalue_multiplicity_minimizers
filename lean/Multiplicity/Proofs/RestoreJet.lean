-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Compute the second coefficient after adding the relative-volume correction to any smooth entry.
module
public import Multiplicity.Proofs.VolumeJet
public import Multiplicity.Proofs.FirstChange

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O} {f : Scalar d} {Y : Field d}

theorem matrix_second_entry {A : ℝ → Bilin k} (h : ContDiff ℝ 3 A) (z w : Coeff k) :
    second A z w = deriv (deriv (fun t => A t z w)) 0 / 2 := by
  have h1 (t : ℝ) : deriv (fun s => A s z w) t = deriv A t z w := by
    have hd := (h.differentiable (by norm_num) t).hasDerivAt
    simpa using ((hd.clm_apply (hasDerivAt_const _ z)).clm_apply (hasDerivAt_const _ w)).deriv
  have hd := (h.of_le (show (2:ℕ∞ω) ≤ 3 by norm_num)).differentiable_deriv_two 0
  have h2 : deriv (fun t => deriv A t z w) 0 = deriv (deriv A) 0 z w := by
    simpa using ((hd.hasDerivAt.clm_apply (hasDerivAt_const _ z)).clm_apply
      (hasDerivAt_const _ w)).deriv
  rw [funext h1, h2, second, iteratedDeriv_succ, iteratedDeriv_one]
  change (1/2:ℝ) * (deriv (deriv A) 0 z w) = _
  ring

theorem restore_first {q e ρ : ℝ → ℝ} (hq : ContDiffAt ℝ 2 q 0) (he : ContDiffAt ℝ 2 e 0)
    (hr : ContDiffAt ℝ 2 ρ 0) (h0 : ρ 0 = 1) :
    deriv (fun t => q t + (ρ t - 1)*e t) 0 = deriv q 0 + deriv ρ 0 * e 0 := by
  have hd := (hq.differentiableAt (by norm_num)).hasDerivAt
  have hh := (hr.differentiableAt (by norm_num)).hasDerivAt
  have hi := (he.differentiableAt (by norm_num)).hasDerivAt
  simpa [h0] using! (hd.add ((hh.sub_const 1).mul hi)).deriv

theorem restore_second {q e ρ : ℝ → ℝ} (hq : ContDiffAt ℝ 2 q 0) (he : ContDiffAt ℝ 2 e 0)
    (hr : ContDiffAt ℝ 2 ρ 0) (h0 : ρ 0 = 1) (h1 : deriv ρ 0 = 0) :
    deriv (deriv (fun t => q t + (ρ t - 1)*e t)) 0 =
      deriv (deriv q) 0 + deriv (deriv ρ) 0 * e 0 := by
  have hder : deriv (fun t => q t + (ρ t - 1) * e t) =ᶠ[𝓝 0]
      (fun t => deriv q t + (deriv ρ t * e t + (ρ t - 1)*deriv e t)) := by
    filter_upwards [hq.eventually (by simp), he.eventually (by simp), hr.eventually (by simp)]
      with t ht hu hv
    have hd := (ht.differentiableAt (by norm_num)).hasDerivAt
    have hh := (hv.differentiableAt (by norm_num)).hasDerivAt
    have hi := (hu.differentiableAt (by norm_num)).hasDerivAt
    exact (hd.add ((hh.sub_const 1).mul hi)).deriv
  rw [hder.deriv_eq]
  have hd := (twice_diff hq).hasDerivAt
  have he' := (twice_diff he).hasDerivAt
  have hr' := (twice_diff hr).hasDerivAt
  have hv := (hr.differentiableAt (by norm_num)).hasDerivAt
  have hw := (he.differentiableAt (by norm_num)).hasDerivAt
  simpa [h0,h1] using! (hd.add ((hr'.mul hw).add ((hv.sub_const 1).mul he'))).deriv

end Multiplicity
