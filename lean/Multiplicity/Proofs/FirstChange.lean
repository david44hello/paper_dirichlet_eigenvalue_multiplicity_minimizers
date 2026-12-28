-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Pass to the derivative of a matrix entry and bound the initial form on the lower space.
module
public import Multiplicity.Defs.Transport
public import Multiplicity.Proofs.First

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {u : Scalar d} {Y : Field d}

theorem operator_entry_deriv {F : ℝ → Bilin k} (h : ContDiff ℝ 3 F) (z w : Coeff k) :
    HasDerivAt (fun t => F t z w) (deriv F 0 z w) 0 := by
  have hd := (h.differentiable (by norm_num) 0).hasDerivAt
  have hh := (hd.clm_apply (hasDerivAt_const _ z)).clm_apply (hasDerivAt_const _ w)
  simpa using hh

theorem spectral_initial (hd : 2 ≤ d) (ho : Domain O) (P : SpectralFrame O k u)
    {A : ℝ → Bilin k} (h : ∀ z w, A 0 z w = bulk O (P.T z) (P.T w)) :
    Initial A (1 - eig O (k-1)) := by
  constructor
  · intro x
    rw [h, bulk, P.energy, P.mass]
    simp only [baseVec, planeEnergy, planeMass, mul_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hv := ordered hd ho (show i.val ≤ k-1 by omega)
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg (x i))]
  · intro x
    rw [h, bulk, P.energy, P.mass]
    simp [planeEnergy, planeMass, baseVec, lastVec]
  · rw [h, bulk, P.energy, P.mass]
    simp [planeEnergy, planeMass, lastVec]

end Multiplicity
