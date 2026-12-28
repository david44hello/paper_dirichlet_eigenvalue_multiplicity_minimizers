-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Test each weak mode on arbitrary Dirichlet data and identify orthogonality of the heat representatives.
module
public import Multiplicity.Proofs.EnergySpace
public import Multiplicity.Proofs.WeakTest
public import Multiplicity.Proofs.Spectrum

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {u v : Scalar d}

theorem weak_general {a : ℝ} (ho : Domain O) (hu : Solves O u a) (hv : Dirichlet O v) :
    stiffness O u v = a * l2 O u v := by
  let A := stiffness O u u + a^2*l2 O u u
  let B := stiffness O u v - a*l2 O u v
  have hn : 0 ≤ A := add_nonneg
    (integral_nonneg fun _ => real_inner_self_nonneg)
    (mul_nonneg (sq_nonneg a) (integral_nonneg fun _ => mul_self_nonneg _))
  have hb (s : ℝ) : 2*s*B ≤ s^2*A := by
    by_contra! h
    obtain ⟨w,hw,hd⟩ := hv.2 _ (sub_pos.mpr h)
    have hs : ContDiff ℝ ∞ w := hw.1
    have h₁ := integrated_difference hu.1.2.2 hv.1.2.2
      (continuous_L2 ho (grad_smooth hs).continuous) s
    have h₂ := integrated_difference hu.1.2.1 hv.1.2.1 (continuous_L2 ho hs.continuous) (-s*a)
    have hq := hu.2 w hw
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h₂
    simp_rw [show ∀ x, v x * u x = u x * v x from fun _ => mul_comm _ _,
      show ∀ x, w x * u x = u x * w x from fun _ => mul_comm _ _] at h₂
    unfold B A stiffness l2 at *
    linarith only [h₁, h₂, hd, congrArg (s * ·) hq]
  apply sub_eq_zero.mp
  change B = 0
  have hp : 0 < A+1 := by linarith
  have hh := hb (B/(A+1))
  field_simp at hh
  nlinarith [mul_nonneg hn (sq_nonneg B), sq_nonneg B]


theorem l2_comm (O : Set (Space d)) (u v : Scalar d) : l2 O u v = l2 O v u := by
  unfold l2
  simp_rw [mul_comm (u _) (v _)]

theorem stiffness_comm (O : Set (Space d)) (u v : Scalar d) :
    stiffness O u v = stiffness O v u := by
  unfold stiffness
  simp_rw [real_inner_comm (grad u _) (grad v _)]

theorem heat_orth {h : HeatDomain.RegularData O} (B : HeatDomain.Modes h) (i j : ℕ) :
    l2 O (B.φ i) (B.φ j) = if i = j then 1 else 0 := by
  have hh : ⟪B.b i,B.b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp B.b.orthonormal i j
  rw [← hh]
  erw [L2.inner_def]
  unfold l2
  rw [← HeatDomain.flat_volume d]
  refine integral_congr_ae ?_
  filter_upwards [B.represents i, B.represents j] with x hx hy
  simp [hx,hy,mul_comm]

abbrev Core (ho : Domain O) := ↥(energySpace ho)

theorem core_dir {ho : Domain O} (x : Core ho) : Dirichlet O x.val := x.property

def coreMass {ho : Domain O} (w : Core ho) : Core ho →ₗ[ℝ] ℝ where
  toFun z := l2 O z.val w.val
  map_add' x y := by
    change (∫ p in O, (x.val p + y.val p) * w.val p) = _
    simp_rw [add_mul]
    exact integral_add ((core_dir x).1.2.1.integrable_mul (core_dir w).1.2.1)
      ((core_dir y).1.2.1.integrable_mul (core_dir w).1.2.1)
  map_smul' a x := by
    change (∫ p in O, a * x.val p * w.val p) = a * l2 O x.val w.val
    simp_rw [mul_assoc,integral_const_mul]
    rfl

def coreEnergy {ho : Domain O} (w : Core ho) : Core ho →ₗ[ℝ] ℝ where
  toFun z := stiffness O z.val w.val
  map_add' x y := by
    rw [stiffness,stiffness,stiffness,← integral_add (integrable_ip (core_dir x).1.2.2
      (core_dir w).1.2.2) (integrable_ip (core_dir y).1.2.2 (core_dir w).1.2.2)]
    apply integral_congr_ae
    filter_upwards [(core_dir x).1.grad_add (core_dir y).1 ho] with p hp
    change ⟪grad (x.val+y.val) p, _⟫_ℝ = _
    rw [hp, Pi.add_apply,inner_add_left]
  map_smul' a x := by
    change stiffness O (a • x.val) w.val = a * stiffness O x.val w.val
    rw [stiffness,stiffness,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(core_dir x).1.grad_smul ho a] with p hp
    rw [hp,Pi.smul_apply,real_inner_smul_left]

end Multiplicity
