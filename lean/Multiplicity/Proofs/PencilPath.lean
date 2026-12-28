-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Build the transported pencil on the moved domain from a fixed Sobolev restriction and first-order transport.
module
public import Multiplicity.Proofs.Restriction
public import Multiplicity.Proofs.ShapeFormula

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set MeasureTheory
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {Y : Field d}

theorem integral_thrice (R : ReynoldsFirst d) (ho : Domain O) (hs : Smooth O)
    (hy : ContDiff ℝ ∞ Y) (hd : Deformation (variation Y))
    {q : Path d} (hq : ContDiff ℝ ∞ q) : ContDiffAt ℝ 3 (moving O Y q) 0 := by
  obtain ⟨V,hv,_,hr⟩ := R O Y ho hs hy hd
  obtain ⟨h₂,he⟩ := hr q hq
  have h' : ContDiffAt ℝ 2 (deriv (moving O Y q)) 0 :=
    (hr _ (smooth_rate hv hq)).1.congr_of_eventuallyEq he
  let e := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearEquiv
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 2)).mpr
  refine ⟨e ∘ deriv (moving O Y q), ?_,e.contDiff.contDiffAt.comp _ h'⟩
  exact ⟨_,h₂.eventually (by simp),fun t ht =>
    ((show ContDiffAt ℝ 2 (moving O Y q) t from ht).differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt⟩

def physical (P : Pencil O k) (G : Cylinder d → Space d) (z : Coeff k) : Path d :=
  fun p => P.T z (G p) + p.1 * P.J z (G p)

def physicalSlice (P : Pencil O k) (G : Cylinder d → Space d) (t : ℝ) :
    Coeff k →ₗ[ℝ] Scalar d where
  toFun z := slice (physical P G z) t
  map_add' z w := by ext; simp [slice,physical]; ring
  map_smul' a z := by ext; simp [slice,physical]; ring

theorem physical_matrix (hd : 2 ≤ d) (B : ZeroTraceRestriction d) (ho : Domain O)
    (P : Pencil O k) {G : Cylinder d → Space d} (hg : ContDiff ℝ ∞ G)
    (t : ℝ) (e : Space d ≃ₜ Space d) (he : ⇑e = variation Y t) (hin : ∀ x, G (t,e x) = x) :
    ∃ A : Bilin k, realTrial (variation Y t '' O) (multiplier O Y t) (asForm A) ∧
      (∀ z w, A z w = A w z) ∧ ∀ z w, A z w =
        moving O Y (jetDensity (physical P G z) (physical P G w)) t +
        (multiplier O Y t - 1) * moving O Y (jetEnergy (physical P G z) (physical P G w)) t := by
  have hu : Domain (variation Y t '' O) := he ▸ domain_homeo ho e
  have ht (z) : ContDiff ℝ ∞ (physicalSlice P G t z) :=
    smooth_slice (((P.Treg z).comp hg).add (contDiff_fst.mul ((P.Jreg z).comp hg))) t
  have hz (z x) (hx : x ∈ frontier (variation Y t '' O)) : physicalSlice P G t z x = 0 := by
    rw [← he, ← e.image_frontier] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    change physical P G z (t,e a) = 0
    simp [physical,hin a,P.Tzero z a ha,P.Jzero z a ha]
  obtain ⟨A,hr,hA,h⟩ := restricted_matrix hd B hu _ ht hz (multiplier O Y t)
  refine ⟨A,hr,hA,fun z w => ?_⟩
  rw [h]
  let U := variation Y t '' O
  let T := physicalSlice P G t
  change multiplier O Y t * stiffness U (T z) (T w) - l2 U (T z) (T w) =
    (∫ x in U, density (T z) (T w) x) + (multiplier O Y t - 1) * stiffness U (T z) (T w)
  rw [integral_density hu (ht z) (ht w),bulk]
  ring

theorem realize_pencil (hd : 2 ≤ d) (B : ZeroTraceRestriction d) (R : ReynoldsFirst d) :
    SmoothRealization d := by
  intro O Y ho hs hy hdef k P
  obtain ⟨G,hg,he⟩ := extend_inverse hdef
  have hm (z) : Material Y (P.T z) (P.J z) (physical P G z) := by
    refine ⟨((P.Treg z).comp hg).add (contDiff_fst.mul ((P.Jreg z).comp hg)),?_⟩
    filter_upwards [he] with t ht
    obtain ⟨e,he',hi⟩ := ht
    intro x
    simp [physical,← he',hi]
  have hr : ContDiffAt ℝ 3 (multiplier O Y) 0 := by
    have h : ContDiffAt ℝ 3 (areaPath O Y) 0 := integral_thrice R ho hs hy hdef contDiff_const
    have h0 : areaPath O Y 0 ≠ 0 := by rw [area_zero]; exact (volume_pos ho).ne'
    rw [multiplier_eq]
    exact (h.rpow_const_of_ne h0).div_const _
  let F := physical P G
  let a := fun t z w => moving O Y (jetDensity (F z) (F w)) t +
    (multiplier O Y t - 1) * moving O Y (jetEnergy (F z) (F w)) t
  have ha (z w) : ContDiffAt ℝ 3 (fun t => a t z w) 0 :=
    (integral_thrice R ho hs hy hdef (density_smooth (hm z).smooth (hm w).smooth)).add
      ((hr.sub contDiffAt_const).mul
        (integral_thrice R ho hs hy hdef (jetEnergy_smooth (hm z).smooth (hm w).smooth)))
  obtain ⟨M,hM⟩ := path_of_entries O (fun t => variation Y t '' O) a ha (by
    filter_upwards [he] with t ht
    obtain ⟨e,he',hi⟩ := ht
    exact physical_matrix hd B ho P hg t e he' hi)
  exact ⟨⟨M,F,hm,hM⟩⟩

end Multiplicity
