-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Extend smooth germs in time and recover operator regularity from finite-dimensional evaluations.
module
public import Multiplicity.Proofs.TrialMatrix

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Metric Set
open scoped ContDiff

/-- Clamp time smoothly to an arbitrary neighborhood of zero without changing its germ. -/
theorem clamp_time {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ b =ᶠ[𝓝 0] id ∧ ∀ t, p (b t) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hp
  let c : ContDiffBump (0:ℝ) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun t => c t * t,c.contDiff.mul contDiff_id,?_,fun t => hs ?_⟩
  · filter_upwards [c.eventuallyEq_one] with t ht
    change c t = 1 at ht
    simp [ht]
  · rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg c.nonneg]
    rcases lt_or_ge |t| r with h|h
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) c.le_one) h
    · have hz := c.zero_of_le_dist (x := t) (by simpa [c] using h)
      rwa [hz, zero_mul]

theorem clm_smooth_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A : ℝ → E →L[ℝ] F} (h : ∀ z, ContDiffAt ℝ 3 (fun t => A t z) 0) :
    ContDiffAt ℝ 3 A 0 := by
  let b := Module.finBasis ℝ E
  let e : (E →L[ℝ] F) →ₗ[ℝ] (Fin (Module.finrank ℝ E) → F) :=
    { toFun := fun T i => T (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective e := by
    intro T U he
    have he' : T.toLinearMap = U.toLinearMap := b.ext fun i => congrFun he i
    exact ContinuousLinearMap.ext fun z => LinearMap.congr_fun he' z
  obtain ⟨s,hs⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : ContDiffAt ℝ 3 (fun t => e (A t)) 0 :=
    contDiffAt_pi.mpr (fun i => h (b i))
  have ha : A = s.toContinuousLinearMap ∘ (fun t => e (A t)) := by
    funext t
    exact LinearMap.congr_fun hs.symm (A t)
  exact ha.symm ▸ (s.toContinuousLinearMap.contDiff.contDiffAt.comp 0 he)

variable {d k : ℕ} {O : Set (Space d)} {Y : Field d}

/-- On a small time interval the physical inverse extends to a globally smooth
space-time path. The maps on the interval are homeomorphisms. -/
theorem extend_inverse (h : Deformation (variation Y)) :
    ∃ G : ℝ × Space d → Space d, ContDiff ℝ ∞ G ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∃ e : Space d ≃ₜ Space d,
        (⇑e = variation Y t) ∧ ∀ x, G (t,e x) = x := by
  obtain ⟨_,g,hg⟩ := h
  obtain ⟨b,hb,he,hall⟩ := clamp_time hg
  refine ⟨fun p => g (b p.1) p.2, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    exact ((hall p.1).2.2 p.2).2.comp p
      (((hb.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  filter_upwards [he,hg] with t ht ht'
  obtain ⟨hl,hr,hc⟩ := ht'
  have h₁ : Continuous (variation Y t) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hc x).1.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have h₂ : Continuous (g t) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hc x).2.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  exact ⟨⟨⟨_,_,hl,hr⟩,h₁,h₂⟩,rfl, fun x => by rw [ht]; exact hl x⟩

theorem domain_homeo (ho : Domain O) (e : Space d ≃ₜ Space d) : Domain (e '' O) :=
  ⟨e.isOpenMap _ ho.1, ((ho.2.1.isCompact_closure.image e.continuous).isBounded.subset
      (image_mono subset_closure)), ho.2.2.image _⟩

end Multiplicity
