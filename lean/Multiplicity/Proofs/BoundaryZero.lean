-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Obtain continuous vanishing from a supporting-plane barrier applied to both signs of the bounded mode.
module
public import Multiplicity.Proofs.Support
public import Multiplicity.Proofs.Barrier

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u a : Scalar d} {S : ConvexSurface O}

theorem local_multiple (ho : Domain O) (hu : InteriorH1 O u) (t : ℝ)
    {x} (hx : x ∈ O) : Lap (fun y => t * u y) x = t * Lap u x := by
  obtain ⟨v,hv,he⟩ := interior_extension ho hu hx
  have h : (fun y => t * u y) =ᶠ[𝓝 x] (fun y => t * v y) :=
    he.mono fun _ h => congrArg (t * ·) h
  rw [lap_agree h,lap_multiple t hv,lap_agree he]

theorem zero_continuous (ho : Domain O) (hv : Convex ℝ O) (hu : InteriorH1 O u)
    (hb : ∃ C, ∀ x ∈ O, |u x| ≤ C) (ha : ConvexData S u a) :
    Continuous (O.indicator u) := by
  obtain ⟨C,hC⟩ := hb
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hin : p ∈ O
  · have he : O.indicator u =ᶠ[𝓝 p] u :=
      (show ∀ᶠ x in 𝓝 p, x ∈ O from ho.1.mem_nhds hin).mono fun _ h => indicator_of_mem h _
    exact (hu.diff ho hin).continuousAt.congr he.symm
  by_cases hcl : p ∈ closure O
  case neg =>
    have he : O.indicator u =ᶠ[𝓝 p] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
      exact indicator_of_notMem (fun h => hx (subset_closure h)) _
    exact continuousAt_const.congr he.symm
  obtain ⟨n,hn,hp⟩ := support_normal ho hv (show p ∈ frontier O by
    rw [ho.1.frontier_eq]; exact ⟨hcl,hin⟩)
  obtain ⟨b,hs,h0,hLap,hbound⟩ := barrier_exists ho p hn hp
    (le_refl 0) (le_refl 0) (abs_nonneg C) one_pos
  have compare (t : ℝ) (ht : |t| = 1) (x) (hx : x ∈ O) : b x ≤ t * u x := by
    let F : Space d × Cylinder d → ℝ := fun z => t * z.2.1
    have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_fst.comp contDiff_snd)
    refine ha.comparison F b hF ?_ hs ?_ ?_ x hx
    · intro y z r
      simp [F,mul_left_comm]
    · filter_upwards [S.support] with y hy
      simpa [F] using (hbound y hy.1).1
    intro y hy
    change Lap (fun z => t * u z) y ≤ _
    rw [local_multiple ho hu t hy,ha.pde y hy,hLap y hy]
    apply (le_abs_self _).trans
    rw [abs_mul,ht,one_mul,neg_one_mul,abs_neg]
    exact (hC _ hy).trans (le_abs_self _)
  rw [ContinuousAt,indicator_of_notMem hin, tendsto_zero_iff_abs_tendsto_zero]
  have ht : Tendsto (fun x => |b x|) (𝓝 p) (𝓝 0) := by
    simpa [h0] using hs.continuous.abs.continuousAt (x := p) |>.tendsto
  apply squeeze_zero (fun _ => abs_nonneg _) _ ht
  intro x
  by_cases h : x ∈ O
  · rw [indicator_of_mem h]
    exact (abs_le.mpr ⟨by linarith only [compare 1 (by simp) x h],
      by linarith only [compare (-1) (by simp) x h]⟩ : |u x| ≤ -b x).trans (neg_le_abs _)
  rw [indicator_of_notMem h,abs_zero]
  exact abs_nonneg _

end Multiplicity
