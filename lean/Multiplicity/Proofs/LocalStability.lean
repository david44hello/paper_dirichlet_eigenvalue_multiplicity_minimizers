-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Use a cut-off normal field and the exact trace of each smooth resonant test in the local problem.
module
public import Multiplicity.Inputs.Open
public import Multiplicity.Proofs.ShapeSigns
public import Multiplicity.Proofs.Geometry
public import Multiplicity.Proofs.BoundaryCalculus

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set
open scoped ContDiff

variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

theorem local_motion (S : Surface O) (ho : Domain O) (hl : LocalMin O k)
    (f : Scalar d) (hf : ContDiff ℝ ∞ f) : Nonempty (Surface.Motion S k f) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp ho.2.1.closure
  let b : ContDiffBump (0:Space d) :=
    ⟨|C|+1, |C|+2, by positivity, by linarith⟩
  let Y : Field d := fun x => b x • (f x • S.N x)
  have hs : ContDiff ℝ ∞ Y := b.contDiff.smul (hf.smul S.smooth)
  have hc : HasCompactSupport Y := b.hasCompactSupport.smul_right
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  refine ⟨⟨Y, hs, smooth_deformation hs hK, ?_, Or.inl hl⟩⟩
  intro x hx
  have hxb : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ |C|+1
    linarith only [hC x hx.1, le_abs_self C]
  simp [Y, hxb]

namespace Surface

theorem trace_congr {w b b' : Scalar d} (h : S.Trace w b)
    (he : b =ᵐ[S.area] b') : S.Trace w b' := by
  refine ⟨h.1.ae_eq he, fun Y hY => ?_⟩
  rw [← h.2 Y hY]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem robin_congr {w b b' : Scalar d} (he : b =ᵐ[S.area] b') :
    S.robin w b = S.robin w b' := by
  unfold robin boundaryTerm
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end Surface

namespace Geometry
variable (G : Geometry S)

/-- Green compatibility for the trace of a smooth solution. -/
theorem compatibility (ho : Domain O)
    (hc : ClassicalData S (G.F.mode k).val 1) (w : SmoothField d)
    (hw : ∀ y ∈ G.F.dir, G.F.R w y = 0) :
    (∫ x, S.normal (G.F.mode k).val x * w.val x ∂S.area) = 0 := by
  have h := hw _ (G.F.mem k)
  rw [G.F.symm, G.green ho] at h
  have hz : (∫ x in O, (-divField (grad (G.F.mode k).val) x - (G.F.mode k).val x) *
      w.val x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    change (-Lap (G.F.mode k).val x - _) * _ = 0
    rw [hc.equation x hx]
    ring
  rw [hz, zero_add] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [S.support] with x hx
  rw [(G.modes k).2.2 x hx, mul_zero, add_zero]

theorem local_stable (hd : 2 ≤ d) (ho : Domain O) (hs : Smooth O)
    (hl : LocalMin O k) (hk : Gap O k)
    (hc : ClassicalData S (G.F.mode k).val 1) (hp : S.PressureLaw (G.F.mode k).val)
    (htan : S.Tangent) (hext : SmoothExtension d) (hshape : ShapeLaw d) : Stable G.F := by
  intro w hw
  let u := (G.F.mode k).val
  let f := fun x => -(S.normal u x * w.val x) / pressure O
  have hu : Surface.smoothEigen O 1 u := by
    have h := G.modes k
    rw [hk.2] at h
    exact h
  have hf : ContDiff ℝ ∞ f :=
    (((S.normal_smooth hu.2.1).mul (smooth_field w)).neg).div_const _
  have hmean : (∫ x, f x ∂S.area) = 0 := by
    unfold f
    rw [integral_div, integral_neg, G.compatibility ho hc w hw, neg_zero, zero_div]
  have he : ∀ x ∈ frontier O, w.val x = S.speedTrace u f x := by
    intro x hx
    have hpos := pressure_pos hd ho
    have hsq : S.normal u x ^ 2 = pressure O := hp x hx
    unfold Surface.speedTrace f
    field_simp
    nlinarith only [congrArg (fun r => w.val x * r) hsq]
  obtain ⟨P⟩ := local_motion S ho hl f hf
  have hw' := G.solutions ho w hw
  rw [G.form]
  change 0 ≤ S.robin w.val w.val
  rw [Surface.robin_congr (S.support.mono he)]
  exact smooth_speed_sign hd ho hs hk hu hc hp hw' (smooth_field w) hf
    P.regular P.smooth P.graph hmean he (hl _ P.smooth) htan hext hshape

end Geometry
end Multiplicity
