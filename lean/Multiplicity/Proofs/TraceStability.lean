-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Deduce stability on smooth tests from approximation off a closed set and a finite spectral correction.
module
public import Multiplicity.Proofs.FiniteLoss
public import Multiplicity.Proofs.ConvexMotion

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set MeasureTheory
open scoped ContDiff
variable {d k : ℕ} {O : Set (Space d)} {S : Surface O}

/-- All frontier points where a two-sided smooth motion may be obstructed. -/
def flatSet (S : Surface O) := {x ∈ frontier O | ¬ S.curved x}

def away (K : Set (Space d)) : Submodule ℝ (SmoothField d) where
  carrier := {z | ∀ x ∈ K, ∀ᶠ y in 𝓝 x, z.val y = 0}
  zero_mem' := by
    exact fun _ _ => Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro u v hu hv x hx
    filter_upwards [hu x hx,hv x hx] with y hy hy'
    change u.val y + v.val y = 0
    rw [hy,hy',add_zero]
  smul_mem' := by
    intro r u hu x hx
    filter_upwards [hu x hx] with y hy
    change r * u.val y = 0
    rw [hy,mul_zero]

namespace Geometry
variable (G : Geometry S)

theorem away_sign (hd : 2 ≤ d) (ho : Candidate O k) (hs : Smooth O)
    (hr : Regime O k) (hk : Gap O k) (hc : ClassicalData S (G.F.mode k).val 1)
    (hp : S.PressureLaw (G.F.mode k).val) (htan : S.Tangent) (hext : SmoothExtension d)
    (hshape : ShapeLaw d) (hm : MotionStep d) (z : SmoothField d) (hz : z ∈ away (flatSet S))
    (w : SmoothField d) (hdir : z-w ∈ G.F.dir) (hw : ∀ y ∈ G.F.dir, G.F.R w y = 0) :
    0 ≤ G.F.R w w := by
  let u := (G.F.mode k).val
  let f := fun x => -(S.normal u x * z.val x) / pressure O
  have hu : Surface.smoothEigen O 1 u := by
    have h := G.modes k
    rw [hk.2] at h
    exact h
  have hzw (x) (hx : x ∈ frontier O) : z.val x = w.val x :=
    sub_eq_zero.mp ((G.zero _).mp hdir x hx)
  have hf : ContDiff ℝ ∞ f :=
    (((S.normal_smooth hu.2.1).mul (smooth_field z)).neg).div_const _
  have hmean : (∫ x, f x ∂S.area) = 0 := by
    have hi : (∫ x, S.normal u x * z.val x ∂S.area) = 0 := by
      rw [← G.compatibility ho.1 hc w hw]
      apply integral_congr_ae
      filter_upwards [S.support] with x hx
      rw [hzw x hx]
    unfold f
    rw [integral_div,integral_neg,hi,neg_zero,zero_div]
  have hgood (x) (hx : x ∈ frontier O ∩ tsupport f) : S.curved x := by
    by_contra hn
    have hz' : ∀ᶠ y in 𝓝 x, z.val y = 0 := hz x ⟨hx.1,hn⟩
    have he : ∀ᶠ y in 𝓝 x, f y = 0 := by
      filter_upwards [hz'] with y hy
      simp [f,hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx.2
  have htr : ∀ x ∈ frontier O, w.val x = S.speedTrace u f x := by
    intro x hx
    have hpos := pressure_pos hd ho.1
    have hsq : S.normal u x ^ 2 = pressure O := hp x hx
    unfold Surface.speedTrace f
    rw [hzw x hx]
    field_simp
    nlinarith only [congrArg (fun r => w.val x * r) hsq]
  obtain ⟨P⟩ := hm O S k ho.1 hs hr f ⟨hf,hmean,Or.inr hgood⟩
  rw [G.form]
  change 0 ≤ S.robin w.val w.val
  rw [Surface.robin_congr (S.support.mono htr)]
  exact smooth_speed_sign hd ho.1 hs hk hu hc hp (G.solutions ho.1 w hw) (smooth_field w) hf
    P.regular P.smooth P.graph hmean htr (P.minimum hd ho) htan hext hshape

theorem stable_away (hd : 2 ≤ d) (ho : Candidate O k) (hs : Smooth O)
    (hr : Regime O k) (hk : Gap O k) (hc : ClassicalData S (G.F.mode k).val 1)
    (hp : S.PressureLaw (G.F.mode k).val) (htan : S.Tangent) (hext : SmoothExtension d)
    (hshape : ShapeLaw d) (hm : MotionStep d) (hf : Fredholm G.F k)
    (dense : ∀ w, ∃ Z : ℕ → SmoothField d,
      (∀ i, Z i ∈ away (flatSet S)) ∧ G.F.FormLimit Z w) : Stable G.F := by
  refine G.F.stable_by_density hf (fun i hi => ?_) _ dense
    (G.away_sign hd ho hs hr hk hc hp htan hext hshape hm)
  exact sub_nonneg.mpr (hk.2 ▸ ordered hd ho.1 hi)

end Geometry
end Multiplicity
