-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10 - Share the public definitions with the comparison statement through the domain module.
module
public import Multiplicity.Proofs.HessianConvex
public import Multiplicity.Proofs.Germs
public import Multiplicity.Proofs.Deform

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {p : Space d}
    {G : Cylinder d → Space d} {Y : Field d}

/-- A point with a strictly convex local defining function. -/
def strongPatch (O : Set (Space d)) (p : Space d) :=
  ∃ f : Scalar d, ContDiff ℝ ∞ f ∧
    (∀ᶠ y in 𝓝 p, y ∈ closure O ↔ f y ≤ 0) ∧
    ∀ v : Space d, v ≠ 0 → 0 < quadraticHessian f p v

theorem lift_near (hy : ContDiff ℝ ∞ Y) (p : Space d) :
    Tendsto (liftField Y) (𝓝 (0,p)) (𝓝 (0,p)) := by
  simpa only [show liftField Y (0,p) = (0,p) by simp [liftField,variation]]
    using (lift_smooth hy).continuous.continuousAt (x := ((0:ℝ),p)) |>.tendsto

theorem convex_at_curved (hy : ContDiff ℝ ∞ Y) (hg : ContDiff ℝ ∞ G)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∃ e : Space d ≃ₜ Space d,
        (⇑e = variation Y t) ∧ ∀ x, G (t,e x) = x)
    (hp : strongPatch O p) :
    ∀ᶠ z : Cylinder d in 𝓝 (0,p),
      localConvex (closure (variation Y z.1 '' O)) (variation Y z.1 z.2) := by
  obtain ⟨f,hf,hF,hH⟩ := hp
  have hz (x) : G (0,x) = x := by
    obtain ⟨e,he,he'⟩ := hi.self_of_nhds
    simpa [he,variation] using he' x
  let q := f ∘ G
  have hq : ContDiff ℝ ∞ q := hf.comp hg
  have h₀ : slice q 0 = f := by ext x; simp [q,slice,hz]
  have hh := hessian_persists (p := p) hq (by rw [h₀]; exact hH)
  have hG : Tendsto G (𝓝 (0,p)) (𝓝 p) := by
    simpa only [hz] using hg.continuous.continuousAt (x := ((0:ℝ),p)) |>.tendsto
  have hloc := (lift_near hy p).eventually (hh.and (hG.eventually hF)).eventually_nhds
  filter_upwards [hloc, (continuousAt_fst (p := ((0:ℝ),p))).eventually hi] with z h hz'
  obtain ⟨e,he,he'⟩ := hz'
  have hnear : ∀ᶠ y in 𝓝 (variation Y z.1 z.2),
      (∀ v, 0 ≤ quadraticHessian (slice q z.1) y v) ∧
        (G (z.1,y) ∈ closure O ↔ slice q z.1 y ≤ 0) :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hnear
  have hc := (hessian_convex (smooth_slice hq z.1) (convex_ball _ _)
    (fun y hy => (hb hy).1)).convex_le 0
  refine ⟨r,hr,?_⟩
  convert hc using 1
  ext y
  apply and_congr_right
  intro hmem
  refine Iff.trans ?_ (hb hmem).2
  rw [← he, ← e.image_closure]
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [he',e.injective.mem_set_image]

theorem convex_at_fixed (hv : Convex ℝ O) (hy : ContDiff ℝ ∞ Y)
    (hd : Deformation (variation Y)) (hp : ∀ᶠ x in 𝓝 p, Y x = 0) :
    ∀ᶠ z : Cylinder d in 𝓝 (0,p),
      localConvex (closure (variation Y z.1 '' O)) (variation Y z.1 z.2) := by
  obtain ⟨_,_,he⟩ := extend_inverse hd
  have hloc := (lift_near hy p).eventually (continuousAt_snd.eventually hp.eventually_nhds)
  filter_upwards [hloc, (continuousAt_fst (p := ((0:ℝ),p))).eventually he] with z h hz
  obtain ⟨e,he',_⟩ := hz
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r,hr,?_⟩
  convert (convex_ball (variation Y z.1 z.2) r).inter hv.closure using 1
  ext y
  apply and_congr_right
  intro hmem
  have hy' : e y = y := by rw [he',variation,show Y y = 0 from hb hmem,smul_zero,add_zero]
  rw [← he',← e.image_closure]
  exact (show y ∈ e '' closure O ↔ y ∈ closure O by
    exact (congrArg (· ∈ e '' closure O) hy').symm.to_iff.trans e.injective.mem_set_image)

end Multiplicity
