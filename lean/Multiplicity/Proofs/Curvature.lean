-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Find a strictly curved point by contact with a containing ball and propagate nontriviality to every analytic chart.
module
public import Multiplicity.Defs.Removable

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open Set Metric
open scoped ContDiff
variable {d : ℕ} {O B : Set (Space d)} {S : Surface O} {g : Scalar d} {p : Space d}

theorem curved_point (hd : 2 ≤ d) (M : BoundaryMaximum d) (ho : Domain O) (hs : Smooth O) (S : Surface O) :
    ∃ x ∈ frontier O, S.curved x := by
  obtain ⟨q,hq⟩ := ho.2.2
  obtain ⟨x,hx,hm⟩ := ho.2.1.isCompact_closure.exists_isMaxOn ho.2.2.closure
    (radiusHalf_smooth q).continuous.continuousOn
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have h : Nontrivial (Space d) := inferInstance
  · have he : grad (radiusHalf q) x ≠ 0 := by
      rw [radiusHalf_grad]
      intro hzero
      have hq' : x = q := sub_eq_zero.mp hzero
      obtain ⟨y,hy,hy'⟩ := ((show ∀ᶠ y in 𝓝 q, y ∈ O from ho.1.mem_nhds hq).filter_mono
        (nhdsWithin_le_nhds (s := {q}ᶜ)) |>.and self_mem_nhdsWithin).exists
      have hh : radiusHalf q y ≤ radiusHalf q x := hm (subset_closure hy)
      have hn : y ≠ q := hy'
      have hn' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      simp [hq',radiusHalf] at hh
      exact (not_lt.mpr hh) (by positivity)
    obtain ⟨hf,c,hc,hess⟩ := M O S (radiusHalf q) ho hs (radiusHalf_smooth q) x hx hm he
    refine ⟨x,hf,fun v hv ht => ?_⟩
    have hh := hess v ht
    have hder : fderiv ℝ (grad (radiusHalf q)) x v = v := by
      rw [radiusHalf_grad]
      change fderiv ℝ (fun y => id y - q) x v = v
      rw [((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q).fderiv]
      rfl
    rw [hder,real_inner_self_eq_norm_sq] at hh
    exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv)) hh) hc

theorem nontrivial_on_chart (hc : IsPreconnected B)
    (atlas : ∀ x ∈ B, Nonempty (AnalyticPatch B g x)) (hn : ∃ x ∈ B, g x ≠ 0)
    (hp : p ∈ B) (C : AnalyticPatch B g p) : ∃ z ∈ C.A, g (C.φ z) ≠ 0 := by
  let U := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ B ∩ V, g y = 0}
  let W := {x | ∃ y ∈ B, ∃ D : AnalyticPatch B g y, x ∈ D.V ∧ ∃ z ∈ D.A, g (D.φ z) ≠ 0}
  have hu : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨V,hV,hx,h⟩
    exact ⟨V,fun z hz => ⟨V,hV,hz,h⟩,hV,hx⟩
  have hw : IsOpen W := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro x ⟨y,hy,D,hx,h⟩
    exact ⟨D.V,fun z hz => ⟨y,hy,D,hz,h⟩,D.openV,hx⟩
  have hall : B ⊆ U ∪ W := by
    intro y hy
    obtain ⟨D⟩ := atlas y hy
    by_cases h : ∃ z ∈ D.A, g (D.φ z) ≠ 0
    · exact Or.inr ⟨y,hy,D,D.center,h⟩
    push Not at h
    left
    refine ⟨D.V,D.openV,D.center,?_⟩
    rw [← D.onto]
    rintro _ ⟨z,hz,rfl⟩
    exact h _ hz
  obtain ⟨x,hx,hgx⟩ := hn
  have hx' : x ∈ W := by
    rcases hall hx with ⟨V,_,hx',h⟩|h
    · exact (hgx (h x ⟨hx,hx'⟩)).elim
    exact h
  by_contra! h
  have hp' : p ∈ U := by
    refine ⟨C.V,C.openV,C.center,?_⟩
    rw [← C.onto]
    rintro _ ⟨z,hz,rfl⟩
    exact h _ hz
  obtain ⟨y,hy,⟨V,hV,hyV,hzero⟩,t,_,D,hyD,z,hz,hgz⟩ :=
    hc U W hu hw hall ⟨p,hp,hp'⟩ ⟨x,hx,hx'⟩
  obtain ⟨a,ha,rfl⟩ := (show y ∈ D.φ '' D.A by rw [D.onto]; exact ⟨hy,hyD⟩)
  have hloc : g ∘ D.φ =ᶠ[𝓝 a] 0 := by
    filter_upwards [D.openA.mem_nhds ha, (D.cont.continuousAt (D.openA.mem_nhds ha)).eventually
      (hV.mem_nhds hyV)] with b hb hb'
    have hh : D.φ b ∈ B ∩ D.V := D.onto ▸ mem_image_of_mem D.φ hb
    exact hzero _ ⟨hh.1,hb'⟩
  exact hgz (D.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    D.connected.isPreconnected ha hloc hz)

end Multiplicity
