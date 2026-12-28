-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.00 - Localize the stress divergence and a Poisson equation for twice the directional derivative plus a coordinate product.
module
public import Multiplicity.Proofs.StressParts
public import Multiplicity.Proofs.Dilation
public import Multiplicity.Proofs.WeakPair
public import Multiplicity.Proofs.RidgeBound

@[expose] public noncomputable section
namespace Multiplicity
open Filter Topology
open scoped BigOperators InnerProductSpace


open MeasureTheory Set Metric
open scoped ContDiff
variable {d : ℕ} {O : Set (Space d)} {u v : Scalar d} {x : Space d}

theorem interior_extension (ho : Domain O) (hu : InteriorH1 O u) (hx : x ∈ O) :
    ∃ v : Scalar d, ContDiff ℝ ∞ v ∧ u =ᶠ[𝓝 x] v := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.1.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun y => b y * u y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ O
    · exact b.contDiff.contDiffAt.mul (hu.1.contDiffAt (ho.1.mem_nhds hy))
    have hb : y ∉ tsupport (fun z => b z) := by
      rw [b.tsupport_eq]
      exact fun h => hy (hs (closedBall_subset_ball (show b.rOut < r from half_lt_self hr) h))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_tsupport (fun z => b z) |>.isOpen_compl.mem_nhds hb] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  filter_upwards [b.eventuallyEq_one] with y hy
  simp [show b y = 1 from hy]

theorem lap_agree (he : u =ᶠ[𝓝 x] v) : Lap u x = Lap v x := by
  have hg : grad u =ᶠ[𝓝 x] grad v := he.gradient
  rw [Lap,Lap,divField,divField,hg.fderiv_eq]

theorem local_classical (ho : Domain O) (hu : InteriorH1 O u) (he : ClassicalEquation O u 1)
    (hx : x ∈ O) : ∃ (v : Scalar d) (A : Set (Space d)),
    ContDiff ℝ ∞ v ∧ u =ᶠ[𝓝 x] v ∧ IsOpen A ∧ x ∈ A ∧ ClassicalEquation A v 1 := by
  obtain ⟨v,hv,h⟩ := interior_extension ho hu hx
  let A := O ∩ interior {y | u y = v y}
  have hA : x ∈ A := ⟨hx, mem_interior_iff_mem_nhds.mpr h⟩
  refine ⟨v,A,hv,h,ho.1.inter isOpen_interior,hA,fun y hy => ?_⟩
  have h' : u =ᶠ[𝓝 y] v := mem_interior_iff_mem_nhds.mp hy.2
  rw [← lap_agree h',he _ hy.1,h'.eq_of_nhds]

def auxiliary (p e : Space d) (u : Scalar d) : Scalar d :=
  partialD e u + partialD e u + (fun y => axis p e y * u y)

theorem auxiliary_lap (ho : Domain O) (hu : InteriorH1 O u) (he : ClassicalEquation O u 1)
    (p e : Space d) (hx : x ∈ O) : Lap (auxiliary p e u) x = -(axis p e x * u x) := by
  obtain ⟨v,A,hv,h,ha,hx',hf⟩ := local_classical ho hu he hx
  have hw : auxiliary p e u =ᶠ[𝓝 x] auxiliary p e v := by
    filter_upwards [h,show grad u =ᶠ[𝓝 x] grad v from h.gradient] with y hy hg
    simp only [auxiliary,Pi.add_apply,partialD,hy,hg]
  have hp := partial_smooth e hv
  have hder : Lap (partialD e v) x = -1 * partialD e v x := by
    have hj : Lap v =ᶠ[𝓝 x] (fun y => -1 * v y) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ A from ha.mem_nhds hx').mono (fun y hy => hf y hy)
    rw [Lap_partial e hv,hj.fderiv_eq,partial_eq]
    change fderiv ℝ ((-1:ℝ) • v) x e = _
    rw [((hv.differentiable (by simp) x).hasFDerivAt.const_smul (-1:ℝ)).fderiv]
    rfl
  rw [lap_agree hw,auxiliary,Lap_add (u := partialD e v + partialD e v) (hp.add hp) ((axis_smooth p e).mul hv),
    Lap_add hp hp,hder,h.eq_of_nhds]
  linarith only [product_eq hv hf e p x hx']

theorem interior_div (ho : Domain O) (hu : InteriorH1 O u) (he : ClassicalEquation O u 1)
    {Y : Field d} (hY : ContDiff ℝ ∞ Y) (c : ℝ) (hx : x ∈ O) :
    divField (tensorField c u Y) x = sigma c u x * divField Y x -
      2 * ⟪grad u x, fderiv ℝ Y x (grad u x)⟫_ℝ := by
  obtain ⟨v,A,hv,h,_,hx',hf⟩ := local_classical ho hu he hx
  have hg : grad u =ᶠ[𝓝 x] grad v := h.gradient
  have hw : tensorField c u Y =ᶠ[𝓝 x] tensorField c v Y := by
    filter_upwards [h,hg] with y hy hy'
    simp only [tensorField,sigma,workTerm,hy,hy']
  have hd : divField (tensorField c u Y) x = divField (tensorField c v Y) x := by
    rw [divField,divField,hw.fderiv_eq]
  rw [hd,tensor_div c hv hY hf x hx',sigma,sigma,hg.eq_of_nhds,h.eq_of_nhds]

end Multiplicity
